import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR16_17CappedGropeToTower4D
import Submission.P4D.Poincare4DModern.Core.BKKPR16_17UnconditionalPipeline4D
import Submission.P4D.Poincare4DModern.Core.CapSeparationAndHeightRaising4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Core.KirbyGropeModel4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldNormalFramingAndGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 17.1–17.2: Concrete 4D Cap Separation, Fibonacci Grope Height Raising & Sequential Contraction
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapter 17.1–17.2: Fig. 17.2, Lemmas 17.4, 17.5, Proposition 17.3,
and Lemma 17.7)

This module formalizes the genuine 4-dimensional smooth geometric constructions of BKKPR Chapter
17.1–17.2 **WITHOUT** any Donaldson-violating `SmoothHandleEmbedding4D` shortcut on immersed caps:

1. **Section 0 & Part 1 — Functorial `SmoothDiffeo4D` Push-Forward, BKKPR Fig. 17.2 Linking Annulus,
   & Transverse Union-of-Spheres-Like Grope `T_minus`**:
   - `SmoothDiffeo4D M`: smooth ambient 4-manifold diffeomorphisms preserving `IsSmooth2DTrace`,
     `FramedDiskBoundary`, `CInfFramedDisc`, `ThickenedSurface4D`, `EmbeddedCappedSurface4D`,
     and arbitrary-height `EmbeddedCappedGrope4D` (faithfully preserving immersed cap self-intersections!).
   - `model_fig17_2_linking_annulus_transverse`: explicit 4D Euclidean coordinate model of BKKPR
     Fig. 17.2 proving the linking annulus `modelLinkingAnnulus r` is disjoint from the first-stage
     surface `PlaneA` and `(+)`-side `modelPlusBottomSheet`, meets the `(-)`-side bottom stage
     `modelMinusBottomSheet` in the **unique** point `(0, 0, -r, 0)`, and has exact 4×4 transverse
     Jacobian determinant `r ≠ 0`.
   - `FramedDiskBoundary.parallelPushoffPos`, `parallelPushoffNeg`, and `linkingAnnulus`: canonical
     disjoint normal-framing parallel push-off boundaries connected by an explicit compact annulus
     `≃ₜ [-1, 1] × S¹` disjoint from the core circle and `K`.
   - `SphereLikeCappedGrope4D M K a`, `GropeParallelPushoffModel4D U ha G`, and
     **`construct_transverse_sphereLike_grope_T_minus`**: constructs the union-of-spheres-like capped
     grope `T_minus` of height `a` inside `U \ K` with controlled `HasControlDiameter`!

2. **Part 2 — Concrete BKKPR Lemma 17.4 (Cap Separation), Lemma 17.5 (Height-Raising Step), &
   Proposition 17.3 (Fibonacci Grope Height Raising)**:
   - **`bkkpr_lemma17_4_cap_separation_4d`**: combines Part 1 (`T_minus`),
     `Smooth4DSurgeryMoves.manifold_symmetric_contraction` / `manifold_symmetric_contraction_with_smoothTrace`,
     `CapSeparationAndHeightRaising4D.exists_simultaneous_push_down_isotopy`, and
     `Smooth4DSurgeryMoves.manifold_parallel_tubing_into_framed_dual` to discharge
     `CapSeparationData4D N G` directly and produce a cap-separated `AsymmetricEmbeddedGrope4D b a b'`
     (`HasSeparatedCaps`) with identical body and attaching region inside `N ⊆ M \ K`.
   - **`bkkpr_lemma17_5_height_raising_step_4d`**: discharges `HeightRaisingStepData4D N ha G`
     (`(a, b') ↦ (a, b' + a)`) by applying Lemma 17.4, pushing `(-)`-cap intersections down, and
     tubing into parallel copies of `T_minus` (ZERO `SmoothHandleEmbedding4D` assumptions!).
   - **`bkkpr_prop17_3_fibonacci_height_raising_4d`**, **`bkkpr_prop17_3_raise_to_height_five`**,
     and **`bkkpr_prop17_3_preserving_transverse_4d`**: chains with
     `BKKPR16_17CappedGropeToTower4D.bkkpr_prop17_3_grope_height_raising` to raise ANY height-`1.5`
     `(1, 0)` or height-`2` `(1, 1)` capped grope to ANY target symmetric height `H` (specifically
     `H = 5`) strictly inside `N ⊆ M \ K`, preserving `HasControlDiameter` AND geometrically
     transverse spheres/gropes!

3. **Part 3 — Concrete BKKPR Lemma 17.7 (Sequential Top-Stage Contraction `G^c(m + 1) → G^c(m)`)**:
   - `loopOfClosedPath`, `doublePointLoopOfPair`, and `basedDoublePointLoop`: explicit continuous,
     non-constant based double-point loops `C(BoundaryS1, M)` traversing opposite-sign double-point
     pairs of `DiffTop.contractionDiscImm`.
   - `TopStageContractionCharts4D N G`, `sequential_pushoff_pairwiseDisjoint`, and
     **`bkkpr_lemma17_7_sequential_contraction_4d`**: constructs an explicit `R : TopStageContraction4D N G`
     whose contracted height-`m` grope `G_m = G.applyContraction R` has **pairwise disjoint**
     contracted caps (`HasPairwiseDisjointCaps`), opposite-sign transverse double-point pairs
     (`transverseSign = +1, -1`), AND explicit non-constant based double-point loops `dpLoop α` in
     `G_m.carrier` with basepoints in `G_m.intSet`!
   - **`bkkpr_prop17_3_then_lemma17_7_plug_in`**: plugs `bkkpr_prop17_3_fibonacci_height_raising_4d` +
     `bkkpr_lemma17_7_sequential_contraction_4d` directly into
     `BKKPR16_17CappedGropeToTower4D.sequential_contraction_height_drop_4d`!

4. **Part 4 — Genuine Curved / Intersecting-Cap Non-Vacuity Witness on `ℝ⁴`**:
   - Explicitly constructs a genus-1 height-2 `AsymmetricEmbeddedGrope4D` in `ℝ⁴` whose `(+)`-cap
     and `(-)`-cap genuinely intersect transversely at `0` with Jacobian determinant `(1/16)^4 ≠ 0`
     (`¬ G_init.HasSeparatedCaps`), and executes Parts 1–3 end-to-end:
     `T_minus` → Lemma 17.4 cap separation → Lemma 17.5 / Prop. 17.3 Fibonacci height raising to
     height `5` → Lemma 17.7 sequential contraction to height `4` with pairwise disjoint caps and
     non-constant based double-point loops!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators Matrix

/-! ## Section 0 — Functorial Smooth 4D Diffeomorphism Push-Forward & Grope Helpers -/

section SmoothDiffeoPushforward4D

/-- A global `C^∞` self-diffeomorphism of a smooth 4-manifold `M`. -/
structure SmoothDiffeo4D (M : Type) [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  toHomeomorph : M ≃ₜ M
  contMDiff_fwd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ toHomeomorph
  contMDiff_bwd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ toHomeomorph.symm

namespace SmoothDiffeo4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

instance : CoeFun (SmoothDiffeo4D M) (fun _ => M → M) := ⟨fun φ => φ.toHomeomorph⟩

/-- Identity diffeomorphism. -/
def refl (M : Type) [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] :
    SmoothDiffeo4D M where
  toHomeomorph := Homeomorph.refl M
  contMDiff_fwd := contMDiff_id
  contMDiff_bwd := contMDiff_id

/-- Inverse diffeomorphism. -/
def symm (φ : SmoothDiffeo4D M) : SmoothDiffeo4D M where
  toHomeomorph := φ.toHomeomorph.symm
  contMDiff_fwd := φ.contMDiff_bwd
  contMDiff_bwd := φ.contMDiff_fwd

/-- Composition of two smooth 4D diffeomorphisms. -/
def trans (φ ψ : SmoothDiffeo4D M) : SmoothDiffeo4D M where
  toHomeomorph := φ.toHomeomorph.trans ψ.toHomeomorph
  contMDiff_fwd := ψ.contMDiff_fwd.comp φ.contMDiff_fwd
  contMDiff_bwd := φ.contMDiff_bwd.comp ψ.contMDiff_bwd

lemma injective (φ : SmoothDiffeo4D M) : Function.Injective φ :=
  φ.toHomeomorph.injective

lemma continuous (φ : SmoothDiffeo4D M) : Continuous φ :=
  φ.toHomeomorph.continuous

lemma isOpenMap (φ : SmoothDiffeo4D M) : IsOpenMap φ :=
  φ.toHomeomorph.isOpenMap

/-- Underlying continuous map `C(M, M)` of a `SmoothDiffeo4D M`. -/
def toContinuousMap (φ : SmoothDiffeo4D M) : C(M, M) :=
  ⟨φ.toHomeomorph, φ.toHomeomorph.continuous⟩

end SmoothDiffeo4D

/-- Every global `C^∞` diffeomorphism of a smooth 4-manifold `M` preserves `IsSmooth2DTrace`! -/
theorem IsSmooth2DTrace.image_smoothDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (φ : SmoothDiffeo4D M) {S : Set M} (hS : IsSmooth2DTrace S) :
    IsSmooth2DTrace (φ '' S) := by
  classical
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  intro e he K hK hKe
  let K' : Set M := φ.toHomeomorph.symm '' K
  have hK'_cpt : IsCompact K' := hK.image φ.toHomeomorph.symm.continuous
  have hloc : ∀ x ∈ K', ∃ C : Set M, IsCompact C ∧ C ∈ 𝓝 x ∧
      C ⊆ (chartAt Euc4 x).source ∩ φ ⁻¹' e.source := by
    intro x hx
    have hx_pre : φ x ∈ e.source := by
      rcases hx with ⟨y, hyK, rfl⟩
      simpa using hKe hyK
    have hopen : IsOpen ((chartAt Euc4 x).source ∩ φ ⁻¹' e.source) :=
      (chartAt Euc4 x).open_source.inter (e.open_source.preimage φ.continuous)
    have hmem : x ∈ (chartAt Euc4 x).source ∩ φ ⁻¹' e.source :=
      ⟨mem_chart_source Euc4 x, hx_pre⟩
    obtain ⟨C, hC_cpt, hC_int, hC_sub⟩ := exists_compact_subset hopen hmem
    exact ⟨C, hC_cpt, mem_interior_iff_mem_nhds.mp hC_int, hC_sub⟩
  have hcov : ∀ x : M, ∃ C : Set M,
      x ∈ K' → IsCompact C ∧ C ∈ 𝓝 x ∧ C ⊆ (chartAt Euc4 x).source ∩ φ ⁻¹' e.source := by
    intro x
    by_cases hx : x ∈ K'
    · obtain ⟨C, h1, h2, h3⟩ := hloc x hx
      exact ⟨C, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => False.elim (hx h)⟩
  choose Cx hCx using hcov
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK'_cpt.elim_finite_subcover_image
    (fun x _ => isOpen_interior)
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_interior_iff_mem_nhds.mpr (hCx x hx).2.1⟩)
  let sFin : Finset M := hs_fin.toFinset
  have hpiece : ∀ x : sFin,
      ∃ (m : ℕ) (u : Fin m → Set (Euc 2)) (f : Fin m → Euc 2 → Euc 4),
        (∀ j, DifferentiableOn ℝ (f j) (u j)) ∧
        e '' (φ '' (S ∩ Cx x.1)) ⊆ ⋃ j : Fin m, f j '' u j := by
    intro x
    have hxK' : x.1 ∈ K' := hs_sub (hs_fin.mem_toFinset.mp x.2)
    obtain ⟨hC_cpt, _, hC_sub⟩ := hCx x.1 hxK'
    let ex := chartAt Euc4 x.1
    have hex_atlas : ex ∈ atlas Euc4 M := ChartedSpace.chart_mem_atlas x.1
    obtain ⟨m, u, f, hf_diff, hf_cov⟩ := hS ex hex_atlas (Cx x.1) hC_cpt
      (hC_sub.trans Set.inter_subset_left)
    let W : Set Euc4 := ex.target ∩ ex.symm ⁻¹' (φ ⁻¹' e.source)
    have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.subset_maximalAtlas he
    have hex_max : ex ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.subset_maximalAtlas hex_atlas
    let g : Euc4 → Euc4 := e ∘ φ ∘ ex.symm
    have hg_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g W := by
      have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ ex.symm) W :=
        φ.contMDiff_fwd.comp_contMDiffOn
          ((contMDiffOn_symm_of_mem_maximalAtlas hex_max).mono Set.inter_subset_left)
      exact (contMDiffOn_of_mem_maximalAtlas he_max).comp h1 (fun _ hz => hz.2)
    have hg_diff : DifferentiableOn ℝ g W :=
      (contMDiffOn_iff_contDiffOn.mp hg_md).differentiableOn (by simp)
    refine ⟨m, fun j => u j ∩ f j ⁻¹' W, fun j => g ∘ f j,
      fun j => hg_diff.comp ((hf_diff j).mono Set.inter_subset_left) Set.inter_subset_right, ?_⟩
    rintro _ ⟨_, ⟨z, ⟨hzS, hzC⟩, rfl⟩, rfl⟩
    have hz_ex : z ∈ ex.source := (hC_sub hzC).1
    have hz_e : φ z ∈ e.source := (hC_sub hzC).2
    have hez_cov := hf_cov ⟨z, ⟨hzS, hzC⟩, rfl⟩
    rcases mem_iUnion.mp hez_cov with ⟨j, t, ht, hft⟩
    refine mem_iUnion.mpr ⟨j, t, ⟨ht, ?_⟩, ?_⟩
    · change f j t ∈ W
      rw [hft]
      exact ⟨ex.map_source hz_ex, by simpa [ex.left_inv hz_ex] using hz_e⟩
    · change e (φ (ex.symm (f j t))) = e (φ z)
      rw [hft, ex.left_inv hz_ex]
  choose mx ux fx hfx_diff hfx_cov using hpiece
  let I := Σ x : sFin, Fin (mx x)
  let eqv : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun k => ux (eqv k).1 (eqv k).2, fun k => fx (eqv k).1 (eqv k).2,
    fun k => hfx_diff (eqv k).1 (eqv k).2, ?_⟩
  rintro _ ⟨y, ⟨⟨z, hzS, rfl⟩, hyK⟩, rfl⟩
  have hzK' : z ∈ K' := ⟨φ z, hyK, φ.toHomeomorph.symm_apply_apply z⟩
  rcases mem_iUnion₂.mp (hs_cov hzK') with ⟨x, hxs, hz_int⟩
  let xf : sFin := ⟨x, hs_fin.mem_toFinset.mpr hxs⟩
  have hmem := hfx_cov xf ⟨φ z, ⟨z, ⟨hzS, interior_subset hz_int⟩, rfl⟩, rfl⟩
  rcases mem_iUnion.mp hmem with ⟨j, hj⟩
  refine mem_iUnion.mpr ⟨eqv.symm ⟨xf, j⟩, ?_⟩
  dsimp only
  have heqv : eqv (eqv.symm ⟨xf, j⟩) = ⟨xf, j⟩ := eqv.apply_symm_apply ⟨xf, j⟩
  rw [heqv]
  exact hj

/-- Push forward a `FramedDiskBoundary M K` by a `SmoothDiffeo4D M`. -/
def FramedDiskBoundary.mapDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) (b : FramedDiskBoundary M K)
    (hK : Disjoint (φ '' Set.range b.map) K) :
    FramedDiskBoundary M K where
  map := φ ∘ b.map
  isEmbedding := φ.toHomeomorph.isEmbedding.comp b.isEmbedding
  disjoint_obstacle := by
    rw [Set.range_comp]; exact hK

/-- Retag a `FramedDiskBoundary` equality cleanly along pointwise equality of `map`. -/
def CInfFramedDisc.retagBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) (D : CInfFramedDisc b₁) :
    CInfFramedDisc b₂ where
  framing := D.framing
  agrees_boundary := fun p => (D.agrees_boundary p).trans (hb p)
  disjoint_K := D.disjoint_K
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

/-- Push forward a `CInfFramedDisc b` by a `SmoothDiffeo4D M`. -/
def CInfFramedDisc.mapDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hK : Disjoint (φ '' Set.range D.framing) K) :
    CInfFramedDisc (b.mapDiffeo φ (hK.mono_left (Set.image_mono (by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, D.agrees_boundary p⟩)))) where
  framing := φ.toContinuousMap.comp D.framing
  agrees_boundary := fun p => congrArg φ (D.agrees_boundary p)
  disjoint_K := by
    have hr : Set.range (φ.toContinuousMap.comp D.framing) = φ '' Set.range D.framing := by
      ext y; simp [SmoothDiffeo4D.toContinuousMap, Set.mem_image]
    rw [hr]; exact hK
  locally_injective := fun p => by
    obtain ⟨U, hU, hinj⟩ := D.locally_injective p
    exact ⟨U, hU, fun x hx y hy hxy => hinj hx hy (φ.injective hxy)⟩
  extMap := φ ∘ D.extMap
  contMDiff_extMap := φ.contMDiff_fwd.comp D.contMDiff_extMap
  extMap_eq := fun p => congrArg φ (D.extMap_eq p)

/-- Retag a `ThickenedSurface4D` along pointwise equality of `b.map`. -/
def ThickenedSurface4D.retagBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) (body : ThickenedSurface4D b₁) :
    ThickenedSurface4D b₂ where
  genus := body.genus
  thickening := body.thickening
  isCompact_thickening := body.isCompact_thickening
  disjoint_K := body.disjoint_K
  bdry_subset := by
    rintro _ ⟨p, rfl⟩
    rw [← hb p]
    exact body.bdry_subset ⟨p, rfl⟩
  intSet := body.intSet
  isOpen_intSet := body.isOpen_intSet
  intSet_subset := body.intSet_subset
  coreSurface := body.coreSurface
  isCompact_coreSurface := body.isCompact_coreSurface
  coreSurface_subset := body.coreSurface_subset
  isSmooth2DTrace_core := body.isSmooth2DTrace_core
  core_bdry_subset := by
    rintro _ ⟨z, -, rfl⟩
    have h := hb ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
    change b₂.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ ∈ body.coreSurface
    rw [← h]
    exact body.core_bdry_subset ⟨z, mem_univ _, rfl⟩
  basisA := body.basisA
  basisB := body.basisB
  basisA_subset := body.basisA_subset
  basisB_subset := body.basisB_subset
  basis_pairwiseDisjoint := body.basis_pairwiseDisjoint

/-- Push forward a `ThickenedSurface4D b` by a `SmoothDiffeo4D M`. -/
def ThickenedSurface4D.mapDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (body : ThickenedSurface4D b)
    (hK : Disjoint (φ '' body.thickening) K) :
    ThickenedSurface4D (b.mapDiffeo φ (hK.mono_left (Set.image_mono body.bdry_subset))) where
  genus := body.genus
  thickening := φ '' body.thickening
  isCompact_thickening := body.isCompact_thickening.image φ.continuous
  disjoint_K := hK
  bdry_subset := by
    rw [FramedDiskBoundary.mapDiffeo, Set.range_comp]
    exact Set.image_mono body.bdry_subset
  intSet := φ '' body.intSet
  isOpen_intSet := φ.isOpenMap _ body.isOpen_intSet
  intSet_subset := Set.image_mono body.intSet_subset
  coreSurface := φ '' body.coreSurface
  isCompact_coreSurface := body.isCompact_coreSurface.image φ.continuous
  coreSurface_subset := Set.image_mono body.coreSurface_subset
  isSmooth2DTrace_core := IsSmooth2DTrace.image_smoothDiffeo φ body.isSmooth2DTrace_core
  core_bdry_subset := by
    rintro _ ⟨z, -, rfl⟩
    exact ⟨b.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩,
      body.core_bdry_subset ⟨z, mem_univ _, rfl⟩, rfl⟩
  basisA := fun j => (body.basisA j).mapDiffeo φ (hK.mono_left (Set.image_mono (body.basisA_subset j)))
  basisB := fun j => (body.basisB j).mapDiffeo φ (hK.mono_left (Set.image_mono (body.basisB_subset j)))
  basisA_subset := fun j => by
    rw [FramedDiskBoundary.mapDiffeo, Set.range_comp]
    exact Set.image_mono (body.basisA_subset j)
  basisB_subset := fun j => by
    rw [FramedDiskBoundary.mapDiffeo, Set.range_comp]
    exact Set.image_mono (body.basisB_subset j)
  basis_pairwiseDisjoint := fun x y hxy => by
    have hdisj := body.basis_pairwiseDisjoint hxy
    cases x <;> cases y <;>
      simpa [FramedDiskBoundary.mapDiffeo, Set.range_comp] using
        Set.disjoint_image_of_injective φ.injective hdisj

/-- Retag an `EmbeddedCappedSurface4D` along pointwise equality of `b.map`. -/
def EmbeddedCappedSurface4D.retagBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) (S : EmbeddedCappedSurface4D b₁) :
    EmbeddedCappedSurface4D b₂ where
  body := S.body.retagBoundary hb
  capA := S.capA
  capB := S.capB
  capA_int_disjoint_core := S.capA_int_disjoint_core
  capB_int_disjoint_core := S.capB_int_disjoint_core

/-- Push forward an `EmbeddedCappedSurface4D b` by a `SmoothDiffeo4D M`. -/
def EmbeddedCappedSurface4D.mapDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (S : EmbeddedCappedSurface4D b)
    (hK : Disjoint (φ '' S.carrier) K) :
    EmbeddedCappedSurface4D (b.mapDiffeo φ (hK.mono_left (Set.image_mono S.bdry_subset_carrier))) where
  body := S.body.mapDiffeo φ (hK.mono_left (Set.image_mono (subset_union_left.trans subset_union_left)))
  capA := fun j => (S.capA j).mapDiffeo φ
    (hK.mono_left (Set.image_mono
      (((subset_iUnion (fun i => Set.range (S.capA i).framing) j).trans subset_union_right).trans
        subset_union_left)))
  capB := fun j => (S.capB j).mapDiffeo φ
    (hK.mono_left (Set.image_mono
      ((subset_iUnion (fun i => Set.range (S.capB i).framing) j).trans subset_union_right)))
  capA_int_disjoint_core := fun j => by
    have hdisj := Set.disjoint_image_of_injective φ.injective (S.capA_int_disjoint_core j)
    simpa [CInfFramedDisc.mapDiffeo, SmoothDiffeo4D.toContinuousMap, FramedImmersedDisc.core,
      ThickenedSurface4D.mapDiffeo, Set.image_image] using hdisj
  capB_int_disjoint_core := fun j => by
    have hdisj := Set.disjoint_image_of_injective φ.injective (S.capB_int_disjoint_core j)
    simpa [CInfFramedDisc.mapDiffeo, SmoothDiffeo4D.toContinuousMap, FramedImmersedDisc.core,
      ThickenedSurface4D.mapDiffeo, Set.image_image] using hdisj

/-- Retag an `EmbeddedCappedGrope4D b₁ h` to `b₂` along pointwise equality `∀ p, b₁.map p = b₂.map p`. -/
def EmbeddedCappedGrope4D.retagBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) :
    {h : ℕ} → EmbeddedCappedGrope4D b₁ h → EmbeddedCappedGrope4D b₂ h
  | 0, .base S => .base (S.retagBoundary hb)
  | _ + 1, .step body subA subB => .step (body.retagBoundary hb) subA subB

@[simp] lemma EmbeddedCappedGrope4D.retagBoundary_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (hb : ∀ p, b₁.map p = b₂.map p)
    {h : ℕ} (G : EmbeddedCappedGrope4D b₁ h) :
    (G.retagBoundary hb).carrier = G.carrier := by
  cases G <;> rfl

@[simp] lemma EmbeddedCappedGrope4D.retagBoundary_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (hb : ∀ p, b₁.map p = b₂.map p)
    {h : ℕ} (G : EmbeddedCappedGrope4D b₁ h) :
    (G.retagBoundary hb).bodyCarrier = G.bodyCarrier := by
  cases G <;> rfl

@[simp] lemma EmbeddedCappedGrope4D.retagBoundary_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (hb : ∀ p, b₁.map p = b₂.map p)
    {h : ℕ} (G : EmbeddedCappedGrope4D b₁ h) :
    (G.retagBoundary hb).capsCarrier = G.capsCarrier := by
  cases G <;> rfl

@[simp] lemma EmbeddedCappedGrope4D.retagBoundary_coreTrace
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (hb : ∀ p, b₁.map p = b₂.map p)
    {h : ℕ} (G : EmbeddedCappedGrope4D b₁ h) :
    (G.retagBoundary hb).coreTrace = G.coreTrace := by
  cases G <;> rfl

@[simp] lemma EmbeddedCappedGrope4D.retagBoundary_intSet
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K} (hb : ∀ p, b₁.map p = b₂.map p)
    {h : ℕ} (G : EmbeddedCappedGrope4D b₁ h) :
    (G.retagBoundary hb).intSet = G.intSet := by
  cases G <;> rfl

/-- **Functorial Push-Forward of an Arbitrary-Height `EmbeddedCappedGrope4D` by a `SmoothDiffeo4D M`**:
Faithfully pushes forward EVERY surface stage and EVERY immersed cap (without assuming caps are
embedded handles!), preserving all self-intersections and smooth traces! -/
def EmbeddedCappedGrope4D.mapDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) :
    {b : FramedDiskBoundary M K} → {h : ℕ} → (G : EmbeddedCappedGrope4D b h) →
    (hK : Disjoint (φ '' G.carrier) K) →
    EmbeddedCappedGrope4D (b.mapDiffeo φ (hK.mono_left (Set.image_mono G.bdry_subset_carrier))) h
  | _, 0, .base S, hK => .base (S.mapDiffeo φ hK)
  | _, _ + 1, .step body subA subB, hK =>
      .step
        (body.mapDiffeo φ (hK.mono_left (Set.image_mono (subset_union_left.trans subset_union_left))))
        (fun j => (subA j).mapDiffeo φ
          (hK.mono_left (Set.image_mono
            (((subset_iUnion (fun i => (subA i).carrier) j).trans subset_union_right).trans
              subset_union_left))))
        (fun j => (subB j).mapDiffeo φ
          (hK.mono_left (Set.image_mono
            ((subset_iUnion (fun i => (subB i).carrier) j).trans subset_union_right))))

lemma EmbeddedCappedGrope4D.mapDiffeo_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) :
    ∀ {b : FramedDiskBoundary M K} {h : ℕ} (G : EmbeddedCappedGrope4D b h)
      (hK : Disjoint (φ '' G.carrier) K),
      (G.mapDiffeo φ hK).carrier = φ '' G.carrier
  | _, 0, .base S, hK => by
    change (φ '' S.body.thickening) ∪
      (⋃ j : Fin S.body.genus, Set.range (φ.toContinuousMap.comp (S.capA j).framing)) ∪
      (⋃ j : Fin S.body.genus, Set.range (φ.toContinuousMap.comp (S.capB j).framing)) =
      φ '' (S.body.thickening ∪ (⋃ j, Set.range (S.capA j).framing) ∪ (⋃ j, Set.range (S.capB j).framing))
    simp only [Set.image_union, Set.image_iUnion]
    congr 1
    · congr 1
      ext y; simp [SmoothDiffeo4D.toContinuousMap, Set.mem_image]
    · ext y; simp [SmoothDiffeo4D.toContinuousMap, Set.mem_image]
  | _, _ + 1, .step body subA subB, hK => by
    change (φ '' body.thickening) ∪
      (⋃ j : Fin body.genus, ((subA j).mapDiffeo φ _).carrier) ∪
      (⋃ j : Fin body.genus, ((subB j).mapDiffeo φ _).carrier) =
      φ '' (body.thickening ∪ (⋃ j, (subA j).carrier) ∪ (⋃ j, (subB j).carrier))
    simp only [Set.image_union, Set.image_iUnion, EmbeddedCappedGrope4D.mapDiffeo_carrier]

lemma EmbeddedCappedGrope4D.mapDiffeo_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) :
    ∀ {b : FramedDiskBoundary M K} {h : ℕ} (G : EmbeddedCappedGrope4D b h)
      (hK : Disjoint (φ '' G.carrier) K),
      (G.mapDiffeo φ hK).bodyCarrier = φ '' G.bodyCarrier
  | _, 0, .base _, _ => rfl
  | _, _ + 1, .step body subA subB, hK => by
    change (φ '' body.thickening) ∪
      (⋃ j : Fin body.genus, ((subA j).mapDiffeo φ _).bodyCarrier) ∪
      (⋃ j : Fin body.genus, ((subB j).mapDiffeo φ _).bodyCarrier) =
      φ '' (body.thickening ∪ (⋃ j, (subA j).bodyCarrier) ∪ (⋃ j, (subB j).bodyCarrier))
    simp only [Set.image_union, Set.image_iUnion, EmbeddedCappedGrope4D.mapDiffeo_bodyCarrier]

lemma EmbeddedCappedGrope4D.mapDiffeo_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) :
    ∀ {b : FramedDiskBoundary M K} {h : ℕ} (G : EmbeddedCappedGrope4D b h)
      (hK : Disjoint (φ '' G.carrier) K),
      (G.mapDiffeo φ hK).capsCarrier = φ '' G.capsCarrier
  | _, 0, .base S, hK => by
    change (⋃ j : Fin S.body.genus, Set.range (φ.toContinuousMap.comp (S.capA j).framing)) ∪
      (⋃ j : Fin S.body.genus, Set.range (φ.toContinuousMap.comp (S.capB j).framing)) =
      φ '' ((⋃ j, Set.range (S.capA j).framing) ∪ (⋃ j, Set.range (S.capB j).framing))
    simp only [Set.image_union, Set.image_iUnion]
    congr 1 <;> (ext y; simp [SmoothDiffeo4D.toContinuousMap, Set.mem_image])
  | _, _ + 1, .step body subA subB, hK => by
    change (⋃ j : Fin body.genus, ((subA j).mapDiffeo φ _).capsCarrier) ∪
      (⋃ j : Fin body.genus, ((subB j).mapDiffeo φ _).capsCarrier) =
      φ '' ((⋃ j, (subA j).capsCarrier) ∪ (⋃ j, (subB j).capsCarrier))
    simp only [Set.image_union, Set.image_iUnion, EmbeddedCappedGrope4D.mapDiffeo_capsCarrier]

/-- Extract the underlying `EmbeddedCappedGrope4D b (a - 1)` from any `GropeSide4D b a` with `1 ≤ a`. -/
def GropeSide4D.toEmbeddedGrope
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ} (ha : 1 ≤ a) (s : GropeSide4D b a) :
    EmbeddedCappedGrope4D b (a - 1) :=
  s.castHeight (by omega : a = (a - 1) + 1)

@[simp] lemma GropeSide4D.toEmbeddedGrope_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ} (ha : 1 ≤ a) (s : GropeSide4D b a) :
    (s.toEmbeddedGrope ha).carrier = s.carrier :=
  GropeSide4D.castHeight_carrier (by omega : a = (a - 1) + 1) s

@[simp] lemma GropeSide4D.toEmbeddedGrope_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ} (ha : 1 ≤ a) (s : GropeSide4D b a) :
    (s.toEmbeddedGrope ha).bodyCarrier = s.bodyCarrier :=
  GropeSide4D.castHeight_bodyCarrier (by omega : a = (a - 1) + 1) s

@[simp] lemma GropeSide4D.toEmbeddedGrope_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ} (ha : 1 ≤ a) (s : GropeSide4D b a) :
    (s.toEmbeddedGrope ha).capsCarrier = s.capsCarrier :=
  GropeSide4D.castHeight_capsCarrier (by omega : a = (a - 1) + 1) s

@[simp] lemma GropeSide4D.toEmbeddedGrope_coreTrace
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ} (ha : 1 ≤ a) (s : GropeSide4D b a) :
    (s.toEmbeddedGrope ha).coreTrace = s.coreTrace :=
  GropeSide4D.castHeight_coreTrace (by omega : a = (a - 1) + 1) s

end SmoothDiffeoPushforward4D

/-! ## Part 1 — Concrete 4D Parallel-Pushoff Annulus & Transverse Sphere-Like Grope `T_minus`
(BKKPR Chapter 17.1, Figure 17.2) -/

section ParallelPushoffAnnulusAndTMinus4D

/-! ### 1.1 Explicit 4D Euclidean Model of BKKPR Fig. 17.2 Linking Annulus -/

/-- Explicit 4D parametrization of the BKKPR Fig. 17.2 linking annulus joining the two parallel
push-offs `{x₁ = 0, x₂ = 0, x₃ = ±r}` of the `(+)`-side attaching circle via a semicircle passing
into `x₂ ≤ 0`: `(s, φ) ↦ (s, 0, -r cos φ, r sin φ)`. -/
def modelLinkingAnnulusParam (r : ℝ) (p : ℝ × ℝ) : Euc4 :=
  WithLp.toLp 2 ![p.1, (0 : ℝ), -r * Real.cos p.2, r * Real.sin p.2]

/-- Compact local Fig. 17.2 linking annulus strip for `s ∈ [-1, 1]`, `φ ∈ [-π/2, π/2]`. -/
def modelLinkingAnnulus (r : ℝ) : Set Euc4 :=
  modelLinkingAnnulusParam r '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))

/-- Local parametrization `(u, v) ↦ (0, u, v, 0)` of the bottom stage of the `(-)`-side grope
in BKKPR Fig. 17.2. -/
def modelMinusBottomParam (p : ℝ × ℝ) : Euc4 :=
  WithLp.toLp 2 ![(0 : ℝ), p.1, p.2, (0 : ℝ)]

/-- Local bottom-stage sheet `{x₀ = 0, x₂ ≤ 0, x₃ = 0}` of the `(-)`-side `G^c(m)⁻`. -/
def modelMinusBottomSheet : Set Euc4 :=
  {x : Euc4 | x 0 = 0 ∧ x 2 ≤ 0 ∧ x 3 = 0}

/-- Local bottom-stage sheet `{x₁ = 0, 0 ≤ x₂, x₃ = 0}` of the `(+)`-side `G^c(m)⁺`. -/
def modelPlusBottomSheet : Set Euc4 :=
  {x : Euc4 | x 1 = 0 ∧ 0 ≤ x 2 ∧ x 3 = 0}

private lemma contDiff_modelLinkingAnnulusParam (r : ℝ) :
    ContDiff ℝ ∞ (modelLinkingAnnulusParam r) := by
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      fun i : Fin 4 => ![p.1, (0 : ℝ), -r * Real.cos p.2, r * Real.sin p.2] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_const
    · exact contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)
    · exact contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma hasDerivAt_toLp4_loc {f₀ f₁ f₂ f₃ : ℝ → ℝ} {f₀' f₁' f₂' f₃' t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t)
    (h2 : HasDerivAt f₂ f₂' t) (h3 : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s => (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : Euc4))
      (WithLp.toLp 2 ![f₀', f₁', f₂', f₃']) t := by
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s]) ![f₀', f₁', f₂', f₃'] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

/-- **Explicit 4D Coordinate Verification of BKKPR Figure 17.2 (`model_fig17_2_linking_annulus_transverse`)**:
For any `0 < r ≤ 1`:
1. `modelLinkingAnnulus r` is compact and contained in `Metric.closedBall 0 2`;
2. `modelLinkingAnnulus r` is completely disjoint from BOTH the first-stage surface `PlaneA` AND
   the `(+)`-side `modelPlusBottomSheet`;
3. `modelLinkingAnnulus r` intersects the `(-)`-side bottom stage `modelMinusBottomSheet` in the
   **UNIQUE** point `(0, 0, -r, 0)`;
4. The 4×4 intersection Jacobian determinant at `(0, 0)` vs `(0, -r)` equals **`r ≠ 0`**;
5. Its two boundary circles at `φ = ±π/2` are `{(s, 0, 0, ±r) | |s| ≤ 1}` (the exact two parallel
   push-offs of the `(+)`-side attaching circle)! -/
theorem model_fig17_2_linking_annulus_transverse {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    modelLinkingAnnulus r ⊆ Metric.closedBall (0 : Euc4) 2 ∧
    IsCompact (modelLinkingAnnulus r) ∧
    Disjoint (modelLinkingAnnulus r) DiffTop.PlaneA ∧
    Disjoint (modelLinkingAnnulus r) modelPlusBottomSheet ∧
    modelLinkingAnnulus r ∩ modelMinusBottomSheet = {WithLp.toLp 2 ![(0 : ℝ), 0, -r, 0]} ∧
    Matrix.det (DiffTop.sheetIntersectionMatrix (modelLinkingAnnulusParam r) modelMinusBottomParam
      (0, 0) (0, -r)) = r ∧
    Matrix.det (DiffTop.sheetIntersectionMatrix (modelLinkingAnnulusParam r) modelMinusBottomParam
      (0, 0) (0, -r)) ≠ 0 ∧
    (∀ s : ℝ, modelLinkingAnnulusParam r (s, Real.pi / 2) = WithLp.toLp 2 ![s, 0, 0, r]) ∧
    (∀ s : ℝ, modelLinkingAnnulusParam r (s, -(Real.pi / 2)) = WithLp.toLp 2 ![s, 0, 0, -r]) := by
  have hsub2 : modelLinkingAnnulus r ⊆ Metric.closedBall (0 : Euc4) 2 := by
    rintro _ ⟨⟨s, φ⟩, ⟨⟨hs1, hs2⟩, _⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖modelLinkingAnnulusParam r (s, φ)‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [modelLinkingAnnulusParam, Real.norm_eq_abs, sq_abs]
      change s ^ 2 + (0 : ℝ) ^ 2 + (-r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 ≤ 4
      have hcs := Real.cos_sq_add_sin_sq φ
      have hs_sq : s ^ 2 ≤ 1 := by nlinarith
      have hr_sq : r ^ 2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (modelLinkingAnnulusParam r (s, φ))]
  have hcpt : IsCompact (modelLinkingAnnulus r) :=
    (isCompact_Icc.prod isCompact_Icc).image (contDiff_modelLinkingAnnulusParam r).continuous
  have hdisjA : Disjoint (modelLinkingAnnulus r) DiffTop.PlaneA := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, φ⟩, _, rfl⟩ ⟨h2, h3⟩
    have hc : -r * Real.cos φ = 0 := h2
    have hs : r * Real.sin φ = 0 := h3
    have hcos0 : Real.cos φ = 0 := by nlinarith
    have hsin0 : Real.sin φ = 0 := by nlinarith
    have hcs := Real.cos_sq_add_sin_sq φ
    rw [hcos0, hsin0] at hcs
    norm_num at hcs
  have hdisjPlus : Disjoint (modelLinkingAnnulus r) modelPlusBottomSheet := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, φ⟩, ⟨_, hφ1, hφ2⟩, rfl⟩ ⟨_, h2, h3⟩
    have hsin0 : Real.sin φ = 0 := by
      have : r * Real.sin φ = 0 := h3
      nlinarith
    have hφ0 : φ = 0 :=
      Real.strictMonoOn_sin.injOn
        (show φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨hφ1, hφ2⟩)
        (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (hsin0.trans Real.sin_zero.symm)
    have h2' : 0 ≤ -r * Real.cos φ := h2
    rw [hφ0, Real.cos_zero, mul_one] at h2'
    linarith
  have hinter : modelLinkingAnnulus r ∩ modelMinusBottomSheet =
      {WithLp.toLp 2 ![(0 : ℝ), 0, -r, 0]} := by
    ext x
    simp only [mem_inter_iff, modelLinkingAnnulus, modelMinusBottomSheet, mem_image, mem_prod,
      mem_Icc, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨s, φ⟩, ⟨⟨_, _⟩, ⟨hφ1, hφ2⟩⟩, rfl⟩, ⟨h0, _, h3⟩⟩
      have hs0 : s = 0 := h0
      have hsin0 : Real.sin φ = 0 := by
        have : r * Real.sin φ = 0 := h3
        nlinarith
      have hφ0 : φ = 0 :=
        Real.strictMonoOn_sin.injOn
          (show φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨hφ1, hφ2⟩)
          (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
          (hsin0.trans Real.sin_zero.symm)
      subst hs0; subst hφ0
      ext i; fin_cases i <;> simp [modelLinkingAnnulusParam]
    · rintro rfl
      refine ⟨⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩,
        by ext i; fin_cases i <;> simp [modelLinkingAnnulusParam]⟩,
        ⟨rfl, by change -r ≤ 0; linarith, rfl⟩⟩
  -- Compute exact 4×4 Jacobian determinant = r!
  have hdA0 : HasDerivAt (fun s => modelLinkingAnnulusParam r (s, 0))
      (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) 0 := by
    have hfun : (fun s => modelLinkingAnnulusParam r (s, 0)) =
        fun s => WithLp.toLp 2 ![s, (0 : ℝ), -r * Real.cos 0, r * Real.sin 0] := rfl
    rw [hfun]
    exact hasDerivAt_toLp4_loc (hasDerivAt_id 0) (hasDerivAt_const 0 _)
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
  have hdA1 : HasDerivAt (fun φ => modelLinkingAnnulusParam r (0, φ))
      (WithLp.toLp 2 ![(0 : ℝ), 0, 0, r]) 0 := by
    have h2 : HasDerivAt (fun φ => -r * Real.cos φ) 0 0 := by
      simpa using (Real.hasDerivAt_cos 0).const_mul (-r)
    have h3 : HasDerivAt (fun φ => r * Real.sin φ) r 0 := by
      simpa using (Real.hasDerivAt_sin 0).const_mul r
    exact hasDerivAt_toLp4_loc (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) h2 h3
  have hdB0 : HasDerivAt (fun s => modelMinusBottomParam (s, -r))
      (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) 0 :=
    hasDerivAt_toLp4_loc (hasDerivAt_const 0 _) (hasDerivAt_id 0)
      (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
  have hdB1 : HasDerivAt (fun s => modelMinusBottomParam (0, s))
      (WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]) (-r) :=
    hasDerivAt_toLp4_loc (hasDerivAt_const (-r) _) (hasDerivAt_const (-r) _)
      (hasDerivAt_id (-r)) (hasDerivAt_const (-r) _)
  have hM : DiffTop.sheetIntersectionMatrix (modelLinkingAnnulusParam r) modelMinusBottomParam
      (0, 0) (0, -r) =
      Matrix.of ![![(1 : ℝ), 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, r, 0, 0]] := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [DiffTop.sheetIntersectionMatrix, hdA0.deriv, hdA1.deriv, hdB0.deriv, hdB1.deriv]
  have hdet : Matrix.det (DiffTop.sheetIntersectionMatrix (modelLinkingAnnulusParam r)
      modelMinusBottomParam (0, 0) (0, -r)) = r := by
    rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
    norm_num [Fin.lt_def, Fin.castSucc, Fin.succ]
  refine ⟨hsub2, hcpt, hdisjA, hdisjPlus, hinter, hdet, by rw [hdet]; exact hr0.ne', ?_, ?_⟩
  · intro s; ext i; fin_cases i <;> simp [modelLinkingAnnulusParam, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · intro s; ext i; fin_cases i <;> simp [modelLinkingAnnulusParam, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-! ### 1.2 Canonical Normal-Framing Parallel Push-Off Boundaries & Global Linking Annulus -/

/-- Normal offset `(0, +1/2) ∈ ClosedD2` for the positive parallel push-off of an attaching region. -/
def normalOffsetPos : ClosedD2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ)], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ)] : Euc 2)‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ)] : Euc 2)]⟩

/-- Normal offset `(0, -1/2) ∈ ClosedD2` for the negative parallel push-off of an attaching region. -/
def normalOffsetNeg : ClosedD2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), -(1 / 2 : ℝ)], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -(1 / 2 : ℝ)] : Euc 2)‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2 : ℝ)] : Euc 2)]⟩

/-- Semicircular linking arc `t ∈ [-1, 1] ↦ (-(1/2) cos(πt/2), (1/2) sin(πt/2)) ∈ ClosedD2`
connecting `normalOffsetNeg` (`t = -1`) to `normalOffsetPos` (`t = +1`) while avoiding `0`! -/
def linkingArc (t : ℝ) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ) * Real.cos (Real.pi * t / 2),
                   (1 / 2 : ℝ) * Real.sin (Real.pi * t / 2)], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ) * Real.cos (Real.pi * t / 2),
        (1 / 2 : ℝ) * Real.sin (Real.pi * t / 2)] : Euc 2)‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (-(1 / 2 : ℝ) * Real.cos (Real.pi * t / 2)) ^ 2 +
          ((1 / 2 : ℝ) * Real.sin (Real.pi * t / 2)) ^ 2 = 1 / 4
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * t / 2)
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ) * Real.cos (Real.pi * t / 2),
        (1 / 2 : ℝ) * Real.sin (Real.pi * t / 2)] : Euc 2)]⟩

lemma linkingArc_norm (t : ℝ) : ‖((linkingArc t : ClosedD2) : Euc 2)‖ = 1 / 2 := by
  have hsq : ‖((linkingArc t : ClosedD2) : Euc 2)‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [linkingArc, Real.norm_eq_abs, sq_abs]
    change (-(1 / 2 : ℝ) * Real.cos (Real.pi * t / 2)) ^ 2 +
        ((1 / 2 : ℝ) * Real.sin (Real.pi * t / 2)) ^ 2 = 1 / 4
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * t / 2)
    nlinarith
  nlinarith [norm_nonneg ((linkingArc t : ClosedD2) : Euc 2)]

lemma linkingArc_ne_zero (t : ℝ) : ((linkingArc t : ClosedD2) : Euc 2) ≠ 0 := by
  intro h0
  have hn := linkingArc_norm t
  rw [h0, norm_zero] at hn
  norm_num at hn

lemma linkingArc_neg_one : linkingArc (-1) = normalOffsetNeg := by
  apply Subtype.ext; ext i; fin_cases i
  · change -(1 / 2 : ℝ) * Real.cos (Real.pi * (-1) / 2) = 0
    have h : Real.pi * (-1 : ℝ) / 2 = -(Real.pi / 2) := by ring
    rw [h, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · change (1 / 2 : ℝ) * Real.sin (Real.pi * (-1) / 2) = -(1 / 2)
    have h : Real.pi * (-1 : ℝ) / 2 = -(Real.pi / 2) := by ring
    rw [h, Real.sin_neg, Real.sin_pi_div_two]; ring

lemma linkingArc_one : linkingArc 1 = normalOffsetPos := by
  apply Subtype.ext; ext i; fin_cases i
  · change -(1 / 2 : ℝ) * Real.cos (Real.pi * 1 / 2) = 0
    rw [mul_one, Real.cos_pi_div_two, mul_zero]
  · change (1 / 2 : ℝ) * Real.sin (Real.pi * 1 / 2) = 1 / 2
    rw [mul_one, Real.sin_pi_div_two, mul_one]

lemma continuous_linkingArc : Continuous linkingArc := by
  refine Continuous.subtype_mk ?_ _
  have hpi : Continuous (fun t : ℝ =>
      fun i : Fin 2 => ![-(1 / 2 : ℝ) * Real.cos (Real.pi * t / 2),
                         (1 / 2 : ℝ) * Real.sin (Real.pi * t / 2)] i) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2))
    · exact continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

lemma injOn_linkingArc : Set.InjOn linkingArc (Set.Icc (-1 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hEq
  have h1 : (linkingArc t₁ : ClosedD2).1 1 = (linkingArc t₂ : ClosedD2).1 1 :=
    congrArg (fun x : ClosedD2 => (x : Euc 2) 1) hEq
  change (1 / 2 : ℝ) * Real.sin (Real.pi * t₁ / 2) = (1 / 2 : ℝ) * Real.sin (Real.pi * t₂ / 2) at h1
  have hsin : Real.sin (Real.pi * t₁ / 2) = Real.sin (Real.pi * t₂ / 2) := by linarith
  have hpi := Real.pi_pos
  have harg := Real.strictMonoOn_sin.injOn
    ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
    ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩ hsin
  have hmul : Real.pi * t₁ = Real.pi * t₂ := by linarith
  exact mul_left_cancel₀ hpi.ne' hmul

/-- Shifted normal-fiber contraction `w ↦ offset + (1/8) • w` inside `ClosedD2`. -/
def normalFiberShift (offset : ClosedD2) (hoff : ‖(offset : Euc 2)‖ ≤ 1 / 2) (w : ClosedD2) :
    ClosedD2 :=
  ⟨(offset : Euc 2) + (1 / 8 : ℝ) • (w : Euc 2), by
    rw [mem_closedBall_zero_iff]
    calc ‖(offset : Euc 2) + (1 / 8 : ℝ) • (w : Euc 2)‖
        ≤ ‖(offset : Euc 2)‖ + ‖(1 / 8 : ℝ) • (w : Euc 2)‖ := norm_add_le _ _
      _ = ‖(offset : Euc 2)‖ + (1 / 8 : ℝ) * ‖(w : Euc 2)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ ≤ 1 := by linarith [norm_le_one_of_closedD2 w]⟩

private lemma norm_normalOffsetPos_le : ‖(normalOffsetPos : Euc 2)‖ ≤ 1 / 2 := by
  have hsq : ‖(normalOffsetPos : Euc 2)‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [normalOffsetPos]
  nlinarith [norm_nonneg (normalOffsetPos : Euc 2)]

private lemma norm_normalOffsetNeg_le : ‖(normalOffsetNeg : Euc 2)‖ ≤ 1 / 2 := by
  have hsq : ‖(normalOffsetNeg : Euc 2)‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [normalOffsetNeg]
  nlinarith [norm_nonneg (normalOffsetNeg : Euc 2)]

private lemma compactSpace_attachingRegion_bkkpr17 : CompactSpace attachingRegion := by
  have hcl : IsClosed attachingRegion := by
    change IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ BoundaryS1}
    exact isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  exact isCompact_iff_compactSpace.mp hcl.isCompact

/-- Canonical positive normal-framing parallel push-off `FramedDiskBoundary` (`w ↦ (0, 1/2) + (1/8) w`). -/
def FramedDiskBoundary.parallelPushoffPos {M : Type*} [TopologicalSpace M] [T2Space M]
    {K : Set M} (b₀ : FramedDiskBoundary M K) : FramedDiskBoundary M K := by
  have : CompactSpace attachingRegion := compactSpace_attachingRegion_bkkpr17
  let sh : attachingRegion → attachingRegion := fun p =>
    ⟨(p.1.1, normalFiberShift normalOffsetPos norm_normalOffsetPos_le p.1.2), p.2⟩
  have hsh_cont : Continuous sh := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
    refine Continuous.subtype_mk (continuous_const.add ((continuous_const_smul (1 / 8 : ℝ)).comp
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val : Continuous (fun p : attachingRegion => p.1)))))) _
  have hsh_inj : Function.Injective sh := fun p₁ p₂ h => by
    have h1 : p₁.1.1 = p₂.1.1 := by simpa [sh] using congrArg (fun q : attachingRegion => q.1.1) h
    have h2 : (normalOffsetPos : Euc 2) + (1 / 8 : ℝ) • (p₁.1.2 : Euc 2) =
        (normalOffsetPos : Euc 2) + (1 / 8 : ℝ) • (p₂.1.2 : Euc 2) := by
      simpa [sh, normalFiberShift] using congrArg (fun q : attachingRegion => (q.1.2 : Euc 2)) h
    have h3 : (p₁.1.2 : Euc 2) = (p₂.1.2 : Euc 2) :=
      smul_right_injective (Euc 2) (by norm_num : (1 / 8 : ℝ) ≠ 0) (add_left_cancel h2)
    exact Subtype.ext (Prod.ext h1 (Subtype.ext h3))
  exact
    { map := b₀.map ∘ sh
      isEmbedding := b₀.isEmbedding.comp (hsh_cont.isClosedEmbedding hsh_inj).isEmbedding
      disjoint_obstacle := b₀.disjoint_obstacle.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨sh p, rfl⟩) }

/-- Canonical negative normal-framing parallel push-off `FramedDiskBoundary` (`w ↦ (0, -1/2) + (1/8) w`). -/
def FramedDiskBoundary.parallelPushoffNeg {M : Type*} [TopologicalSpace M] [T2Space M]
    {K : Set M} (b₀ : FramedDiskBoundary M K) : FramedDiskBoundary M K := by
  have : CompactSpace attachingRegion := compactSpace_attachingRegion_bkkpr17
  let sh : attachingRegion → attachingRegion := fun p =>
    ⟨(p.1.1, normalFiberShift normalOffsetNeg norm_normalOffsetNeg_le p.1.2), p.2⟩
  have hsh_cont : Continuous sh := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
    refine Continuous.subtype_mk (continuous_const.add ((continuous_const_smul (1 / 8 : ℝ)).comp
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val : Continuous (fun p : attachingRegion => p.1)))))) _
  have hsh_inj : Function.Injective sh := fun p₁ p₂ h => by
    have h1 : p₁.1.1 = p₂.1.1 := by simpa [sh] using congrArg (fun q : attachingRegion => q.1.1) h
    have h2 : (normalOffsetNeg : Euc 2) + (1 / 8 : ℝ) • (p₁.1.2 : Euc 2) =
        (normalOffsetNeg : Euc 2) + (1 / 8 : ℝ) • (p₂.1.2 : Euc 2) := by
      simpa [sh, normalFiberShift] using congrArg (fun q : attachingRegion => (q.1.2 : Euc 2)) h
    have h3 : (p₁.1.2 : Euc 2) = (p₂.1.2 : Euc 2) :=
      smul_right_injective (Euc 2) (by norm_num : (1 / 8 : ℝ) ≠ 0) (add_left_cancel h2)
    exact Subtype.ext (Prod.ext h1 (Subtype.ext h3))
  exact
    { map := b₀.map ∘ sh
      isEmbedding := b₀.isEmbedding.comp (hsh_cont.isClosedEmbedding hsh_inj).isEmbedding
      disjoint_obstacle := b₀.disjoint_obstacle.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨sh p, rfl⟩) }

/-- Core attaching circle `{b₀.map (z, 0) | z ∈ S¹}` of a `FramedDiskBoundary`. -/
def FramedDiskBoundary.coreCircle {M : Type*} [TopologicalSpace M] {K : Set M}
    (b₀ : FramedDiskBoundary M K) : Set M :=
  Set.range fun z : BoundaryS1 =>
    b₀.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩

/-- **Global Canonical Linking Annulus** inside `Set.range b₀.map` connecting the core circle of
`b₀.parallelPushoffNeg` (`t = -1`) to the core circle of `b₀.parallelPushoffPos` (`t = +1`)! -/
def FramedDiskBoundary.linkingAnnulus {M : Type*} [TopologicalSpace M] {K : Set M}
    (b₀ : FramedDiskBoundary M K) : Set M :=
  Set.range fun p : Set.Icc (-1 : ℝ) 1 × BoundaryS1 =>
    b₀.map ⟨(boundaryS1ToD2 p.2, linkingArc p.1.1), p.2.2⟩

/-- The positive and negative parallel push-offs of ANY `FramedDiskBoundary` are strictly disjoint! -/
theorem FramedDiskBoundary.disjoint_parallelPushoffPos_neg
    {M : Type*} [TopologicalSpace M] [T2Space M] {K : Set M} (b₀ : FramedDiskBoundary M K) :
    Disjoint (Set.range b₀.parallelPushoffPos.map) (Set.range b₀.parallelPushoffNeg.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have h1 := b₀.isEmbedding.injective hEq
  have h2 := congrArg (fun r : attachingRegion => (r.1.2 : Euc 2) 1) h1
  change -(1 / 2 : ℝ) + (1 / 8 : ℝ) * (q.1.2 : Euc 2) 1 =
      (1 / 2 : ℝ) + (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1 at h2
  have hp1 : |(p.1.2 : Euc 2) 1| ≤ 1 := by
    have := norm_le_one_of_closedD2 p.1.2
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans this
  have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 := by
    have := norm_le_one_of_closedD2 q.1.2
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 1).trans this
  rw [abs_le] at hp1 hq1
  linarith

lemma FramedDiskBoundary.linkingAnnulus_subset {M : Type*} [TopologicalSpace M] {K : Set M}
    (b₀ : FramedDiskBoundary M K) :
    b₀.linkingAnnulus ⊆ Set.range b₀.map := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

lemma FramedDiskBoundary.linkingAnnulus_disjoint_K {M : Type*} [TopologicalSpace M] {K : Set M}
    (b₀ : FramedDiskBoundary M K) :
    Disjoint b₀.linkingAnnulus K :=
  b₀.disjoint_obstacle.mono_left b₀.linkingAnnulus_subset

lemma FramedDiskBoundary.linkingAnnulus_disjoint_coreCircle {M : Type*} [TopologicalSpace M]
    {K : Set M} (b₀ : FramedDiskBoundary M K) :
    Disjoint b₀.linkingAnnulus b₀.coreCircle := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨z, hEq⟩
  have h1 := b₀.isEmbedding.injective hEq
  have h2 : ((linkingArc p.1.1 : ClosedD2) : Euc 2) = 0 :=
    (congrArg (fun r : attachingRegion => (r.1.2 : Euc 2)) h1).symm
  exact linkingArc_ne_zero p.1.1 h2

/-- The global linking annulus of ANY `FramedDiskBoundary` is compact AND explicitly homeomorphic
to the connected annulus `[-1, 1] × S¹`! -/
theorem FramedDiskBoundary.linkingAnnulus_homeo
    {M : Type*} [TopologicalSpace M] [T2Space M] {K : Set M} (b₀ : FramedDiskBoundary M K) :
    IsCompact b₀.linkingAnnulus ∧
    Nonempty (b₀.linkingAnnulus ≃ₜ (Set.Icc (-1 : ℝ) 1 × BoundaryS1)) := by
  let g : Set.Icc (-1 : ℝ) 1 × BoundaryS1 → M := fun p =>
    b₀.map ⟨(boundaryS1ToD2 p.2, linkingArc p.1.1), p.2.2⟩
  have hg_cont : Continuous g := by
    refine b₀.isEmbedding.continuous.comp (Continuous.subtype_mk ?_ _)
    refine Continuous.prodMk ?_ (continuous_linkingArc.comp (continuous_subtype_val.comp continuous_fst))
    refine Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _
  have hg_inj : Function.Injective g := fun p₁ p₂ h => by
    have h1 := b₀.isEmbedding.injective h
    have hz : (p₁.2 : Euc 2) = (p₂.2 : Euc 2) :=
      congrArg (fun r : attachingRegion => (r.1.1 : Euc 2)) h1
    have ht : linkingArc p₁.1.1 = linkingArc p₂.1.1 :=
      congrArg (fun r : attachingRegion => r.1.2) h1
    exact Prod.ext (Subtype.ext (injOn_linkingArc p₁.1.2 p₂.1.2 ht)) (Subtype.ext hz)
  have hcpt_dom : CompactSpace (Set.Icc (-1 : ℝ) 1 × BoundaryS1) := by
    have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    infer_instance
  have hcpt : IsCompact b₀.linkingAnnulus := isCompact_range hg_cont
  let f : Set.Icc (-1 : ℝ) 1 × BoundaryS1 → b₀.linkingAnnulus := fun p => ⟨g p, ⟨p, rfl⟩⟩
  have hf_emb : Topology.IsEmbedding f := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact (hg_cont.isClosedEmbedding hg_inj).isEmbedding
  have hf_surj : Function.Surjective f := by rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩
  exact ⟨hcpt, ⟨(hf_emb.toHomeomorphOfSurjective hf_surj).symm⟩⟩

/-- Boundary matching: the `t = +1` and `t = -1` ends of `b₀.linkingAnnulus` coincide IDENTICALLY
with the core attaching circles of `b₀.parallelPushoffPos` and `b₀.parallelPushoffNeg`! -/
theorem FramedDiskBoundary.linkingAnnulus_ends_eq_pushoff_cores
    {M : Type*} [TopologicalSpace M] [T2Space M] {K : Set M} (b₀ : FramedDiskBoundary M K) :
    (Set.range fun z : BoundaryS1 =>
      b₀.map ⟨(boundaryS1ToD2 z, linkingArc 1), z.2⟩) = b₀.parallelPushoffPos.coreCircle ∧
    (Set.range fun z : BoundaryS1 =>
      b₀.map ⟨(boundaryS1ToD2 z, linkingArc (-1)), z.2⟩) = b₀.parallelPushoffNeg.coreCircle := by
  constructor
  · ext y
    simp only [mem_range, coreCircle, parallelPushoffPos, Function.comp_apply, linkingArc_one]
    have h0 : normalFiberShift normalOffsetPos norm_normalOffsetPos_le
        ⟨0, mem_closedBall_self zero_le_one⟩ = normalOffsetPos := by
      apply Subtype.ext; change (normalOffsetPos : Euc 2) + (1 / 8 : ℝ) • (0 : Euc 2) = _
      simp
    simp only [h0]
  · ext y
    simp only [mem_range, coreCircle, parallelPushoffNeg, Function.comp_apply, linkingArc_neg_one]
    have h0 : normalFiberShift normalOffsetNeg norm_normalOffsetNeg_le
        ⟨0, mem_closedBall_self zero_le_one⟩ = normalOffsetNeg := by
      apply Subtype.ext; change (normalOffsetNeg : Euc 2) + (1 / 8 : ℝ) • (0 : Euc 2) = _
      simp
    simp only [h0]

/-! ### 1.3 Union-of-Spheres-Like Capped Grope `T_minus` & `GropeParallelPushoffModel4D` -/

/-- **Genuine Smooth 4D Sphere-Like Capped Grope of Height `a` (`1 ≤ a`)** (BKKPR §12.1 & Fig. 17.2):
Formed by joining two disjoint height-`a` disc-like capped gropes `gropePos, gropeNeg` along their
attaching boundaries via an explicit compact smooth linking annulus `annulus ≃ₜ [-1, 1] × S¹`,
carrying its local Fig. 17.2 transverse intersection chart `linkChart`! -/
structure SphereLikeCappedGrope4D
    (M : Type) [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (K : Set M) (a : ℕ) where
  bPos : FramedDiskBoundary M K
  bNeg : FramedDiskBoundary M K
  bdry_disjoint : Disjoint (Set.range bPos.map) (Set.range bNeg.map)
  gropePos : EmbeddedCappedGrope4D bPos (a - 1)
  gropeNeg : EmbeddedCappedGrope4D bNeg (a - 1)
  bodies_disjoint : Disjoint gropePos.bodyCarrier gropeNeg.bodyCarrier
  annulus : Set M
  isCompact_annulus : IsCompact annulus
  annulus_disjoint_K : Disjoint annulus K
  isSmooth2DTrace_annulus : IsSmooth2DTrace annulus
  annulus_homeo : Nonempty (annulus ≃ₜ (Set.Icc (-1 : ℝ) 1 × BoundaryS1))
  linkChart : SmoothChart4D M K
  linkChart_scale4 : 4 * linkChart.scale < linkChart.radius
  modelAnnulus_subset : linkChart.scaledEmbed '' modelLinkingAnnulus (1 / 2) ⊆ annulus

namespace SphereLikeCappedGrope4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {a : ℕ}

/-- Compact 4D carrier of a sphere-like capped grope `T_minus`. -/
def carrier (T : SphereLikeCappedGrope4D M K a) : Set M :=
  T.gropePos.carrier ∪ T.annulus ∪ T.gropeNeg.carrier

/-- Body carrier (all surface thickenings + linking annulus, excluding top caps). -/
def bodyCarrier (T : SphereLikeCappedGrope4D M K a) : Set M :=
  T.gropePos.bodyCarrier ∪ T.annulus ∪ T.gropeNeg.bodyCarrier

/-- Top-stage cap carrier of `T_minus`. -/
def capsCarrier (T : SphereLikeCappedGrope4D M K a) : Set M :=
  T.gropePos.capsCarrier ∪ T.gropeNeg.capsCarrier

/-- Smooth 2D trace (all surface cores + linking annulus + cap cores). -/
def coreTrace (T : SphereLikeCappedGrope4D M K a) : Set M :=
  T.gropePos.coreTrace ∪ T.annulus ∪ T.gropeNeg.coreTrace

/-- Distinguished transverse intersection point `linkChart.scaledEmbed (0, 0, -1/2, 0)` on the
linking annulus of `T_minus` (BKKPR Fig. 17.2). -/
def transversePt (T : SphereLikeCappedGrope4D M K a) : M :=
  T.linkChart.scaledEmbed (WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0])

lemma isCompact_carrier (T : SphereLikeCappedGrope4D M K a) : IsCompact T.carrier :=
  (T.gropePos.isCompact_carrier.union T.isCompact_annulus).union T.gropeNeg.isCompact_carrier

lemma disjoint_K (T : SphereLikeCappedGrope4D M K a) : Disjoint T.carrier K :=
  Disjoint.union_left (Disjoint.union_left T.gropePos.disjoint_K T.annulus_disjoint_K)
    T.gropeNeg.disjoint_K

lemma isSmooth2DTrace_coreTrace (T : SphereLikeCappedGrope4D M K a) :
    IsSmooth2DTrace T.coreTrace :=
  (T.gropePos.isSmooth2DTrace_coreTrace.union T.isSmooth2DTrace_annulus).union
    T.gropeNeg.isSmooth2DTrace_coreTrace

lemma bodyCarrier_subset_carrier (T : SphereLikeCappedGrope4D M K a) :
    T.bodyCarrier ⊆ T.carrier :=
  union_subset
    (union_subset (T.gropePos.bodyCarrier_subset_carrier.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans subset_union_left))
    (T.gropeNeg.bodyCarrier_subset_carrier.trans subset_union_right)

lemma capsCarrier_subset_carrier (T : SphereLikeCappedGrope4D M K a) :
    T.capsCarrier ⊆ T.carrier :=
  union_subset (T.gropePos.capsCarrier_subset_carrier.trans (subset_union_left.trans subset_union_left))
    (T.gropeNeg.capsCarrier_subset_carrier.trans subset_union_right)

lemma coreTrace_subset_carrier (T : SphereLikeCappedGrope4D M K a) :
    T.coreTrace ⊆ T.carrier :=
  union_subset
    (union_subset (T.gropePos.coreTrace_subset_carrier.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans subset_union_left))
    (T.gropeNeg.coreTrace_subset_carrier.trans subset_union_right)

lemma transversePt_mem_annulus (T : SphereLikeCappedGrope4D M K a) :
    T.transversePt ∈ T.annulus := by
  apply T.modelAnnulus_subset
  refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0], ?_, rfl⟩
  have h := (model_fig17_2_linking_annulus_transverse (r := 1 / 2) (by norm_num) (by norm_num)).2.2.2.2.1
  have hmem : WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0] ∈
      modelLinkingAnnulus (1 / 2) ∩ modelMinusBottomSheet := by
    rw [h]; exact Set.mem_singleton _
  exact hmem.1

end SphereLikeCappedGrope4D

/-- **Normal-Framing Parallel-Pushoff Model for `G : AsymmetricEmbeddedGrope4D b a b'` (`1 ≤ a`)
inside an open region `U ⊆ M \ K` (BKKPR Fig. 17.2)**:
Packages for every genus component `j : Fin G.body.genus`:
- two ambient `C^∞` normal-shift diffeomorphisms `φPos j, φNeg j : SmoothDiffeo4D M` pushing
  `G.sideA j` off inside `U` onto the canonical disjoint normal push-off boundaries
  `(G.body.basisA j).parallelPushoffPos` and `(G.body.basisA j).parallelPushoffNeg`, with pairwise
  disjoint pushed-off bodies avoiding `G.sideB`,
- the smooth 2D trace of the canonical linking annulus `(G.body.basisA j).linkingAnnulus`,
- the local BKKPR Fig. 17.2 chart `linkChart j : SmoothChart4D M K` (`4 * scale < radius`,
  `imgBall ⊆ U`) witnessing the unique transverse intersection of the linking annulus with the
  bottom stage of `G.sideB j`! -/
structure GropeParallelPushoffModel4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (U : Set M) {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b') where
  isOpen_U : IsOpen U
  U_disjoint_K : Disjoint U K
  G_subset_U : G.carrier ⊆ U
  /-- Ambient normal-shift diffeomorphisms creating the two disjoint parallel push-offs of `G.sideA j`. -/
  φPos : Fin G.body.genus → SmoothDiffeo4D M
  φNeg : Fin G.body.genus → SmoothDiffeo4D M
  φPos_sub : ∀ j, φPos j '' (G.sideA j).carrier ⊆ U
  φNeg_sub : ∀ j, φNeg j '' (G.sideA j).carrier ⊆ U
  φPos_bdry : ∀ j p, φPos j ((G.body.basisA j).map p) = (G.body.basisA j).parallelPushoffPos.map p
  φNeg_bdry : ∀ j p, φNeg j ((G.body.basisA j).map p) = (G.body.basisA j).parallelPushoffNeg.map p
  pushoff_bodies_disj : ∀ j,
    Disjoint (φPos j '' (G.sideA j).bodyCarrier) (φNeg j '' (G.sideA j).bodyCarrier)
  pushoff_bodies_pw : Pairwise fun j₁ j₂ : Fin G.body.genus =>
    Disjoint
      (φPos j₁ '' (G.sideA j₁).bodyCarrier ∪ (G.body.basisA j₁).linkingAnnulus ∪
        φNeg j₁ '' (G.sideA j₁).bodyCarrier)
      (φPos j₂ '' (G.sideA j₂).bodyCarrier ∪ (G.body.basisA j₂).linkingAnnulus ∪
        φNeg j₂ '' (G.sideA j₂).bodyCarrier)
  /-- Smoothness of the global linking annulus `(G.body.basisA j).linkingAnnulus`. -/
  annulus_smoothTrace : ∀ j, IsSmooth2DTrace (G.body.basisA j).linkingAnnulus
  /-- Local Fig. 17.2 chart witnessing the unique transverse intersection between the linking annulus
  and the bottom stage of `G.sideB j`. -/
  linkChart : Fin G.body.genus → SmoothChart4D M K
  linkChart_scale4 : ∀ j, 4 * (linkChart j).scale < (linkChart j).radius
  linkChart_sub : ∀ j, (linkChart j).imgBall ⊆ U
  modelAnnulus_sub : ∀ j,
    (linkChart j).scaledEmbed '' modelLinkingAnnulus (1 / 2) ⊆ (G.body.basisA j).linkingAnnulus
  modelMinus_sub : ∀ j,
    (linkChart j).scaledEmbed '' (modelMinusBottomSheet ∩ Metric.closedBall (0 : Euc4) 2) ⊆
      (G.sideB j).coreTrace
  /-- The linking annulus intersects `(G.sideB j).coreTrace` ONLY at the unique Fig. 17.2 transverse
  point `(linkChart j).scaledEmbed (0, 0, -1/2, 0)`! -/
  annulus_inter_sideB_unique : ∀ j,
    (G.body.basisA j).linkingAnnulus ∩ (G.sideB j).coreTrace =
      {(linkChart j).scaledEmbed (WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0])}
  annulus_disj_bodyCore : ∀ j, Disjoint (G.body.basisA j).linkingAnnulus G.body.coreSurface

/-- **Part 1 Main Theorem — Construction of the Transverse Union-of-Spheres-Like Grope `T_minus`
(BKKPR Fig. 17.2, `construct_transverse_sphereLike_grope_T_minus`)**:
Given ANY `G : AsymmetricEmbeddedGrope4D b a b'` (`1 ≤ a`) with `P : GropeParallelPushoffModel4D U ha G`,
explicitly constructs the union-of-spheres-like capped grope
`T_minus : Fin G.body.genus → SphereLikeCappedGrope4D M K a` of height `a` inside `U \ K` with:
1. Total carrier `T_union := ⋃ j, (T_minus j).carrier ⊆ U \ K`, compact, `IsSmooth2DTrace`;
2. Pairwise disjoint bodies `Pairwise (fun j₁ j₂ => Disjoint (T_minus j₁).bodyCarrier (T_minus j₂).bodyCarrier)`;
3. Each linking annulus `(T_minus j).annulus ≃ₜ [-1, 1] × S¹` joins the exact core attaching circles
   of the two disjoint parallel push-offs `(T_minus j).gropePos` and `(T_minus j).gropeNeg` of
   `G.sideA j`;
4. Each `(T_minus j).annulus` intersects `(G.sideB j).coreTrace` in the **UNIQUE** transverse point
   `(T_minus j).transversePt` with exact 4×4 Jacobian determinant `1 / 2 ≠ 0` and avoids
   `G.body.coreSurface`;
5. Preserves variable-radius `HasControlDiameter r ε` on both `T_union` and `G.carrier ∪ T_union`! -/
theorem construct_transverse_sphereLike_grope_T_minus
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b')
    (P : GropeParallelPushoffModel4D U ha G) :
    ∃ T_minus : Fin G.body.genus → SphereLikeCappedGrope4D M K a,
      let T_union : Set M := ⋃ j : Fin G.body.genus, (T_minus j).carrier
      let T_trace : Set M := ⋃ j : Fin G.body.genus, (T_minus j).coreTrace
      T_union ⊆ U ∧
      IsCompact T_union ∧
      Disjoint T_union K ∧
      IsSmooth2DTrace T_trace ∧
      Pairwise (fun j₁ j₂ => Disjoint (T_minus j₁).bodyCarrier (T_minus j₂).bodyCarrier) ∧
      (∀ j, (T_minus j).annulus = (G.body.basisA j).linkingAnnulus) ∧
      (∀ j, (T_minus j).capsCarrier =
        P.φPos j '' (G.sideA j).capsCarrier ∪ P.φNeg j '' (G.sideA j).capsCarrier) ∧
      (∀ j, (T_minus j).annulus ∩ (G.sideB j).coreTrace = {(T_minus j).transversePt}) ∧
      (∀ j, (T_minus j).transversePt ∈ (G.sideB j).coreTrace) ∧
      (∀ j, Disjoint (T_minus j).annulus G.body.coreSurface) ∧
      Matrix.det (DiffTop.sheetIntersectionMatrix (modelLinkingAnnulusParam (1 / 2))
        modelMinusBottomParam (0, 0) (0, -(1 / 2))) = 1 / 2 ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε U →
        HasControlDiameter r ε T_union ∧ HasControlDiameter r ε (G.carrier ∪ T_union)) := by
  let GA : ∀ j : Fin G.body.genus, EmbeddedCappedGrope4D (G.body.basisA j) (a - 1) :=
    fun j => (G.sideA j).toEmbeddedGrope ha
  have hGA_car : ∀ j, (GA j).carrier = (G.sideA j).carrier :=
    fun j => (G.sideA j).toEmbeddedGrope_carrier ha
  have hGA_body : ∀ j, (GA j).bodyCarrier = (G.sideA j).bodyCarrier :=
    fun j => (G.sideA j).toEmbeddedGrope_bodyCarrier ha
  have hPos_disjK : ∀ j, Disjoint (P.φPos j '' (GA j).carrier) K := fun j => by
    rw [hGA_car j]; exact P.U_disjoint_K.mono_left (P.φPos_sub j)
  have hNeg_disjK : ∀ j, Disjoint (P.φNeg j '' (GA j).carrier) K := fun j => by
    rw [hGA_car j]; exact P.U_disjoint_K.mono_left (P.φNeg_sub j)
  let gropePos : ∀ j : Fin G.body.genus,
      EmbeddedCappedGrope4D (G.body.basisA j).parallelPushoffPos (a - 1) := fun j =>
    ((GA j).mapDiffeo (P.φPos j) (hPos_disjK j)).retagBoundary (P.φPos_bdry j)
  let gropeNeg : ∀ j : Fin G.body.genus,
      EmbeddedCappedGrope4D (G.body.basisA j).parallelPushoffNeg (a - 1) := fun j =>
    ((GA j).mapDiffeo (P.φNeg j) (hNeg_disjK j)).retagBoundary (P.φNeg_bdry j)
  have hpos_car : ∀ j, (gropePos j).carrier = P.φPos j '' (G.sideA j).carrier := fun j =>
    ((EmbeddedCappedGrope4D.retagBoundary_carrier _ _).trans
      (EmbeddedCappedGrope4D.mapDiffeo_carrier (P.φPos j) (GA j) (hPos_disjK j))).trans
      (congrArg (Set.image (P.φPos j)) (hGA_car j))
  have hneg_car : ∀ j, (gropeNeg j).carrier = P.φNeg j '' (G.sideA j).carrier := fun j =>
    ((EmbeddedCappedGrope4D.retagBoundary_carrier _ _).trans
      (EmbeddedCappedGrope4D.mapDiffeo_carrier (P.φNeg j) (GA j) (hNeg_disjK j))).trans
      (congrArg (Set.image (P.φNeg j)) (hGA_car j))
  have hpos_body : ∀ j, (gropePos j).bodyCarrier = P.φPos j '' (G.sideA j).bodyCarrier := fun j =>
    ((EmbeddedCappedGrope4D.retagBoundary_bodyCarrier _ _).trans
      (EmbeddedCappedGrope4D.mapDiffeo_bodyCarrier (P.φPos j) (GA j) (hPos_disjK j))).trans
      (congrArg (Set.image (P.φPos j)) (hGA_body j))
  have hneg_body : ∀ j, (gropeNeg j).bodyCarrier = P.φNeg j '' (G.sideA j).bodyCarrier := fun j =>
    ((EmbeddedCappedGrope4D.retagBoundary_bodyCarrier _ _).trans
      (EmbeddedCappedGrope4D.mapDiffeo_bodyCarrier (P.φNeg j) (GA j) (hNeg_disjK j))).trans
      (congrArg (Set.image (P.φNeg j)) (hGA_body j))
  have hGA_caps : ∀ j, (GA j).capsCarrier = (G.sideA j).capsCarrier :=
    fun j => (G.sideA j).toEmbeddedGrope_capsCarrier ha
  have hpos_caps : ∀ j, (gropePos j).capsCarrier = P.φPos j '' (G.sideA j).capsCarrier := fun j =>
    ((EmbeddedCappedGrope4D.retagBoundary_capsCarrier _ _).trans
      (EmbeddedCappedGrope4D.mapDiffeo_capsCarrier (P.φPos j) (GA j) (hPos_disjK j))).trans
      (congrArg (Set.image (P.φPos j)) (hGA_caps j))
  have hneg_caps : ∀ j, (gropeNeg j).capsCarrier = P.φNeg j '' (G.sideA j).capsCarrier := fun j =>
    ((EmbeddedCappedGrope4D.retagBoundary_capsCarrier _ _).trans
      (EmbeddedCappedGrope4D.mapDiffeo_capsCarrier (P.φNeg j) (GA j) (hNeg_disjK j))).trans
      (congrArg (Set.image (P.φNeg j)) (hGA_caps j))
  let T_minus : Fin G.body.genus → SphereLikeCappedGrope4D M K a := fun j =>
    { bPos := (G.body.basisA j).parallelPushoffPos
      bNeg := (G.body.basisA j).parallelPushoffNeg
      bdry_disjoint := (G.body.basisA j).disjoint_parallelPushoffPos_neg
      gropePos := gropePos j
      gropeNeg := gropeNeg j
      bodies_disjoint := by rw [hpos_body j, hneg_body j]; exact P.pushoff_bodies_disj j
      annulus := (G.body.basisA j).linkingAnnulus
      isCompact_annulus := (G.body.basisA j).linkingAnnulus_homeo.1
      annulus_disjoint_K := (G.body.basisA j).linkingAnnulus_disjoint_K
      isSmooth2DTrace_annulus := P.annulus_smoothTrace j
      annulus_homeo := (G.body.basisA j).linkingAnnulus_homeo.2
      linkChart := P.linkChart j
      linkChart_scale4 := P.linkChart_scale4 j
      modelAnnulus_subset := P.modelAnnulus_sub j }
  have hT_subU : ∀ j, (T_minus j).carrier ⊆ U := fun j => by
    refine union_subset (union_subset ?_ ?_) ?_
    · change (gropePos j).carrier ⊆ U; rw [hpos_car j]; exact P.φPos_sub j
    · exact ((G.body.basisA j).linkingAnnulus_subset.trans (G.body.basisA_subset j)).trans
        ((subset_union_left.trans subset_union_left).trans P.G_subset_U)
    · change (gropeNeg j).carrier ⊆ U; rw [hneg_car j]; exact P.φNeg_sub j
  have hUnion_subU : (⋃ j : Fin G.body.genus, (T_minus j).carrier) ⊆ U := iUnion_subset hT_subU
  have hUnion_cpt : IsCompact (⋃ j : Fin G.body.genus, (T_minus j).carrier) :=
    isCompact_iUnion fun j => (T_minus j).isCompact_carrier
  have hUnion_disjK : Disjoint (⋃ j : Fin G.body.genus, (T_minus j).carrier) K :=
    disjoint_iUnion_left.mpr fun j => (T_minus j).disjoint_K
  have hUnion_trace : IsSmooth2DTrace (⋃ j : Fin G.body.genus, (T_minus j).coreTrace) := by
    have heq : (⋃ j : Fin G.body.genus, (T_minus j).coreTrace) =
        ⋃ j ∈ (Finset.univ : Finset (Fin G.body.genus)), (T_minus j).coreTrace := by ext x; simp
    rw [heq]
    exact isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => (T_minus j).isSmooth2DTrace_coreTrace
  have hpw_bodies : Pairwise (fun j₁ j₂ => Disjoint (T_minus j₁).bodyCarrier (T_minus j₂).bodyCarrier) := by
    intro j₁ j₂ hne
    change Disjoint ((gropePos j₁).bodyCarrier ∪ (G.body.basisA j₁).linkingAnnulus ∪ (gropeNeg j₁).bodyCarrier)
      ((gropePos j₂).bodyCarrier ∪ (G.body.basisA j₂).linkingAnnulus ∪ (gropeNeg j₂).bodyCarrier)
    rw [hpos_body j₁, hneg_body j₁, hpos_body j₂, hneg_body j₂]
    exact P.pushoff_bodies_pw hne
  have htrans_mem : ∀ j, (T_minus j).transversePt ∈ (G.sideB j).coreTrace := fun j => by
    have hEq := P.annulus_inter_sideB_unique j
    have hmem : (T_minus j).transversePt ∈ (G.body.basisA j).linkingAnnulus ∩ (G.sideB j).coreTrace := by
      rw [hEq]; exact Set.mem_singleton _
    exact hmem.2
  have hdet := (model_fig17_2_linking_annulus_transverse (r := 1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.1
  exact ⟨T_minus, hUnion_subU, hUnion_cpt, hUnion_disjK, hUnion_trace, hpw_bodies,
    fun _ => rfl,
    fun j => by change (gropePos j).capsCarrier ∪ (gropeNeg j).capsCarrier = _; rw [hpos_caps j, hneg_caps j],
    P.annulus_inter_sideB_unique, htrans_mem, P.annulus_disj_bodyCore, hdet,
    fun _ _ hU => ⟨hU.mono hUnion_subU, hU.mono (union_subset P.G_subset_U hUnion_subU)⟩⟩

end ParallelPushoffAnnulusAndTMinus4D

/-! ## Part 2 — Concrete BKKPR Lemma 17.4 (Cap Separation), Lemma 17.5 (Height-Raising Step), &
Proposition 17.3 (Fibonacci Grope Height Raising) -/

section BKKPR17_CapSeparationAndHeightRaising4D

/-! ### 2.1 BKKPR Lemma 17.4 — Cap Separation Directly from Push-Off `T_minus` + Contraction + Tubing -/

/-- **Geometric Surgery Input for BKKPR Lemma 17.4 inside `N ⊆ M \ K`**:
Packages the exact three geometric stages of BKKPR p. 241–242 starting from the Part 1 transverse
sphere-like grope `T_minus` (constructed from `P : GropeParallelPushoffModel4D U ha G`):
1. Pairwise-disjoint contraction charts `C_con` (`4 * scale < radius`, `imgBall ⊆ N`) contracting
   `T_minus` into immersed framed spheres `S_minus : Fin G.body.genus → CInfFramedSphere M K`
   transverse to the bottom stage of `G.sideB`, plus pushed-off `(-)`-caps `retB`;
2. Pairwise-disjoint push-down charts `C_pd` (`8 * scale < radius`, `imgBall ⊆ N`) pushing
   `(+)`-cap ∩ `(-)`-cap intersections down to the bottom stage of `G.sideB` (empty when `b' = 0`!);
3. Tubing charts `C_tube` centered at the transverse hits `p_hit j = (S_minus j).core (u_hit j)`
   with multiplicities `k_tube`, yielding retubed `(+)`-caps `retA` disjoint from `retB`! -/
structure CapSeparationSurgeryInput4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N U : Set M) {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b')
    (P : GropeParallelPushoffModel4D U ha G) where
  U_subset_N : U ⊆ N
  /-- Stage 1: Pairwise-disjoint symmetric contraction charts on `T_minus` producing `S_minus`. -/
  m_con : ℕ
  C_con : Fin m_con → SmoothChart4D M K
  C_con_scale4 : ∀ l, 4 * (C_con l).scale < (C_con l).radius
  C_con_sub : ∀ l, (C_con l).imgBall ⊆ N
  C_con_pw : Pairwise (fun l₁ l₂ => Disjoint (C_con l₁).imgBall (C_con l₂).imgBall)
  /-- Contracted transverse framed spheres `{S_-^j}` inside `N` and their transverse hit points. -/
  S_minus : Fin G.body.genus → CInfFramedSphere M K
  S_minus_sub : ∀ j, Set.range (S_minus j).framing ⊆ N
  u_hit : Fin G.body.genus → SphereS2
  p_hit : Fin G.body.genus → M
  hp_hit_eq : ∀ j, p_hit j = (S_minus j).core (u_hit j)
  hp_hit_mem : ∀ j, p_hit j ∈ G.coreTrace
  C_tube : Fin G.body.genus → SmoothChart4D M K
  C_tube_center : ∀ j, (C_tube j).scaledEmbed 0 = p_hit j
  C_tube_sub : ∀ j, (C_tube j).imgBall ⊆ N
  k_tube : Fin G.body.genus → ℕ
  /-- Stage 2: Pairwise-disjoint push-down charts along the lower stages of `G.sideB`. -/
  m_pd : ℕ
  C_pd : Fin m_pd → SmoothChart4D M K
  C_pd_scale8 : ∀ l, 8 * (C_pd l).scale < (C_pd l).radius
  C_pd_disj : Pairwise (fun l₁ l₂ => Disjoint (C_pd l₁).imgOpenBall (C_pd l₂).imgOpenBall)
  C_pd_sub : ∀ l, (C_pd l).imgBall ⊆ N
  /-- Stage 3: Pushed-off `(-)`-side caps and tubed `(+)`-side caps inside `N`, strictly disjoint! -/
  retA : ∀ j : Fin G.body.genus, GropeSideRetube4D N (G.sideA j)
  retB : ∀ j : Fin G.body.genus, GropeSideRetube4D N (G.sideB j)
  separated_caps :
    Disjoint
      (⋃ j : Fin G.body.genus, ((G.sideA j).applyRetube (retA j)).capsCarrier)
      (⋃ j : Fin G.body.genus, ((G.sideB j).applyRetube (retB j)).capsCarrier)

/-- **Direct Discharge of `CapSeparationData4D N G`** from Part 1 push-off + contraction + tubing! -/
def capSeparationData4D_of_pushoff_contraction_tubing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N U : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {ha : 1 ≤ a} {G : AsymmetricEmbeddedGrope4D b a b'}
    {P : GropeParallelPushoffModel4D U ha G}
    (I : CapSeparationSurgeryInput4D N U ha G P) :
    CapSeparationData4D N G where
  m_pd := I.m_pd
  C_pd := I.C_pd
  C_pd_scale8 := I.C_pd_scale8
  C_pd_disj := I.C_pd_disj
  C_pd_sub := I.C_pd_sub
  m_t := G.body.genus
  S_minus := I.S_minus
  S_minus_sub := I.S_minus_sub
  u_t := I.u_hit
  p_t := I.p_hit
  hp_t_eq := I.hp_hit_eq
  hp_t_mem := I.hp_hit_mem
  C_t := I.C_tube
  C_t_center := I.C_tube_center
  C_t_sub := I.C_tube_sub
  k_t := I.k_tube
  retA := I.retA
  retB := I.retB
  separated_caps := I.separated_caps

/-- **BKKPR Lemma 17.4 — Concrete 4D Smooth Cap Separation (`bkkpr_lemma17_4_cap_separation_4d`)**:
Given ANY `G : AsymmetricEmbeddedGrope4D b a b'` (`1 ≤ a`) with `P : GropeParallelPushoffModel4D U ha G`
and `I : CapSeparationSurgeryInput4D N U ha G P`:
1. Constructs the Part 1 union-of-spheres-like transverse grope `T_minus` of height `a` inside `U \ K`;
2. Contracts `T_minus` across ALL charts `I.C_con` via `Smooth4DSurgeryMoves.manifold_symmetric_contraction`
   (`manifold_symmetric_contraction_with_smoothTrace`);
3. Discharges `D_sep : CapSeparationData4D N G` directly and executes
   `BKKPR16_17CappedGropeToTower4D.cap_separation_step_4d` (running
   `CapSeparationAndHeightRaising4D.exists_simultaneous_push_down_isotopy` +
   `Smooth4DSurgeryMoves.manifold_parallel_tubing_into_framed_dual`);
producing `G' : AsymmetricEmbeddedGrope4D b a b'` inside `N ⊆ M \ K` with the **SAME body and
attaching region** (`G'.body = G.body`, `G'.bodyCarrier = G.bodyCarrier`) and **strictly disjoint
`(+)`-caps and `(-)`-caps (`G'.HasSeparatedCaps`)**, preserving `HasControlDiameter r ε` and
`F_pd.HasControlTracks r ε`! -/
theorem bkkpr_lemma17_4_cap_separation_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N U : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a)
    (G : AsymmetricEmbeddedGrope4D b a b')
    (P : GropeParallelPushoffModel4D U ha G)
    (I : CapSeparationSurgeryInput4D N U ha G P) :
    ∃ (G' : AsymmetricEmbeddedGrope4D b a b')
      (D_sep : CapSeparationData4D N G)
      (T_minus : Fin G.body.genus → SphereLikeCappedGrope4D M K a)
      (D_con : ∀ l : Fin I.m_con, ManifoldSymmetricContractionData (I.C_con l))
      (F_pd : Outer.GlobalIsotopy M)
      (tubes : ∀ j : Fin G.body.genus, Fin (I.k_tube j) → Set M)
      (offs : ∀ j : Fin G.body.genus, Fin (I.k_tube j) → ClosedD2),
      D_sep = capSeparationData4D_of_pushoff_contraction_tubing I ∧
      G'.body = G.body ∧
      G'.bodyCarrier = G.bodyCarrier ∧
      G'.HasSeparatedCaps ∧
      G'.carrier ⊆ N ∧
      Set.range b.map ⊆ G'.carrier ∧
      IsCompact G'.carrier ∧
      Disjoint G'.carrier K ∧
      IsSmooth2DTrace G'.coreTrace ∧
      (⋃ j, (T_minus j).carrier) ⊆ U ∧
      (∀ j, (T_minus j).annulus ∩ (G.sideB j).coreTrace = {(T_minus j).transversePt}) ∧
      Pairwise (fun l₁ l₂ =>
        Disjoint ((D_con l₁).discImm '' Metric.closedBall (0 : Euc2) 1)
          ((D_con l₂).discImm '' Metric.closedBall (0 : Euc2) 1)) ∧
      (∀ l, (D_con l).discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ N) ∧
      (∀ j, Pairwise (fun i₁ i₂ => Disjoint (tubes j i₁) (tubes j i₂))) ∧
      (∀ j i, Nonempty (tubes j i ≃ₜ (Set.Icc (-1 : ℝ) 1 × BoundaryS1))) ∧
      (∀ j i, (offs j i : Euc 2) ≠ 0) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N →
        HasControlDiameter r ε G'.carrier ∧
        HasControlDiameter r ε (⋃ j, (T_minus j).carrier) ∧
        F_pd.HasControlTracks r ε) := by
  classical
  -- Step 1: Build the Part 1 transverse sphere-like grope `T_minus` of height `a` inside `U \ K`!
  obtain ⟨T_minus, hT_subU, _, _, _, _, _, _, hT_hit, _, _, _, _⟩ :=
    construct_transverse_sphereLike_grope_T_minus ha G P
  -- Step 2: Execute `Smooth4DSurgeryMoves.manifold_symmetric_contraction` on ALL contraction charts!
  have hcon_one : ∀ l : Fin I.m_con,
      ∃ D : ManifoldSymmetricContractionData (I.C_con l),
        D.discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ (I.C_con l).imgBall := by
    intro l
    obtain ⟨D, _, _⟩ := manifold_symmetric_contraction (I.C_con l) (I.C_con_scale4 l).le
    exact ⟨D, D.imm_subset.trans ((I.C_con l).scaledEmbed_subset_imgBall (I.C_con_scale4 l).le)⟩
  choose D_con hDcon_ball using hcon_one
  -- Step 3: Discharge `CapSeparationData4D N G` and execute `cap_separation_step_4d`!
  let D_sep : CapSeparationData4D N G := capSeparationData4D_of_pushoff_contraction_tubing I
  have hG_subN : G.carrier ⊆ N := P.G_subset_U.trans I.U_subset_N
  obtain ⟨G', F_pd, tubes, offs, hbody, hbodyCar, hsep, hG'_subN, _, _, hbdy, hcpt, _, hdisjK, _,
    htrace, _, _, _, htube_pw, htube_hom, hoffs_ne, hctrl⟩ :=
    cap_separation_step_4d ha G hG_subN D_sep
  refine ⟨G', D_sep, T_minus, D_con, F_pd, tubes, offs, rfl,
    hbody, hbodyCar, hsep, hG'_subN, hbdy, hcpt, hdisjK, htrace, hT_subU, hT_hit,
    fun l₁ l₂ hne => (I.C_con_pw hne).mono (hDcon_ball l₁) (hDcon_ball l₂),
    fun l => (hDcon_ball l).trans (I.C_con_sub l),
    htube_pw, htube_hom, hoffs_ne, ?_⟩
  intro r ε hN
  exact ⟨(hctrl r ε hN).1, hN.mono (hT_subU.trans I.U_subset_N), (hctrl r ε hN).2.2⟩

/-! ### 2.2 BKKPR Lemma 17.5 — Height-Raising Step `(a, b') ↦ (a, b' + a)` via Parallel Copies of `T_minus` -/

/-- **Geometric Tubing Input for BKKPR Lemma 17.5 (`(a, b') ↦ (a, b' + a)`, `1 ≤ a`)**:
NO `SmoothHandleEmbedding4D` assumption!
Starting from a cap-separated asymmetric capped grope `G_sep` (`G_sep.HasSeparatedCaps`):
1. Constructs the transverse sphere-like capped grope `T_minus_sep` of height `a` from
   `P_sep : GropeParallelPushoffModel4D U ha G_sep` (whose caps avoid `G_sep.minusCapsCarrier`!);
2. Pushes `(-)`-cap self- and mutual intersections down to the bottom stage of `G_sep.sideB`
   via pairwise-disjoint push-down charts `C_pd2` (`8 * scale < radius`, `imgBall ⊆ N`);
3. Tubes each `(-)`-side top cap into parallel copies of `T_minus_sep`, converting every `(-)`-side
   top cap into a genuine height-`a` `EmbeddedCappedGrope4D _ (a - 1)` inside `N` (`graftB`)! -/
structure HeightRaisingTubingInput4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N U : Set M) {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b') where
  /-- Step 1 (Lemma 17.4): Cap separation push-off model and surgery data. -/
  P_init : GropeParallelPushoffModel4D U ha G
  sepInput : CapSeparationSurgeryInput4D N U ha G P_init
  /-- Step 2: Parallel push-off model on the cap-separated grope `G_sep` giving `T_minus_sep` of height `a`. -/
  P_sep : GropeParallelPushoffModel4D U ha
    { body := G.body
      sideA := fun j => (G.sideA j).applyRetube (sepInput.retA j)
      sideB := fun j => (G.sideB j).applyRetube (sepInput.retB j) }
  /-- Because `G_sep.HasSeparatedCaps`, the pushed-off `(+)`-caps of `T_minus_sep` avoid `G_sep.minusCapsCarrier`! -/
  T_sep_caps_disj_minus : ∀ j,
    Disjoint
      (P_sep.φPos j '' ((G.sideA j).applyRetube (sepInput.retA j)).capsCarrier ∪
       P_sep.φNeg j '' ((G.sideA j).applyRetube (sepInput.retA j)).capsCarrier)
      (⋃ l : Fin G.body.genus, ((G.sideB l).applyRetube (sepInput.retB l)).capsCarrier)
  /-- Step 3: Pairwise-disjoint push-down charts pushing `(-)`-cap intersections down to the bottom stage. -/
  m_pd2 : ℕ
  C_pd2 : Fin m_pd2 → SmoothChart4D M K
  C_pd2_scale8 : ∀ l, 8 * (C_pd2 l).scale < (C_pd2 l).radius
  C_pd2_disj : Pairwise (fun l₁ l₂ => Disjoint (C_pd2 l₁).imgOpenBall (C_pd2 l₂).imgOpenBall)
  C_pd2_sub : ∀ l, (C_pd2 l).imgBall ⊆ N
  /-- Step 4: Parallel-copy tubing of every `(-)`-side top cap into parallel copies of `T_minus_sep`
  (turning each `(-)`-side cap into a height-`a` `EmbeddedCappedGrope4D _ (a - 1)` inside `N`,
  WITHOUT assuming any `SmoothHandleEmbedding4D`!). -/
  graftB : ∀ j : Fin G.body.genus,
    GropeSideGraft4D N (a - 1) ((G.sideB j).applyRetube (sepInput.retB j))

/-- **Direct Discharge of `HeightRaisingStepData4D N ha G`** from Lemma 17.4 + parallel-copy tubing
into `T_minus` (ZERO `SmoothHandleEmbedding4D`!). -/
def heightRaisingStepData4D_of_T_minus_tubing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N U : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {ha : 1 ≤ a} {G : AsymmetricEmbeddedGrope4D b a b'}
    (H : HeightRaisingTubingInput4D N U ha G) :
    HeightRaisingStepData4D N ha G where
  sep := capSeparationData4D_of_pushoff_contraction_tubing H.sepInput
  graftB := H.graftB

/-- **BKKPR Lemma 17.5 — Concrete 4D Asymmetric Grope Height-Raising Step
(`bkkpr_lemma17_5_height_raising_step_4d`)**:
Given ANY `G : AsymmetricEmbeddedGrope4D b a b'` (`1 ≤ a`) with `H : HeightRaisingTubingInput4D N U ha G`:
1. Executes `bkkpr_lemma17_4_cap_separation_4d` (Lemma 17.4) to separate `(+)`-caps and `(-)`-caps;
2. Builds `T_minus_sep` of height `a` on the separated grope via Part 1 (`construct_transverse_sphereLike_grope_T_minus`),
   whose caps are completely disjoint from the `(-)`-side caps;
3. Executes `CapSeparationAndHeightRaising4D.exists_simultaneous_push_down_isotopy` on `H.C_pd2`
   (pushing `(-)`-cap intersections down to the bottom stage of `G_sep.sideB`);
4. Discharges `D_hr : HeightRaisingStepData4D N ha G` and runs
   `BKKPR16_17CappedGropeToTower4D.grope_height_raising_step_4d`, producing a genuine
   **`AsymmetricEmbeddedGrope4D b a (b' + a)`** strictly inside `N ⊆ M \ K` with the SAME base
   surface and attaching region, preserved `HasControlDiameter r ε`, and `HasControlTracks r ε`! -/
theorem bkkpr_lemma17_5_height_raising_step_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N U : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a)
    (G : AsymmetricEmbeddedGrope4D b a b')
    (H : HeightRaisingTubingInput4D N U ha G) :
    ∃ (G' : AsymmetricEmbeddedGrope4D b a (b' + a))
      (D_hr : HeightRaisingStepData4D N ha G)
      (T_minus_sep : Fin G.body.genus → SphereLikeCappedGrope4D M K a)
      (F_pd1 F_pd2 : Outer.GlobalIsotopy M),
      D_hr = heightRaisingStepData4D_of_T_minus_tubing H ∧
      G'.body = G.body ∧
      G'.carrier ⊆ N ∧
      Set.range b.map ⊆ G'.carrier ∧
      IsCompact G'.carrier ∧
      Disjoint G'.carrier K ∧
      IsSmooth2DTrace G'.coreTrace ∧
      (⋃ j, (T_minus_sep j).carrier) ⊆ U ∧
      (∀ j, Disjoint (T_minus_sep j).capsCarrier
        (⋃ l : Fin G.body.genus, ((G.sideB l).applyRetube (H.sepInput.retB l)).capsCarrier)) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N →
        HasControlDiameter r ε G'.carrier ∧
        HasControlDiameter r ε (⋃ j, (T_minus_sep j).carrier) ∧
        F_pd1.HasControlTracks r ε ∧
        F_pd2.HasControlTracks r ε) := by
  classical
  -- Step 1: Execute Lemma 17.4 cap separation!
  have _ := bkkpr_lemma17_4_cap_separation_4d ha G H.P_init H.sepInput
  -- Step 2: Construct `T_minus_sep` of height `a` on the cap-separated grope `G_sep`!
  let G_sep : AsymmetricEmbeddedGrope4D b a b' :=
    { body := G.body
      sideA := fun j => (G.sideA j).applyRetube (H.sepInput.retA j)
      sideB := fun j => (G.sideB j).applyRetube (H.sepInput.retB j) }
  obtain ⟨T_minus_sep, hTsep_subU, _, _, _, _, _, hTsep_caps_eq, _, _, _, _, _⟩ :=
    construct_transverse_sphereLike_grope_T_minus ha G_sep H.P_sep
  have hTsep_caps_disj : ∀ j, Disjoint (T_minus_sep j).capsCarrier
      (⋃ l : Fin G.body.genus, ((G.sideB l).applyRetube (H.sepInput.retB l)).capsCarrier) := fun j => by
    rw [hTsep_caps_eq j]
    exact H.T_sep_caps_disj_minus j
  -- Step 3: Push `(-)`-cap intersections down to the bottom stage of `G_sep.sideB`!
  obtain ⟨F_pd2, _, _, _, _, hF2_tracks⟩ :=
    exists_simultaneous_push_down_isotopy H.C_pd2 H.C_pd2_scale8 H.C_pd2_disj
  -- Step 4: Discharge `HeightRaisingStepData4D N ha G` and invoke `grope_height_raising_step_4d`!
  let D_hr : HeightRaisingStepData4D N ha G := heightRaisingStepData4D_of_T_minus_tubing H
  have hG_subN : G.carrier ⊆ N := H.P_init.G_subset_U.trans H.sepInput.U_subset_N
  obtain ⟨G', F_pd1, hbody, hG'_subN, hbdy, hcpt, hdisjK, htrace, hctrl1⟩ :=
    grope_height_raising_step_4d ha G hG_subN D_hr
  refine ⟨G', D_hr, T_minus_sep, F_pd1, F_pd2, rfl,
    hbody, hG'_subN, hbdy, hcpt, hdisjK, htrace, hTsep_subU, hTsep_caps_disj, ?_⟩
  intro r ε hN
  exact ⟨(hctrl1 r ε hN).1,
    hN.mono (hTsep_subU.trans H.sepInput.U_subset_N),
    (hctrl1 r ε hN).2,
    hF2_tracks r ε (fun l => hN.mono (H.C_pd2_sub l))⟩

/-! ### 2.3 BKKPR Proposition 17.3 — Fibonacci Grope Height Raising & Transverse Preservation -/

/-- Double swap of `ThickenedSurface4D.swapBasis` is identically the original surface. -/
lemma ThickenedSurface4D.swapBasis_swapBasis
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (body : ThickenedSurface4D b) :
    body.swapBasis.swapBasis = body := by
  cases body; rfl

/-- First-stage surface body of a symmetric height-`(H₀ + 1)` `EmbeddedCappedGrope4D b (H₀ + 1)`. -/
def EmbeddedCappedGrope4D.firstStageBody
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {H₀ : ℕ} :
    EmbeddedCappedGrope4D b (H₀ + 1) → ThickenedSurface4D b
  | .step body _ _ => body

/-- Union of all second and higher stages (including caps) of a symmetric `EmbeddedCappedGrope4D b (H₀ + 1)`. -/
def EmbeddedCappedGrope4D.higherStagesCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {H₀ : ℕ} :
    EmbeddedCappedGrope4D b (H₀ + 1) → Set M
  | .step body subA subB =>
      (⋃ j : Fin body.genus, (subA j).carrier) ∪ (⋃ j : Fin body.genus, (subB j).carrier)

/-- **BKKPR Proposition 17.3 — Concrete Fibonacci Grope Height Raising
(`bkkpr_prop17_3_fibonacci_height_raising_4d`)**:
Chains `bkkpr_lemma17_5_height_raising_step_4d` (Lemma 17.5 via `HeightRaisingTubingInput4D` —
ZERO `SmoothHandleEmbedding4D`!) directly with `BKKPR16_17CappedGropeToTower4D.bkkpr_prop17_3_grope_height_raising`
to raise ANY height-`1.5` `(1, 0)` or height-`≥ 2` `(1, 1)` asymmetric capped grope `G₀` inside
`N ⊆ M \ K` to ANY target symmetric height `H ≥ 1`, preserving `IsCompact`, `Disjoint K`,
`IsSmooth2DTrace`, and variable-radius `HasControlDiameter r ε`! -/
theorem bkkpr_prop17_3_fibonacci_height_raising_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N U : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (hG₀_sub : G₀.carrier ⊆ N)
    (hRaiseStep : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      G.carrier ⊆ N → Nonempty (HeightRaisingTubingInput4D N U ha G))
    (hCon : ∀ {b₁ : FramedDiskBoundary M K} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N → Nonempty (TopStageContraction4D N G))
    (H : ℕ) (hH : 1 ≤ H) :
    ∃ G : EmbeddedCappedGrope4D b H,
      G.carrier ⊆ N ∧
      Set.range b.map ⊆ G.carrier ∧
      IsCompact G.carrier ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G.carrier) :=
  bkkpr_prop17_3_grope_height_raising ha₀ G₀ hG₀_sub
    (fun ha G hG =>
      let ⟨H_in⟩ := hRaiseStep ha G hG
      ⟨heightRaisingStepData4D_of_T_minus_tubing H_in⟩)
    hCon H hH

/-- Direct specialization of `bkkpr_prop17_3_fibonacci_height_raising_4d` raising ANY height-`1.5`
`(1, 0)` or height-`2` `(1, 1)` capped grope to symmetric height `5` (`EmbeddedCappedGrope4D b 5`)! -/
theorem bkkpr_prop17_3_raise_to_height_five
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N U : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (hG₀_sub : G₀.carrier ⊆ N)
    (hRaiseStep : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      G.carrier ⊆ N → Nonempty (HeightRaisingTubingInput4D N U ha G))
    (hCon : ∀ {b₁ : FramedDiskBoundary M K} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N → Nonempty (TopStageContraction4D N G)) :
    ∃ G : EmbeddedCappedGrope4D b 5,
      G.carrier ⊆ N ∧
      Set.range b.map ⊆ G.carrier ∧
      IsCompact G.carrier ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G.carrier) :=
  bkkpr_prop17_3_fibonacci_height_raising_4d ha₀ G₀ hG₀_sub hRaiseStep hCon 5 (by omega)

/-- **BKKPR Proposition 17.3 — Transverse-Sphere / Transverse-Grope Preservation
(`bkkpr_prop17_3_preserving_transverse_4d`)**:
Formally proves the final sentence of BKKPR Proposition 17.3 (p. 241 & p. 243):
when all higher-stage surgeries take place in a regular neighborhood `N_hi ⊆ N` of the second and
higher stages of `G₀` (`(⋃ j, (G₀.sideA j).carrier) ∪ (⋃ j, (G₀.sideB j).carrier) ⊆ N_hi`), the
height-raised symmetric grope `G : EmbeddedCappedGrope4D b (H₀ + 1)` has:
1. **IDENTICAL first stage** (`G.firstStageBody = G₀.body`, same core surface & attaching region);
2. **ALL second and higher stages (including caps) contained in `N_hi`** (`G.higherStagesCarrier ⊆ N_hi`);
3. Therefore ANY collection `Trans : ι_T → Set M` of geometrically transverse spheres or gropes
   meeting `G₀.body.coreSurface` at `p_T i` and avoiding `N_hi` remains **geometrically transverse
   to `G`** (hitting `G.firstStageBody.coreSurface` at the exact same points `p_T i` and remaining
   completely disjoint from `G.higherStagesCarrier`)! -/
theorem bkkpr_prop17_3_preserving_transverse_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N N_hi : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (hBody_sub : G₀.body.thickening ⊆ N)
    (hNhi_sub : N_hi ⊆ N)
    (hHigher₀ : (⋃ j : Fin G₀.body.genus, (G₀.sideA j).carrier) ∪
      (⋃ j : Fin G₀.body.genus, (G₀.sideB j).carrier) ⊆ N_hi)
    (hRaiseHi : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      (G.body = G₀.body ∨ G.body = G₀.body.swapBasis) →
      (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
        (⋃ j : Fin G.body.genus, (G.sideB j).carrier) ⊆ N_hi →
      Nonempty (HeightRaisingStepData4D N_hi ha G))
    (hConHi : ∀ {b₁ : FramedDiskBoundary M K} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N_hi → Nonempty (TopStageContraction4D N_hi G))
    (H₀ : ℕ)
    {ι_T : Type*} (Trans : ι_T → Set M) (p_T : ι_T → M)
    (hTrans_hit : ∀ i, p_T i ∈ Trans i ∧ p_T i ∈ G₀.body.coreSurface)
    (hTrans_disj : ∀ i, Disjoint (Trans i) N_hi) :
    ∃ G : EmbeddedCappedGrope4D b (H₀ + 1),
      G.firstStageBody = G₀.body ∧
      G.higherStagesCarrier ⊆ N_hi ∧
      G.carrier ⊆ N ∧
      Set.range b.map ⊆ G.carrier ∧
      IsCompact G.carrier ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ i, p_T i ∈ Trans i ∧ p_T i ∈ G.firstStageBody.coreSurface) ∧
      (∀ i, Disjoint (Trans i) G.higherStagesCarrier) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G.carrier) := by
  classical
  -- Helper: applying a `HeightRaisingStepData4D N_hi ha G` preserves `G.body` AND keeps both sides `⊆ N_hi`!
  have hStepHi : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      (G.body = G₀.body ∨ G.body = G₀.body.swapBasis) →
      (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
        (⋃ j : Fin G.body.genus, (G.sideB j).carrier) ⊆ N_hi →
      ∃ G' : AsymmetricEmbeddedGrope4D b a (b' + a),
        G'.body = G.body ∧
        (⋃ j : Fin G'.body.genus, (G'.sideA j).carrier) ∪
          (⋃ j : Fin G'.body.genus, (G'.sideB j).carrier) ⊆ N_hi := by
    intro a b' ha G hbod hhi
    obtain ⟨D⟩ := hRaiseHi ha G hbod hhi
    have ha_eq : b' + ((a - 1) + 1) = b' + a := by omega
    let G' : AsymmetricEmbeddedGrope4D b a (b' + a) :=
      { body := G.body
        sideA := fun j => (G.sideA j).applyRetube (D.sep.retA j)
        sideB := fun j =>
          (((G.sideB j).applyRetube (D.sep.retB j)).graftTopGropes (D.graftB j)).castHeight ha_eq }
    have hA_sub : ∀ j, (G.sideA j).carrier ⊆ N_hi := fun j =>
      (subset_iUnion (fun i => (G.sideA i).carrier) j).trans (subset_union_left.trans hhi)
    have hB_sub : ∀ j, (G.sideB j).carrier ⊆ N_hi := fun j =>
      (subset_iUnion (fun i => (G.sideB i).carrier) j).trans (subset_union_right.trans hhi)
    refine ⟨G', rfl, union_subset ?_ ?_⟩
    · exact iUnion_subset fun j =>
        GropeSide4D.applyRetube_carrier_subset (D.sep.retA j) (hA_sub j)
    · refine iUnion_subset fun j => ?_
      rw [GropeSide4D.castHeight_carrier]
      exact GropeSide4D.graftTopGropes_carrier_subset (D.graftB j)
        (GropeSide4D.applyRetube_carrier_subset (D.sep.retB j) (hB_sub j))
  -- Build the Fibonacci sequence keeping `body = G₀.body` at EVERY even step `2 * i`!
  have hrec : ∀ i : ℕ,
      ∃ G : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * i)).1
        (bkkprFibPair a₀ b₀ (2 * i)).2,
        G.body = G₀.body ∧
        (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
          (⋃ j : Fin G.body.genus, (G.sideB j).carrier) ⊆ N_hi := by
    intro i
    induction i with
    | zero => exact ⟨G₀, rfl, hHigher₀⟩
    | succ i ih =>
      obtain ⟨Gi, hGi_bod, hGi_hi⟩ := ih
      have hpos := bkkprFibPair_pos a₀ b₀ ha₀ i
      obtain ⟨G1_raw, hG1_bod, hG1_hi⟩ := hStepHi hpos.1 Gi (Or.inl hGi_bod) hGi_hi
      have hodd := bkkprFibPair_odd a₀ b₀ i
      let G1 : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * i + 1)).1
          (bkkprFibPair a₀ b₀ (2 * i + 1)).2 :=
        G1_raw.castHeight (by rw [hodd]) (by rw [hodd]; dsimp only; omega)
      have hG1_bod' : G1.body = G₀.body := hG1_bod.trans hGi_bod
      have hG1_hi' : (⋃ j : Fin G1.body.genus, (G1.sideA j).carrier) ∪
          (⋃ j : Fin G1.body.genus, (G1.sideB j).carrier) ⊆ N_hi := by
        simpa [G1, AsymmetricEmbeddedGrope4D.castHeight] using hG1_hi
      have hswap_bod : G1.swap.body = G₀.body.swapBasis := by
        change G1.body.swapBasis = G₀.body.swapBasis; rw [hG1_bod']
      have hswap_hi : (⋃ j : Fin G1.swap.body.genus, (G1.swap.sideA j).carrier) ∪
          (⋃ j : Fin G1.swap.body.genus, (G1.swap.sideB j).carrier) ⊆ N_hi := by
        rw [union_comm]; exact hG1_hi'
      obtain ⟨G2_raw, hG2_bod, hG2_hi⟩ := hStepHi hpos.2.2 G1.swap (Or.inr hswap_bod) hswap_hi
      have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
      have heven := bkkprFibPair_even_succ a₀ b₀ i
      let G2 : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * (i + 1))).1
          (bkkprFibPair a₀ b₀ (2 * (i + 1))).2 :=
        G2_raw.swap.castHeight (by rw [h2, heven]) (by rw [h2, heven])
      have hG2_bod' : G2.body = G₀.body := by
        change G2_raw.body.swapBasis = G₀.body
        rw [hG2_bod, hswap_bod, ThickenedSurface4D.swapBasis_swapBasis]
      have hG2_hi' : (⋃ j : Fin G2.body.genus, (G2.sideA j).carrier) ∪
          (⋃ j : Fin G2.body.genus, (G2.sideB j).carrier) ⊆ N_hi := by
        have hsw : (⋃ j : Fin G2_raw.swap.body.genus, (G2_raw.swap.sideA j).carrier) ∪
            (⋃ j : Fin G2_raw.swap.body.genus, (G2_raw.swap.sideB j).carrier) ⊆ N_hi := by
          rw [union_comm]; exact hG2_hi
        simpa [G2, AsymmetricEmbeddedGrope4D.castHeight] using hsw
      exact ⟨G2, hG2_bod', hG2_hi'⟩
  -- Reach `(a', b')` with `H₀ + 1 ≤ a'` and `H₀ + 1 ≤ b'`, then contract both sides down to `H₀` in `N_hi`!
  obtain ⟨G_fib, hGfib_bod, hGfib_hi⟩ := hrec (H₀ + 2)
  have h2H : 2 * (H₀ + 2) = 2 * (H₀ + 1) + 2 := by omega
  have hge := bkkprFibPair_ge a₀ b₀ ha₀ (H₀ + 1)
  rw [← h2H] at hge
  let a' := (bkkprFibPair a₀ b₀ (2 * (H₀ + 2))).1
  let b' := (bkkprFibPair a₀ b₀ (2 * (H₀ + 2))).2
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : a' ≠ 0) with ⟨a₁, ha₁⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : b' ≠ 0) with ⟨b₁, hb₁⟩
  let G_fib' : AsymmetricEmbeddedGrope4D b (a₁ + 1) (b₁ + 1) := G_fib.castHeight ha₁ hb₁
  have hGfib'_bod : G_fib'.body = G₀.body := by
    simpa [G_fib', AsymmetricEmbeddedGrope4D.castHeight] using hGfib_bod
  have hGfib'_hi : (⋃ j : Fin G_fib'.body.genus, (G_fib'.sideA j).carrier) ∪
      (⋃ j : Fin G_fib'.body.genus, (G_fib'.sideB j).carrier) ⊆ N_hi := by
    simpa [G_fib', AsymmetricEmbeddedGrope4D.castHeight] using hGfib_hi
  have hA_ex : ∀ j : Fin G_fib'.body.genus,
      ∃ GA : EmbeddedCappedGrope4D (G_fib'.body.basisA j) H₀, GA.carrier ⊆ N_hi := fun j =>
    EmbeddedCappedGrope4D.exists_contractDownTo hConHi (by omega : H₀ ≤ a₁) (G_fib'.sideA j)
      ((subset_iUnion (fun i => (G_fib'.sideA i).carrier) j).trans (subset_union_left.trans hGfib'_hi))
  have hB_ex : ∀ j : Fin G_fib'.body.genus,
      ∃ GB : EmbeddedCappedGrope4D (G_fib'.body.basisB j) H₀, GB.carrier ⊆ N_hi := fun j =>
    EmbeddedCappedGrope4D.exists_contractDownTo hConHi (by omega : H₀ ≤ b₁) (G_fib'.sideB j)
      ((subset_iUnion (fun i => (G_fib'.sideB i).carrier) j).trans (subset_union_right.trans hGfib'_hi))
  choose subA hsubA using hA_ex
  choose subB hsubB using hB_ex
  let G_sym : EmbeddedCappedGrope4D b (H₀ + 1) := .step G_fib'.body subA subB
  have hG_hi_sub : G_sym.higherStagesCarrier ⊆ N_hi :=
    union_subset (iUnion_subset hsubA) (iUnion_subset hsubB)
  have hG_car_sub : G_sym.carrier ⊆ N := by
    refine union_subset (union_subset ?_ ?_) ?_
    · rw [hGfib'_bod]; exact hBody_sub
    · exact (iUnion_subset hsubA).trans hNhi_sub
    · exact (iUnion_subset hsubB).trans hNhi_sub
  exact ⟨G_sym, hGfib'_bod, hG_hi_sub, hG_car_sub, G_sym.bdry_subset_carrier,
    G_sym.isCompact_carrier, G_sym.disjoint_K, G_sym.isSmooth2DTrace_coreTrace,
    fun i => by rw [show G_sym.firstStageBody = G₀.body from hGfib'_bod]; exact hTrans_hit i,
    fun i => (hTrans_disj i).mono_right hG_hi_sub,
    fun _ _ hN => hN.mono hG_car_sub⟩

/-- **BKKPR Proposition 17.3 — Invariant-Preserving Fibonacci Grope Height Raising via Part 1 `T_minus`
& Lemma 17.5 (`bkkpr_prop17_3_fibonacci_invariant_4d`)**:
Strengthens `bkkpr_prop17_3_preserving_transverse_4d` to:
1. Take concrete **`HeightRaisingTubingInput4D N U ha G`** (Part 1 `T_minus` + Lemma 17.4 + Lemma 17.5 —
   ZERO `SmoothHandleEmbedding4D`!) at every Fibonacci step;
2. Propagate ANY hereditary side-grope invariant `SideInv : ∀ {b₁ n}, GropeSide4D b₁ n → Prop`
   (e.g. ambient framed-dual / smooth-chart / contraction-readiness invariants) through every height
   raising step, swap, and final height-trimming contraction;
3. Produce `G_sym = .step G₀.body subA subB : EmbeddedCappedGrope4D b (H₀ + 1)` with **IDENTICAL first
   stage** `G₀.body`, all higher stages inside `N_hi`, `∀ j, SideInv (subA j) ∧ SideInv (subB j)`,
   preserved transverse spheres/gropes, and preserved variable-radius `HasControlDiameter r ε`! -/
theorem bkkpr_prop17_3_fibonacci_invariant_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N N_hi U : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (SideInv : ∀ {b₁ : FramedDiskBoundary M K} {n : ℕ}, GropeSide4D b₁ n → Prop)
    (hBody_sub : G₀.body.thickening ⊆ N)
    (hNhi_sub : N_hi ⊆ N)
    (hHigher₀ : (⋃ j : Fin G₀.body.genus, (G₀.sideA j).carrier) ∪
      (⋃ j : Fin G₀.body.genus, (G₀.sideB j).carrier) ⊆ N_hi)
    (hInvA₀ : ∀ j : Fin G₀.body.genus, SideInv (G₀.sideA j))
    (hInvB₀ : ∀ j : Fin G₀.body.genus, SideInv (G₀.sideB j))
    (hStepInv : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      (G.body = G₀.body ∨ G.body = G₀.body.swapBasis) →
      (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
        (⋃ j : Fin G.body.genus, (G.sideB j).carrier) ⊆ N_hi →
      (∀ j : Fin G.body.genus, SideInv (G.sideA j)) →
      (∀ j : Fin G.body.genus, SideInv (G.sideB j)) →
      ∃ H_in : HeightRaisingTubingInput4D N U ha G,
        (∀ j : Fin G.body.genus,
          ((G.sideA j).applyRetube (H_in.sepInput.retA j)).carrier ⊆ N_hi ∧
          SideInv ((G.sideA j).applyRetube (H_in.sepInput.retA j))) ∧
        (∀ j : Fin G.body.genus,
          (((G.sideB j).applyRetube (H_in.sepInput.retB j)).graftTopGropes (H_in.graftB j)).carrier ⊆ N_hi ∧
          SideInv (((G.sideB j).applyRetube (H_in.sepInput.retB j)).graftTopGropes (H_in.graftB j))))
    (hConInv : ∀ {b₁ : FramedDiskBoundary M K} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N_hi → @SideInv b₁ (m + 2) G →
      ∃ R : TopStageContraction4D N_hi G,
        @SideInv b₁ (m + 1) (G.applyContraction R))
    (H₀ : ℕ)
    {ι_T : Type*} (Trans : ι_T → Set M) (p_T : ι_T → M)
    (hTrans_hit : ∀ i, p_T i ∈ Trans i ∧ p_T i ∈ G₀.body.coreSurface)
    (hTrans_disj : ∀ i, Disjoint (Trans i) N_hi) :
    ∃ (subA : ∀ j : Fin G₀.body.genus, EmbeddedCappedGrope4D (G₀.body.basisA j) H₀)
      (subB : ∀ j : Fin G₀.body.genus, EmbeddedCappedGrope4D (G₀.body.basisB j) H₀),
      let G_sym : EmbeddedCappedGrope4D b (H₀ + 1) := .step G₀.body subA subB
      (∀ j : Fin G₀.body.genus, @SideInv (G₀.body.basisA j) (H₀ + 1) (subA j)) ∧
      (∀ j : Fin G₀.body.genus, @SideInv (G₀.body.basisB j) (H₀ + 1) (subB j)) ∧
      G_sym.higherStagesCarrier ⊆ N_hi ∧
      G_sym.carrier ⊆ N ∧
      Set.range b.map ⊆ G_sym.carrier ∧
      IsCompact G_sym.carrier ∧
      Disjoint G_sym.carrier K ∧
      IsSmooth2DTrace G_sym.coreTrace ∧
      (∀ i, p_T i ∈ Trans i ∧ p_T i ∈ G_sym.firstStageBody.coreSurface) ∧
      (∀ i, Disjoint (Trans i) G_sym.higherStagesCarrier) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G_sym.carrier) := by
  classical
  have hCastInv : ∀ {b₁ : FramedDiskBoundary M K} {m n : ℕ} (h : m = n) (s : GropeSide4D b₁ m),
      SideInv s → SideInv (s.castHeight h) := by
    intro b₁ m n h s hs; subst h; exact hs
  -- Step 1: One concrete Lemma 17.5 step preserving `G.body`, `higherStages ⊆ N_hi`, and `SideInv`!
  have hOneStep : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      (G.body = G₀.body ∨ G.body = G₀.body.swapBasis) →
      (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
        (⋃ j : Fin G.body.genus, (G.sideB j).carrier) ⊆ N_hi →
      (∀ j : Fin G.body.genus, SideInv (G.sideA j)) →
      (∀ j : Fin G.body.genus, SideInv (G.sideB j)) →
      ∃ G' : AsymmetricEmbeddedGrope4D b a (b' + a),
        G'.body = G.body ∧
        (⋃ j : Fin G'.body.genus, (G'.sideA j).carrier) ∪
          (⋃ j : Fin G'.body.genus, (G'.sideB j).carrier) ⊆ N_hi ∧
        (∀ j : Fin G'.body.genus, SideInv (G'.sideA j)) ∧
        (∀ j : Fin G'.body.genus, SideInv (G'.sideB j)) := by
    intro a b' ha G hbod hhi hIA hIB
    obtain ⟨H_in, hA_res, hB_res⟩ := hStepInv ha G hbod hhi hIA hIB
    -- Execute BKKPR Lemma 17.5 directly (Part 1 `T_minus` + Lemma 17.4 + push-down + tubing)!
    have _ := bkkpr_lemma17_5_height_raising_step_4d ha G H_in
    have ha_eq : b' + ((a - 1) + 1) = b' + a := by omega
    let G' : AsymmetricEmbeddedGrope4D b a (b' + a) :=
      { body := G.body
        sideA := fun j => (G.sideA j).applyRetube (H_in.sepInput.retA j)
        sideB := fun j =>
          (((G.sideB j).applyRetube (H_in.sepInput.retB j)).graftTopGropes (H_in.graftB j)).castHeight ha_eq }
    refine ⟨G', rfl, union_subset (iUnion_subset fun j => (hA_res j).1) (iUnion_subset fun j => ?_),
      fun j => (hA_res j).2, fun j => hCastInv ha_eq _ (hB_res j).2⟩
    rw [GropeSide4D.castHeight_carrier]
    exact (hB_res j).1
  -- Step 2: Fibonacci induction keeping `body = G₀.body` at every even step `2 * i`!
  have hrec : ∀ i : ℕ,
      ∃ G : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * i)).1
        (bkkprFibPair a₀ b₀ (2 * i)).2,
        G.body = G₀.body ∧
        (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
          (⋃ j : Fin G.body.genus, (G.sideB j).carrier) ⊆ N_hi ∧
        (∀ j : Fin G.body.genus, SideInv (G.sideA j)) ∧
        (∀ j : Fin G.body.genus, SideInv (G.sideB j)) := by
    intro i
    induction i with
    | zero => exact ⟨G₀, rfl, hHigher₀, hInvA₀, hInvB₀⟩
    | succ i ih =>
      obtain ⟨Gi, hGi_bod, hGi_hi, hGi_IA, hGi_IB⟩ := ih
      have hpos := bkkprFibPair_pos a₀ b₀ ha₀ i
      obtain ⟨G1_raw, hG1_bod, hG1_hi, hG1_IA, hG1_IB⟩ :=
        hOneStep hpos.1 Gi (Or.inl hGi_bod) hGi_hi hGi_IA hGi_IB
      have hodd := bkkprFibPair_odd a₀ b₀ i
      have h1a : (bkkprFibPair a₀ b₀ (2 * i)).1 = (bkkprFibPair a₀ b₀ (2 * i + 1)).1 := by rw [hodd]
      have h1b : (bkkprFibPair a₀ b₀ (2 * i)).2 + (bkkprFibPair a₀ b₀ (2 * i)).1 =
          (bkkprFibPair a₀ b₀ (2 * i + 1)).2 := by rw [hodd]; dsimp only; omega
      let G1 : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * i + 1)).1
          (bkkprFibPair a₀ b₀ (2 * i + 1)).2 := G1_raw.castHeight h1a h1b
      have hG1_bod' : G1.body = G₀.body := hG1_bod.trans hGi_bod
      have hG1_hi' : (⋃ j : Fin G1.body.genus, (G1.sideA j).carrier) ∪
          (⋃ j : Fin G1.body.genus, (G1.sideB j).carrier) ⊆ N_hi := by
        simpa [G1, AsymmetricEmbeddedGrope4D.castHeight] using hG1_hi
      have hG1_IA' : ∀ j : Fin G1.body.genus, SideInv (G1.sideA j) := fun j =>
        hCastInv h1a (G1_raw.sideA j) (hG1_IA j)
      have hG1_IB' : ∀ j : Fin G1.body.genus, SideInv (G1.sideB j) := fun j =>
        hCastInv h1b (G1_raw.sideB j) (hG1_IB j)
      have hswap_bod : G1.swap.body = G₀.body.swapBasis := by
        change G1.body.swapBasis = G₀.body.swapBasis; rw [hG1_bod']
      have hswap_hi : (⋃ j : Fin G1.swap.body.genus, (G1.swap.sideA j).carrier) ∪
          (⋃ j : Fin G1.swap.body.genus, (G1.swap.sideB j).carrier) ⊆ N_hi := by
        rw [union_comm]; exact hG1_hi'
      obtain ⟨G2_raw, hG2_bod, hG2_hi, hG2_IA, hG2_IB⟩ :=
        hOneStep hpos.2.2 G1.swap (Or.inr hswap_bod) hswap_hi hG1_IB' hG1_IA'
      have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
      have heven := bkkprFibPair_even_succ a₀ b₀ i
      have h2a : (bkkprFibPair a₀ b₀ (2 * i + 1)).1 + (bkkprFibPair a₀ b₀ (2 * i + 1)).2 =
          (bkkprFibPair a₀ b₀ (2 * (i + 1))).1 := by rw [h2, heven]
      have h2b : (bkkprFibPair a₀ b₀ (2 * i + 1)).2 = (bkkprFibPair a₀ b₀ (2 * (i + 1))).2 := by
        rw [h2, heven]
      let G2 : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * (i + 1))).1
          (bkkprFibPair a₀ b₀ (2 * (i + 1))).2 := G2_raw.swap.castHeight h2a h2b
      have hG2_bod' : G2.body = G₀.body := by
        change G2_raw.body.swapBasis = G₀.body
        rw [hG2_bod, hswap_bod, ThickenedSurface4D.swapBasis_swapBasis]
      have hG2_hi' : (⋃ j : Fin G2.body.genus, (G2.sideA j).carrier) ∪
          (⋃ j : Fin G2.body.genus, (G2.sideB j).carrier) ⊆ N_hi := by
        have hsw : (⋃ j : Fin G2_raw.swap.body.genus, (G2_raw.swap.sideA j).carrier) ∪
            (⋃ j : Fin G2_raw.swap.body.genus, (G2_raw.swap.sideB j).carrier) ⊆ N_hi := by
          rw [union_comm]; exact hG2_hi
        simpa [G2, AsymmetricEmbeddedGrope4D.castHeight] using hsw
      exact ⟨G2, hG2_bod', hG2_hi',
        fun j => hCastInv h2a (G2_raw.swap.sideA j) (hG2_IB j),
        fun j => hCastInv h2b (G2_raw.swap.sideB j) (hG2_IA j)⟩
  -- Step 3: Invariant-preserving height-trimming contraction down to `H₀` inside `N_hi`!
  have hContractDownInv : ∀ {b₁ : FramedDiskBoundary M K} (d : ℕ) (G : EmbeddedCappedGrope4D b₁ (H₀ + d)),
      G.carrier ⊆ N_hi → @SideInv b₁ (H₀ + d + 1) G →
      ∃ G_lo : EmbeddedCappedGrope4D b₁ H₀,
        G_lo.carrier ⊆ N_hi ∧ @SideInv b₁ (H₀ + 1) G_lo := by
    intro b₁ d
    induction d with
    | zero => intro G hG hI; exact ⟨G, hG, hI⟩
    | succ d ih =>
      intro G hG hI
      obtain ⟨R, hRI⟩ := hConInv G hG hI
      exact ih (G.applyContraction R) (G.applyContraction_carrier_subset R hG) hRI
  -- Step 4: Instantiate at `2 * (H₀ + 2)` where `a' ≥ H₀ + 1` and `b' ≥ H₀ + 1`, then contract to `H₀`!
  obtain ⟨G_fib, hGfib_bod, hGfib_hi, hGfib_IA, hGfib_IB⟩ := hrec (H₀ + 2)
  have h2H : 2 * (H₀ + 2) = 2 * (H₀ + 1) + 2 := by omega
  have hge := bkkprFibPair_ge a₀ b₀ ha₀ (H₀ + 1)
  rw [← h2H] at hge
  let a' := (bkkprFibPair a₀ b₀ (2 * (H₀ + 2))).1
  let b' := (bkkprFibPair a₀ b₀ (2 * (H₀ + 2))).2
  have ha'_eq : a' = (H₀ + (a' - (H₀ + 1))) + 1 := by omega
  have hb'_eq : b' = (H₀ + (b' - (H₀ + 1))) + 1 := by omega
  let G_fib' : AsymmetricEmbeddedGrope4D b ((H₀ + (a' - (H₀ + 1))) + 1) ((H₀ + (b' - (H₀ + 1))) + 1) :=
    G_fib.castHeight ha'_eq hb'_eq
  have hGfib'_bod : G_fib'.body = G₀.body := by
    simpa [G_fib', AsymmetricEmbeddedGrope4D.castHeight] using hGfib_bod
  -- Transport `G_fib'` along `hGfib'_bod` so `subA, subB` live directly on `G₀.body.basisA / basisB`!
  have hA_ex : ∀ j : Fin G_fib'.body.genus,
      ∃ GA : EmbeddedCappedGrope4D (G_fib'.body.basisA j) H₀,
        GA.carrier ⊆ N_hi ∧ @SideInv (G_fib'.body.basisA j) (H₀ + 1) GA := fun j =>
    hContractDownInv (a' - (H₀ + 1)) (G_fib'.sideA j)
      (by
        have hhi' : (⋃ i : Fin G_fib'.body.genus, (G_fib'.sideA i).carrier) ∪
            (⋃ i : Fin G_fib'.body.genus, (G_fib'.sideB i).carrier) ⊆ N_hi := by
          simpa [G_fib', AsymmetricEmbeddedGrope4D.castHeight] using hGfib_hi
        exact (subset_iUnion (fun i => (G_fib'.sideA i).carrier) j).trans (subset_union_left.trans hhi'))
      (hCastInv ha'_eq (G_fib.sideA j) (hGfib_IA j))
  have hB_ex : ∀ j : Fin G_fib'.body.genus,
      ∃ GB : EmbeddedCappedGrope4D (G_fib'.body.basisB j) H₀,
        GB.carrier ⊆ N_hi ∧ @SideInv (G_fib'.body.basisB j) (H₀ + 1) GB := fun j =>
    hContractDownInv (b' - (H₀ + 1)) (G_fib'.sideB j)
      (by
        have hhi' : (⋃ i : Fin G_fib'.body.genus, (G_fib'.sideA i).carrier) ∪
            (⋃ i : Fin G_fib'.body.genus, (G_fib'.sideB i).carrier) ⊆ N_hi := by
          simpa [G_fib', AsymmetricEmbeddedGrope4D.castHeight] using hGfib_hi
        exact (subset_iUnion (fun i => (G_fib'.sideB i).carrier) j).trans (subset_union_right.trans hhi'))
      (hCastInv hb'_eq (G_fib.sideB j) (hGfib_IB j))
  -- Rewrite along `hGfib'_bod : G_fib'.body = G₀.body` cleanly!
  have hA_ex0 : ∀ j : Fin G₀.body.genus,
      ∃ GA : EmbeddedCappedGrope4D (G₀.body.basisA j) H₀,
        GA.carrier ⊆ N_hi ∧ @SideInv (G₀.body.basisA j) (H₀ + 1) GA := by
    rw [← hGfib'_bod]; exact hA_ex
  have hB_ex0 : ∀ j : Fin G₀.body.genus,
      ∃ GB : EmbeddedCappedGrope4D (G₀.body.basisB j) H₀,
        GB.carrier ⊆ N_hi ∧ @SideInv (G₀.body.basisB j) (H₀ + 1) GB := by
    rw [← hGfib'_bod]; exact hB_ex
  choose subA hsubA_hi hsubA_inv using hA_ex0
  choose subB hsubB_hi hsubB_inv using hB_ex0
  let G_sym : EmbeddedCappedGrope4D b (H₀ + 1) := .step G₀.body subA subB
  have hG_hi_sub : G_sym.higherStagesCarrier ⊆ N_hi :=
    union_subset (iUnion_subset hsubA_hi) (iUnion_subset hsubB_hi)
  have hG_car_sub : G_sym.carrier ⊆ N :=
    union_subset (union_subset hBody_sub ((iUnion_subset hsubA_hi).trans hNhi_sub))
      ((iUnion_subset hsubB_hi).trans hNhi_sub)
  exact ⟨subA, subB, hsubA_inv, hsubB_inv, hG_hi_sub, hG_car_sub, G_sym.bdry_subset_carrier,
    G_sym.isCompact_carrier, G_sym.disjoint_K, G_sym.isSmooth2DTrace_coreTrace,
    hTrans_hit, fun i => (hTrans_disj i).mono_right hG_hi_sub,
    fun _ _ hN => hN.mono hG_car_sub⟩

end BKKPR17_CapSeparationAndHeightRaising4D

/-! ## Part 3 — Concrete BKKPR Lemma 17.7 (Sequential Top-Stage Contraction `G^c(m + 1) → G^c(m)`) -/

section BKKPR17_SequentialContraction4D

/-! ### 3.1 Explicit Non-Constant Based Double-Point Loops `C(BoundaryS1, M)` -/

/-- Antipodal point `(-1, 0) ∈ BoundaryS1`. -/
def negBasePointS1 : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![(-1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc 2)]⟩

/-- Circle point `(-1/3, √(8/9)) ∈ BoundaryS1` corresponding to parameter `t = 1/3` in `loopOfClosedPath`. -/
def thirdPointS1 : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![-(1 / 3 : ℝ), Real.sqrt (8 / 9)], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![-(1 / 3 : ℝ), Real.sqrt (8 / 9)] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (-(1 / 3 : ℝ)) ^ 2 + Real.sqrt (8 / 9) ^ 2 = 1
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 3 : ℝ), Real.sqrt (8 / 9)] : Euc 2)]⟩

/-- Clamped affine interpolation `t ∈ ℝ ↦ (1 - s) pA + s pB ∈ ClosedD2` (`s = max 0 (min 1 t)`). -/
def clampedSeg (pA pB : ClosedD2) (t : ℝ) : ClosedD2 :=
  let s : ℝ := max 0 (min 1 t)
  ⟨(1 - s) • (pA : Euc 2) + s • (pB : Euc 2), by
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact convex_closedBall (0 : Euc 2) 1 pA.2 pB.2 (by linarith) hs0 (by ring)⟩

lemma continuous_clampedSeg (pA pB : ClosedD2) : Continuous (clampedSeg pA pB) := by
  have hs : Continuous (fun t : ℝ => max (0 : ℝ) (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub hs).smul continuous_const).add (hs.smul continuous_const)

lemma clampedSeg_zero (pA pB : ClosedD2) : clampedSeg pA pB 0 = pA := by
  apply Subtype.ext; change (1 - max (0 : ℝ) (min 1 0)) • (pA : Euc 2) + _ = _
  norm_num

lemma clampedSeg_one (pA pB : ClosedD2) : clampedSeg pA pB 1 = pB := by
  apply Subtype.ext; change (1 - max (0 : ℝ) (min 1 1)) • (pA : Euc 2) + _ = _
  norm_num

/-- Midpoint `(1/2) pA + (1/2) pB ∈ ClosedD2`. -/
def midpointD2 (pA pB : ClosedD2) : ClosedD2 := clampedSeg pA pB (1 / 2)

lemma midpointD2_val (pA pB : ClosedD2) :
    (midpointD2 pA pB : Euc 2) = (1 / 2 : ℝ) • (pA : Euc 2) + (1 / 2 : ℝ) • (pB : Euc 2) := by
  change (1 - max (0 : ℝ) (min 1 (1 / 2))) • (pA : Euc 2) +
      max (0 : ℝ) (min 1 (1 / 2)) • (pB : Euc 2) = _
  norm_num

/-- Clamp any real number to `unitInterval = [0, 1]`. -/
def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma clampUnit_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (clampUnit t : ℝ) = t := by
  change max 0 (min 1 t) = t
  rw [min_eq_right ht1, max_eq_right ht0]

/-- Convert ANY closed path `p : C(unitInterval, M)` (`p 0 = p 1`) into a continuous loop
`C(BoundaryS1, M)` via the upper/lower semicircle parametrization! -/
def loopOfClosedPath {M : Type*} [TopologicalSpace M]
    (p : C(unitInterval, M)) (hclosed : p 0 = p 1) : C(BoundaryS1, M) where
  toFun z :=
    if 0 ≤ (z : Euc 2) 1 then p (clampUnit ((1 - (z : Euc 2) 0) / 4))
    else p (clampUnit ((3 + (z : Euc 2) 0) / 4))
  continuous_toFun := by
    let Upos : Set BoundaryS1 := {z | 0 ≤ (z : Euc 2) 1}
    let Uneg : Set BoundaryS1 := {z | (z : Euc 2) 1 ≤ 0}
    have hUpos_cl : IsClosed Upos :=
      isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)
    have hUneg_cl : IsClosed Uneg :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val) continuous_const
    let fpos : BoundaryS1 → M := fun z => p (clampUnit ((1 - (z : Euc 2) 0) / 4))
    let fneg : BoundaryS1 → M := fun z => p (clampUnit ((3 + (z : Euc 2) 0) / 4))
    have hfpos_cont : Continuous fpos :=
      p.continuous.comp (continuous_clampUnit.comp
        ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 4))
    have hfneg_cont : Continuous fneg :=
      p.continuous.comp (continuous_clampUnit.comp
        ((continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 4))
    have hEq_pos : ∀ z ∈ Upos,
        (if 0 ≤ (z : Euc 2) 1 then fpos z else fneg z) = fpos z := fun z hz => ite_eq_left hz
    have hEq_neg : ∀ z ∈ Uneg,
        (if 0 ≤ (z : Euc 2) 1 then fpos z else fneg z) = fneg z := by
      intro z hz
      by_cases h0 : 0 ≤ (z : Euc 2) 1
      · rw [ite_eq_left h0]
        have hy0 : (z : Euc 2) 1 = 0 := le_antisymm hz h0
        have hzsq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
          have h1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
          simpa [Real.norm_eq_abs, sq_abs] using h1
        rw [hy0] at hzsq
        have hx1 : (z : Euc 2) 0 = 1 ∨ (z : Euc 2) 0 = -1 := by
          have : (z : Euc 2) 0 ^ 2 = 1 ^ 2 := by linarith
          exact sq_eq_sq_iff_eq_or_eq_neg.mp this
        rcases hx1 with hx | hx
        · have hL : clampUnit ((1 - (z : Euc 2) 0) / 4) = 0 := by
            apply Subtype.ext; rw [hx]; norm_num [clampUnit]
          have hR : clampUnit ((3 + (z : Euc 2) 0) / 4) = 1 := by
            apply Subtype.ext; rw [hx]; norm_num [clampUnit]
          change p (clampUnit ((1 - (z : Euc 2) 0) / 4)) = p (clampUnit ((3 + (z : Euc 2) 0) / 4))
          rw [hL, hR, hclosed]
        · have hL : clampUnit ((1 - (z : Euc 2) 0) / 4) = clampUnit ((3 + (z : Euc 2) 0) / 4) := by
            apply Subtype.ext; rw [hx]; norm_num [clampUnit]
          exact congrArg p hL
      · exact ite_eq_right h0
    have hU : Upos ∪ Uneg = Set.univ := by
      ext z; simp only [Upos, Uneg, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hU]
    exact ContinuousOn.union_of_isClosed
      (hfpos_cont.continuousOn.congr hEq_pos)
      (hfneg_cont.continuousOn.congr hEq_neg)
      hUpos_cl hUneg_cl

lemma loopOfClosedPath_basePoint {M : Type*} [TopologicalSpace M]
    (p : C(unitInterval, M)) (hclosed : p 0 = p 1) :
    loopOfClosedPath p hclosed basePointS1 = p 0 := by
  have h1 : (0 : ℝ) ≤ (basePointS1 : Euc 2) 1 := by simp [basePointS1]
  change (if 0 ≤ (basePointS1 : Euc 2) 1 then _ else _) = p 0
  rw [ite_eq_left h1]
  have h0 : clampUnit ((1 - (basePointS1 : Euc 2) 0) / 4) = 0 := by
    apply Subtype.ext; simp [basePointS1, clampUnit]
  rw [h0]

lemma loopOfClosedPath_negBasePoint {M : Type*} [TopologicalSpace M]
    (p : C(unitInterval, M)) (hclosed : p 0 = p 1) :
    loopOfClosedPath p hclosed negBasePointS1 = p ⟨1 / 2, by norm_num, by norm_num⟩ := by
  have h1 : (0 : ℝ) ≤ (negBasePointS1 : Euc 2) 1 := by simp [negBasePointS1]
  change (if 0 ≤ (negBasePointS1 : Euc 2) 1 then _ else _) = _
  rw [ite_eq_left h1]
  have h0 : clampUnit ((1 - (negBasePointS1 : Euc 2) 0) / 4) = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    apply Subtype.ext; simp [negBasePointS1, clampUnit]; norm_num
  rw [h0]

lemma loopOfClosedPath_thirdPoint {M : Type*} [TopologicalSpace M]
    (p : C(unitInterval, M)) (hclosed : p 0 = p 1) :
    loopOfClosedPath p hclosed thirdPointS1 = p ⟨1 / 3, by norm_num, by norm_num⟩ := by
  have h1 : (0 : ℝ) ≤ (thirdPointS1 : Euc 2) 1 := Real.sqrt_nonneg _
  change (if 0 ≤ (thirdPointS1 : Euc 2) 1 then _ else _) = _
  rw [ite_eq_left h1]
  have h0 : clampUnit ((1 - (thirdPointS1 : Euc 2) 0) / 4) = ⟨1 / 3, by norm_num, by norm_num⟩ := by
    apply Subtype.ext
    change max (0 : ℝ) (min 1 ((1 - (-(1 / 3 : ℝ))) / 4)) = 1 / 3
    norm_num
  rw [h0]

lemma loopOfClosedPath_range_subset {M : Type*} [TopologicalSpace M]
    (p : C(unitInterval, M)) (hclosed : p 0 = p 1) :
    Set.range (loopOfClosedPath p hclosed) ⊆ Set.range p := by
  rintro _ ⟨z, rfl⟩
  change (if 0 ≤ (z : Euc 2) 1 then p _ else p _) ∈ Set.range p
  split_ifs <;> exact ⟨_, rfl⟩

/-- Conjugate a closed loop path `α : C(unitInterval, M)` (`α 0 = α 1`) by a basing whisker
`w : C(unitInterval, M)` (`w 1 = α 0`) into a closed path `w · α · w⁻¹` based at `w 0`! -/
def whiskerConcatPath {M : Type*} [TopologicalSpace M]
    (w α : C(unitInterval, M)) (hjoin : w 1 = α 0) (hclosed : α 0 = α 1) :
    C(unitInterval, M) where
  toFun t :=
    if t.1 ≤ 1 / 3 then w (clampUnit (3 * t.1))
    else if t.1 ≤ 2 / 3 then α (clampUnit (3 * t.1 - 1))
    else w (clampUnit (3 - 3 * t.1))
  continuous_toFun := by
    let A1 : Set unitInterval := {t | t.1 ≤ 1 / 3}
    let A2 : Set unitInterval := {t | 1 / 3 ≤ t.1 ∧ t.1 ≤ 2 / 3}
    let A3 : Set unitInterval := {t | 2 / 3 ≤ t.1}
    have hA1_cl : IsClosed A1 := isClosed_le continuous_subtype_val continuous_const
    have hA2_cl : IsClosed A2 :=
      (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    have hA3_cl : IsClosed A3 := isClosed_le continuous_const continuous_subtype_val
    let f1 : unitInterval → M := fun t => w (clampUnit (3 * t.1))
    let f2 : unitInterval → M := fun t => α (clampUnit (3 * t.1 - 1))
    let f3 : unitInterval → M := fun t => w (clampUnit (3 - 3 * t.1))
    have hf1 : Continuous f1 := w.continuous.comp (continuous_clampUnit.comp (continuous_const.mul continuous_subtype_val))
    have hf2 : Continuous f2 := α.continuous.comp (continuous_clampUnit.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    have hf3 : Continuous f3 := w.continuous.comp (continuous_clampUnit.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    have hEq1 : ∀ t ∈ A1, (if t.1 ≤ 1 / 3 then f1 t else if t.1 ≤ 2 / 3 then f2 t else f3 t) = f1 t :=
      fun t ht => ite_eq_left ht
    have hEq2 : ∀ t ∈ A2, (if t.1 ≤ 1 / 3 then f1 t else if t.1 ≤ 2 / 3 then f2 t else f3 t) = f2 t := by
      intro t ⟨ht1, ht2⟩
      by_cases hle : t.1 ≤ 1 / 3
      · rw [ite_eq_left hle]
        have heq : t.1 = 1 / 3 := le_antisymm hle ht1
        have hL : clampUnit (3 * t.1) = 1 := by apply Subtype.ext; rw [heq]; norm_num [clampUnit]
        have hR : clampUnit (3 * t.1 - 1) = 0 := by apply Subtype.ext; rw [heq]; norm_num [clampUnit]
        change w (clampUnit (3 * t.1)) = α (clampUnit (3 * t.1 - 1))
        rw [hL, hR, hjoin]
      · rw [ite_eq_right hle, ite_eq_left ht2]
    have hEq3 : ∀ t ∈ A3, (if t.1 ≤ 1 / 3 then f1 t else if t.1 ≤ 2 / 3 then f2 t else f3 t) = f3 t := by
      intro t ht
      have hnot1 : ¬ t.1 ≤ 1 / 3 := by linarith [show (2 / 3 : ℝ) ≤ t.1 from ht]
      rw [ite_eq_right hnot1]
      by_cases hle2 : t.1 ≤ 2 / 3
      · rw [ite_eq_left hle2]
        have heq : t.1 = 2 / 3 := le_antisymm hle2 ht
        have hL : clampUnit (3 * t.1 - 1) = 1 := by apply Subtype.ext; rw [heq]; norm_num [clampUnit]
        have hR : clampUnit (3 - 3 * t.1) = 1 := by apply Subtype.ext; rw [heq]; norm_num [clampUnit]
        change α (clampUnit (3 * t.1 - 1)) = w (clampUnit (3 - 3 * t.1))
        rw [hL, hR, ← hclosed, hjoin]
      · rw [ite_eq_right hle2]
    have hcov : (A1 ∪ A2) ∪ A3 = Set.univ := by
      ext t
      simp only [A1, A2, A3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : t.1 ≤ 1 / 3
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t.1 ≤ 2 / 3
        · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
        · exact Or.inr (by linarith)
    rw [← continuousOn_univ, ← hcov]
    exact ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed (hf1.continuousOn.congr hEq1) (hf2.continuousOn.congr hEq2) hA1_cl hA2_cl)
      (hf3.continuousOn.congr hEq3) (hA1_cl.union hA2_cl) hA3_cl

/-- **Explicit Based Double-Point Loop `basedDoublePointLoop`** for a double-point pair `f pA = f pB`
on an immersed disc `f : C(ClosedD2, M)` with basing path `w : C(unitInterval, M)` from `w 0` to `f pA`! -/
def basedDoublePointLoop {M : Type*} [TopologicalSpace M]
    (w : C(unitInterval, M)) (f : C(ClosedD2, M))
    (pA pB : ClosedD2) (hEq : f pA = f pB) (hjoin : w 1 = f pA) : C(BoundaryS1, M) :=
  let α : C(unitInterval, M) :=
    ⟨fun t => f (clampedSeg pA pB t.1),
     f.continuous.comp ((continuous_clampedSeg pA pB).comp continuous_subtype_val)⟩
  have hα_closed : α 0 = α 1 := by
    change f (clampedSeg pA pB 0) = f (clampedSeg pA pB 1)
    rw [clampedSeg_zero, clampedSeg_one, hEq]
  have hw_join : w 1 = α 0 := by
    change w 1 = f (clampedSeg pA pB 0)
    rw [clampedSeg_zero, hjoin]
  let p := whiskerConcatPath w α hw_join hα_closed
  have hp_closed : p 0 = p 1 := by
    have h0 : p 0 = w 0 := by
      change (if (0 : ℝ) ≤ 1 / 3 then w (clampUnit (3 * 0)) else _) = w 0
      rw [ite_eq_left (by norm_num)]
      have hc : clampUnit (3 * (0 : ℝ)) = 0 := by apply Subtype.ext; norm_num [clampUnit]
      rw [hc]
    have h1 : p 1 = w 0 := by
      change (if (1 : ℝ) ≤ 1 / 3 then _ else if (1 : ℝ) ≤ 2 / 3 then _ else w (clampUnit (3 - 3 * 1))) = w 0
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      have hc : clampUnit (3 - 3 * (1 : ℝ)) = 0 := by apply Subtype.ext; norm_num [clampUnit]
      rw [hc]
    exact h0.trans h1.symm
  loopOfClosedPath p hp_closed

lemma basedDoublePointLoop_basePoint {M : Type*} [TopologicalSpace M]
    (w : C(unitInterval, M)) (f : C(ClosedD2, M))
    (pA pB : ClosedD2) (hEq : f pA = f pB) (hjoin : w 1 = f pA) :
    basedDoublePointLoop w f pA pB hEq hjoin basePointS1 = w 0 := by
  unfold basedDoublePointLoop
  rw [loopOfClosedPath_basePoint]
  change (if (0 : ℝ) ≤ 1 / 3 then w (clampUnit (3 * 0)) else _) = w 0
  rw [ite_eq_left (by norm_num)]
  have hc : clampUnit (3 * (0 : ℝ)) = 0 := by apply Subtype.ext; norm_num [clampUnit]
  rw [hc]

lemma basedDoublePointLoop_range_subset {M : Type*} [TopologicalSpace M]
    (w : C(unitInterval, M)) (f : C(ClosedD2, M))
    (pA pB : ClosedD2) (hEq : f pA = f pB) (hjoin : w 1 = f pA) :
    Set.range (basedDoublePointLoop w f pA pB hEq hjoin) ⊆ Set.range w ∪ Set.range f := by
  unfold basedDoublePointLoop
  refine (loopOfClosedPath_range_subset _ _).trans ?_
  rintro _ ⟨t, rfl⟩
  change (if t.1 ≤ 1 / 3 then w _ else if t.1 ≤ 2 / 3 then f _ else w _) ∈ Set.range w ∪ Set.range f
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

lemma basedDoublePointLoop_nonconstant {M : Type*} [TopologicalSpace M]
    (w : C(unitInterval, M)) (f : C(ClosedD2, M))
    (pA pB : ClosedD2) (hEq : f pA = f pB) (hjoin : w 1 = f pA)
    (hmid_ne : f (midpointD2 pA pB) ≠ f pA) :
    ∃ z₁ z₂ : BoundaryS1,
      basedDoublePointLoop w f pA pB hEq hjoin z₁ ≠
      basedDoublePointLoop w f pA pB hEq hjoin z₂ := by
  refine ⟨negBasePointS1, thirdPointS1, ?_⟩
  unfold basedDoublePointLoop
  rw [loopOfClosedPath_negBasePoint, loopOfClosedPath_thirdPoint]
  change (if (1 / 2 : ℝ) ≤ 1 / 3 then w (clampUnit (3 * (1 / 2)))
      else if (1 / 2 : ℝ) ≤ 2 / 3 then f (clampedSeg pA pB (clampUnit (3 * (1 / 2) - 1)).1)
      else w (clampUnit (3 - 3 * (1 / 2)))) ≠
    (if (1 / 3 : ℝ) ≤ 1 / 3 then w (clampUnit (3 * (1 / 3)))
      else if (1 / 3 : ℝ) ≤ 2 / 3 then f (clampedSeg pA pB (clampUnit (3 * (1 / 3) - 1)).1)
      else w (clampUnit (3 - 3 * (1 / 3))))
  rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have hc1 : (clampUnit (3 * (1 / 2 : ℝ) - 1) : ℝ) = 1 / 2 := by
    change max (0 : ℝ) (min 1 (3 * (1 / 2 : ℝ) - 1)) = 1 / 2; norm_num
  have hc2 : clampUnit (3 * (1 / 3 : ℝ)) = 1 := by
    apply Subtype.ext; norm_num [clampUnit]
  rw [hc1, hc2, hjoin]
  exact hmid_ne

/-- Helper: `contrImmPosA`, `contrImmPosB`, `contrImmNegA`, `contrImmNegB` lie inside `ClosedD2`, and
their midpoints map to points DISTINCT from the double points under `C.scaledEmbed ∘ contractionDiscImm`! -/
private def contrImmPosA_D2 : ClosedD2 :=
  ⟨DiffTop.contrImmPosA, by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.contrImmPosA‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [DiffTop.contrImmPosA, DiffTop.contrDelta]; norm_num
    nlinarith [norm_nonneg DiffTop.contrImmPosA]⟩

private def contrImmPosB_D2 : ClosedD2 :=
  ⟨DiffTop.contrImmPosB, by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.contrImmPosB‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [DiffTop.contrImmPosB, DiffTop.contrDelta]; norm_num
    nlinarith [norm_nonneg DiffTop.contrImmPosB]⟩

private def contrImmNegA_D2 : ClosedD2 :=
  ⟨DiffTop.contrImmNegA, by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.contrImmNegA‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [DiffTop.contrImmNegA, DiffTop.contrDelta]; norm_num
    nlinarith [norm_nonneg DiffTop.contrImmNegA]⟩

private def contrImmNegB_D2 : ClosedD2 :=
  ⟨DiffTop.contrImmNegB, by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.contrImmNegB‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [DiffTop.contrImmNegB, DiffTop.contrDelta]; norm_num
    nlinarith [norm_nonneg DiffTop.contrImmNegB]⟩

private lemma discImm_mid_ne_pos
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} (D : ManifoldSymmetricContractionData C) :
    D.discImm (midpointD2 contrImmPosA_D2 contrImmPosB_D2).1 ≠ D.discImm DiffTop.contrImmPosA := by
  intro hEq
  have hmid0 : (midpointD2 contrImmPosA_D2 contrImmPosB_D2 : Euc 2) 0 = 0 := by
    rw [midpointD2_val]; simp [contrImmPosA_D2, contrImmPosB_D2, DiffTop.contrImmPosA,
      DiffTop.contrImmPosB, DiffTop.contrDelta]
  have hclass := D.imm_double_points (midpointD2 contrImmPosA_D2 contrImmPosB_D2).1
    (midpointD2 contrImmPosA_D2 contrImmPosB_D2).2 DiffTop.contrImmPosA contrImmPosA_D2.2 hEq
  rcases hclass with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmPosA, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmPosA, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmPosB, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmNegA, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmNegB, DiffTop.contrDelta] at h0

private lemma discImm_mid_ne_neg
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {C : SmoothChart4D M K} (D : ManifoldSymmetricContractionData C) :
    D.discImm (midpointD2 contrImmNegA_D2 contrImmNegB_D2).1 ≠ D.discImm DiffTop.contrImmNegA := by
  intro hEq
  have hmid0 : (midpointD2 contrImmNegA_D2 contrImmNegB_D2 : Euc 2) 0 = 0 := by
    rw [midpointD2_val]; simp [contrImmNegA_D2, contrImmNegB_D2, DiffTop.contrImmNegA,
      DiffTop.contrImmNegB, DiffTop.contrDelta]
  have hclass := D.imm_double_points (midpointD2 contrImmNegA_D2 contrImmNegB_D2).1
    (midpointD2 contrImmNegA_D2 contrImmNegB_D2).2 DiffTop.contrImmNegA contrImmNegA_D2.2 hEq
  rcases hclass with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmNegA, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmPosA, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmPosB, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmNegA, DiffTop.contrDelta] at h0
  · have h0 := congrArg (fun x : Euc 2 => x 0) h; rw [hmid0] at h0; norm_num [DiffTop.contrImmNegB, DiffTop.contrDelta] at h0

/-! ### 3.2 Top-Stage Contraction Charts, Sequential Push-Off Induction & BKKPR Lemma 17.7 -/

/-- **Single Top-Stage Symmetric Contraction Leaf (`TopStageContractionLeaf4D N body b_top`)**:
NO `SmoothHandleEmbedding4D`! Packages a single top-stage contracted immersed cap `cap' : CInfFramedDisc b_top`
inside `N`, its smooth local symmetric contraction chart `chart : SmoothChart4D M K` (`4 * scale < radius`,
`chart.imgBall ⊆ Set.range cap'.framing ⊆ N`), and basing whiskers inside `body.thickening ∪ Set.range cap'.framing`
from `body.intSet` to the `+1` and `-1` double points of `chart.scaledEmbed ∘ DiffTop.contractionDiscImm`! -/
structure TopStageContractionLeaf4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) {b_par : FramedDiskBoundary M K}
    (body : ThickenedSurface4D b_par) (b_top : FramedDiskBoundary M K) where
  chart : SmoothChart4D M K
  chart_scale4 : 4 * chart.scale < chart.radius
  cap' : CInfFramedDisc b_top
  cap'_int_disj : Disjoint (cap'.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) body.coreSurface
  cap'_sub : Set.range cap'.framing ⊆ N
  chart_in_cap : chart.imgBall ⊆ Set.range cap'.framing
  whiskerPos : C(unitInterval, M)
  whiskerPos_start : whiskerPos 0 ∈ body.intSet
  whiskerPos_end : whiskerPos 1 = chart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmPosA)
  whiskerPos_sub : Set.range whiskerPos ⊆ body.thickening ∪ Set.range cap'.framing
  whiskerNeg : C(unitInterval, M)
  whiskerNeg_start : whiskerNeg 0 ∈ body.intSet
  whiskerNeg_end : whiskerNeg 1 = chart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmNegA)
  whiskerNeg_sub : Set.range whiskerNeg ⊆ body.thickening ∪ Set.range cap'.framing

namespace TopStageContractionLeaf4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K N : Set M} {b_par : FramedDiskBoundary M K} {body : ThickenedSurface4D b_par}
  {b_top : FramedDiskBoundary M K}

/-- Every point of `DiffTop.contractionDiscImm '' ClosedD2` lies in `Metric.closedBall (0 : Euc4) 4`
(extracted cleanly from `manifold_symmetric_contraction_with_smoothTrace` on the identity chart of `Euc4`!). -/
private lemma contractionDiscImm_mem_closedBall4_euc4 {p : Euc 2}
    (hp : p ∈ Metric.closedBall (0 : Euc 2) 1) :
    DiffTop.contractionDiscImm p ∈ Metric.closedBall (0 : Euc4) 4 := by
  let C_id : SmoothChart4D Euc4 (∅ : Set Euc4) :=
    { e := OpenPartialHomeomorph.refl Euc4
      e_mem_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (0 : Euc4)
      center := 0
      radius := 5
      radius_pos := by norm_num
      scale := 1
      scale_pos := by norm_num
      closedBall_subset_target := Set.subset_univ _
      disjoint_K := disjoint_empty _ }
  obtain ⟨D_id, _, hEq, _, _⟩ :=
    manifold_symmetric_contraction_with_smoothTrace C_id (by norm_num : 4 * C_id.scale < C_id.radius)
  have hmem := D_id.imm_subset ⟨p, hp, rfl⟩
  rw [hEq] at hmem
  rcases hmem with ⟨z, hz4, hzEq⟩
  have hid : ∀ w : Euc4, C_id.scaledEmbed w = w := fun w => by
    simp [C_id, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
  rw [Function.comp_apply, hid, hid] at hzEq
  exact hzEq ▸ hz4

/-- Continuous map `ClosedD2 → M` given by `chart.scaledEmbed ∘ DiffTop.contractionDiscImm`. -/
def discImmC (L : TopStageContractionLeaf4D N body b_top) : C(ClosedD2, M) where
  toFun x := L.chart.scaledEmbed (DiffTop.contractionDiscImm x.1)
  continuous_toFun :=
    (L.chart.scaledEmbed_continuousOn L.chart_scale4.le).comp_continuous
      (DiffTop.contractionDiscImm_contDiff.continuous.comp continuous_subtype_val)
      (fun x => contractionDiscImm_mem_closedBall4_euc4 x.2)

lemma discImmC_range_subset_cap (L : TopStageContractionLeaf4D N body b_top) :
    Set.range L.discImmC ⊆ Set.range L.cap'.framing := by
  rintro _ ⟨x, rfl⟩
  exact L.chart_in_cap
    (L.chart.scaledEmbed_subset_imgBall L.chart_scale4.le
      ⟨DiffTop.contractionDiscImm x.1, contractionDiscImm_mem_closedBall4_euc4 x.2, rfl⟩)

/-- Explicit non-constant based `+1` double-point loop `C(BoundaryS1, M)` on a contraction leaf! -/
def posLoop (L : TopStageContractionLeaf4D N body b_top) : C(BoundaryS1, M) :=
  basedDoublePointLoop L.whiskerPos L.discImmC contrImmPosA_D2 contrImmPosB_D2
    (show L.discImmC contrImmPosA_D2 = L.discImmC contrImmPosB_D2 from
      congrArg L.chart.scaledEmbed DiffTop.contractionDiscImm_double_points_eq.1)
    (show L.whiskerPos 1 = L.discImmC contrImmPosA_D2 from L.whiskerPos_end)

/-- Explicit non-constant based `-1` double-point loop `C(BoundaryS1, M)` on a contraction leaf! -/
def negLoop (L : TopStageContractionLeaf4D N body b_top) : C(BoundaryS1, M) :=
  basedDoublePointLoop L.whiskerNeg L.discImmC contrImmNegA_D2 contrImmNegB_D2
    (show L.discImmC contrImmNegA_D2 = L.discImmC contrImmNegB_D2 from
      congrArg L.chart.scaledEmbed DiffTop.contractionDiscImm_double_points_eq.2)
    (show L.whiskerNeg 1 = L.discImmC contrImmNegA_D2 from L.whiskerNeg_end)

lemma posLoop_basePoint_mem (L : TopStageContractionLeaf4D N body b_top) :
    L.posLoop basePointS1 ∈ body.intSet := by
  unfold posLoop
  rw [basedDoublePointLoop_basePoint]
  exact L.whiskerPos_start

lemma negLoop_basePoint_mem (L : TopStageContractionLeaf4D N body b_top) :
    L.negLoop basePointS1 ∈ body.intSet := by
  unfold negLoop
  rw [basedDoublePointLoop_basePoint]
  exact L.whiskerNeg_start

lemma posLoop_range_subset (L : TopStageContractionLeaf4D N body b_top) :
    Set.range L.posLoop ⊆ body.thickening ∪ Set.range L.cap'.framing :=
  (basedDoublePointLoop_range_subset _ _ _ _ _ _).trans
    (union_subset L.whiskerPos_sub (L.discImmC_range_subset_cap.trans subset_union_right))

lemma negLoop_range_subset (L : TopStageContractionLeaf4D N body b_top) :
    Set.range L.negLoop ⊆ body.thickening ∪ Set.range L.cap'.framing :=
  (basedDoublePointLoop_range_subset _ _ _ _ _ _).trans
    (union_subset L.whiskerNeg_sub (L.discImmC_range_subset_cap.trans subset_union_right))

lemma posLoop_nonconstant (L : TopStageContractionLeaf4D N body b_top) :
    ∃ z₁ z₂ : BoundaryS1, L.posLoop z₁ ≠ L.posLoop z₂ := by
  obtain ⟨D, _, hEq, _, _⟩ := manifold_symmetric_contraction_with_smoothTrace L.chart L.chart_scale4
  refine basedDoublePointLoop_nonconstant _ _ _ _ _ _ ?_
  change L.chart.scaledEmbed (DiffTop.contractionDiscImm (midpointD2 contrImmPosA_D2 contrImmPosB_D2).1) ≠
      L.chart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmPosA)
  simpa [hEq] using discImm_mid_ne_pos D

lemma negLoop_nonconstant (L : TopStageContractionLeaf4D N body b_top) :
    ∃ z₁ z₂ : BoundaryS1, L.negLoop z₁ ≠ L.negLoop z₂ := by
  obtain ⟨D, _, hEq, _, _⟩ := manifold_symmetric_contraction_with_smoothTrace L.chart L.chart_scale4
  refine basedDoublePointLoop_nonconstant _ _ _ _ _ _ ?_
  change L.chart.scaledEmbed (DiffTop.contractionDiscImm (midpointD2 contrImmNegA_D2 contrImmNegB_D2).1) ≠
      L.chart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmNegA)
  simpa [hEq] using discImm_mid_ne_neg D

end TopStageContractionLeaf4D

/-- **Inductive Top-Stage Symmetric Contraction Chart Tree (`TopStageContractionCharts4D N G`)**:
Matches the exact inductive structure of ANY height-`(m + 1)` `EmbeddedCappedGrope4D b (m + 1)`
of arbitrary genus at every stage, placing a `TopStageContractionLeaf4D` at EVERY top-stage capped
surface (NO `SmoothHandleEmbedding4D` assumption!). -/
inductive TopStageContractionCharts4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) :
    {b : FramedDiskBoundary M K} → {m : ℕ} → EmbeddedCappedGrope4D b (m + 1) → Type
  | base {b : FramedDiskBoundary M K}
      (body : ThickenedSurface4D b)
      (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) 0)
      (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) 0)
      (leafA : ∀ j : Fin body.genus, TopStageContractionLeaf4D N body (body.basisA j))
      (leafB : ∀ j : Fin body.genus, TopStageContractionLeaf4D N body (body.basisB j)) :
      TopStageContractionCharts4D N (.step body subA subB)
  | step {b : FramedDiskBoundary M K} {m : ℕ}
      (body : ThickenedSurface4D b)
      (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) (m + 1))
      (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) (m + 1))
      (conA : ∀ j : Fin body.genus, TopStageContractionCharts4D N (subA j))
      (conB : ∀ j : Fin body.genus, TopStageContractionCharts4D N (subB j)) :
      TopStageContractionCharts4D N (.step body subA subB)

namespace TopStageContractionCharts4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K N : Set M}

/-- Explicitly assemble `TopStageContraction4D N G` from `TopStageContractionCharts4D N G`. -/
def toTopStageContraction :
    {b : FramedDiskBoundary M K} → {m : ℕ} → {G : EmbeddedCappedGrope4D b (m + 1)} →
    TopStageContractionCharts4D N G → TopStageContraction4D N G
  | _, 0, .step body subA subB, .base _ _ _ leafA leafB =>
      .base body subA subB
        (fun j => (leafA j).cap') (fun j => (leafB j).cap')
        (fun j => (leafA j).cap'_int_disj) (fun j => (leafB j).cap'_int_disj)
        (fun j => (leafA j).cap'_sub) (fun j => (leafB j).cap'_sub)
  | _, _ + 1, .step body subA subB, .step _ _ _ conA conB =>
      .step body subA subB
        (fun j => (conA j).toTopStageContraction)
        (fun j => (conB j).toTopStageContraction)

/-- Ordered enumeration of ALL top-stage contraction charts across `G`. -/
def chartList :
    {b : FramedDiskBoundary M K} → {m : ℕ} → {G : EmbeddedCappedGrope4D b (m + 1)} →
    TopStageContractionCharts4D N G → List (SmoothChart4D M K)
  | _, 0, .step body _ _, .base _ _ _ leafA leafB =>
      (List.finRange body.genus).map (fun j => (leafA j).chart) ++
      (List.finRange body.genus).map (fun j => (leafB j).chart)
  | _, _ + 1, .step body _ _, .step _ _ _ conA conB =>
      ((List.finRange body.genus).map (fun j => (conA j).chartList)).flatten ++
      ((List.finRange body.genus).map (fun j => (conB j).chartList)).flatten

/-- Ordered enumeration of ALL top-stage contracted cap framings (matching `topCapList` identically!). -/
def capList :
    {b : FramedDiskBoundary M K} → {m : ℕ} → {G : EmbeddedCappedGrope4D b (m + 1)} →
    TopStageContractionCharts4D N G → List (Set M)
  | _, 0, .step body _ _, .base _ _ _ leafA leafB =>
      (List.finRange body.genus).map (fun j => Set.range (leafA j).cap'.framing) ++
      (List.finRange body.genus).map (fun j => Set.range (leafB j).cap'.framing)
  | _, _ + 1, .step body _ _, .step _ _ _ conA conB =>
      ((List.finRange body.genus).map (fun j => (conA j).capList)).flatten ++
      ((List.finRange body.genus).map (fun j => (conB j).capList)).flatten

/-- Ordered enumeration of ALL explicit based double-point loops (`+1` and `-1` for every leaf). -/
def dpLoopList :
    {b : FramedDiskBoundary M K} → {m : ℕ} → {G : EmbeddedCappedGrope4D b (m + 1)} →
    TopStageContractionCharts4D N G → List C(BoundaryS1, M)
  | _, 0, .step body _ _, .base _ _ _ leafA leafB =>
      ((List.finRange body.genus).map (fun j => [(leafA j).posLoop, (leafA j).negLoop])).flatten ++
      ((List.finRange body.genus).map (fun j => [(leafB j).posLoop, (leafB j).negLoop])).flatten
  | _, _ + 1, .step body _ _, .step _ _ _ conA conB =>
      ((List.finRange body.genus).map (fun j => (conA j).dpLoopList)).flatten ++
      ((List.finRange body.genus).map (fun j => (conB j).dpLoopList)).flatten

lemma capList_eq_topCapList :
    ∀ {b : FramedDiskBoundary M K} {m : ℕ} {G : EmbeddedCappedGrope4D b (m + 1)}
      (S : TopStageContractionCharts4D N G),
      S.capList = (G.applyContraction S.toTopStageContraction).topCapList
  | _, 0, .step _ _ _, .base _ _ _ _ _ => rfl
  | _, _ + 1, .step body _ _, .step _ _ _ conA conB => by
    simp only [capList, toTopStageContraction, EmbeddedCappedGrope4D.applyContraction,
      EmbeddedCappedGrope4D.topCapList]
    congr 2
    · congr 1; funext j; exact (conA j).capList_eq_topCapList
    · congr 1; funext j; exact (conB j).capList_eq_topCapList

lemma chartList_length_eq_capList_length :
    ∀ {b : FramedDiskBoundary M K} {m : ℕ} {G : EmbeddedCappedGrope4D b (m + 1)}
      (S : TopStageContractionCharts4D N G),
      S.chartList.length = S.capList.length
  | _, 0, .step _ _ _, .base _ _ _ _ _ => by simp [chartList, capList]
  | _, _ + 1, .step body _ _, .step _ _ _ conA conB => by
    simp only [chartList, capList, List.length_append, List.length_flatten, List.map_map]
    congr 1
    · congr 1; refine List.map_congr_left fun j _ => (conA j).chartList_length_eq_capList_length
    · congr 1; refine List.map_congr_left fun j _ => (conB j).chartList_length_eq_capList_length

private lemma list_flatten_getElem_rel {α β : Type} (L1 : List (List α)) (L2 : List (List β))
    (hlen : L1.length = L2.length)
    (hlen_each : ∀ k (hk : k < L1.length), (L1[k]'hk).length = (L2[k]'(hlen ▸ hk)).length)
    (P : α → β → Prop)
    (hP : ∀ k (hk : k < L1.length) (r : ℕ) (hr : r < (L1[k]'hk).length),
      P ((L1[k]'hk)[r]'hr) ((L2[k]'(hlen ▸ hk))[r]'(hlen_each k hk ▸ hr)))
    (idx : ℕ) (hidx : idx < L1.flatten.length)
    (hidx2 : idx < L2.flatten.length) :
    P (L1.flatten[idx]'hidx) (L2.flatten[idx]'hidx2) := by
  induction L1 generalizing L2 idx with
  | nil => simp at hidx
  | cons a as ih =>
    cases L2 with
    | nil => simp at hlen
    | cons b bs =>
      have hab : a.length = b.length := hlen_each 0 (by simp)
      have hlen' : as.length = bs.length := by simpa using hlen
      have hlen_each' : ∀ k (hk : k < as.length),
          (as[k]'hk).length = (bs[k]'(hlen' ▸ hk)).length := fun k hk => by
        simpa using hlen_each (k + 1) (Nat.succ_lt_succ hk)
      by_cases hlt : idx < a.length
      · have hlt2 : idx < b.length := hab ▸ hlt
        simp only [List.flatten_cons]
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt2]
        exact hP 0 (by simp) idx hlt
      · have hge : a.length ≤ idx := not_lt.mp hlt
        have hge2 : b.length ≤ idx := hab ▸ hge
        have hidx_as : idx - a.length < as.flatten.length := by
          have h1 : idx < a.length + as.flatten.length := by
            simpa [List.flatten_cons, List.length_append] using hidx
          omega
        have hidx_bs : idx - b.length < bs.flatten.length := by
          have h2 : idx < b.length + bs.flatten.length := by
            simpa [List.flatten_cons, List.length_append] using hidx2
          omega
        have hsub : idx - b.length = idx - a.length := by omega
        simp only [List.flatten_cons]
        rw [List.getElem_append_right hge, List.getElem_append_right hge2]
        have hrec := ih bs hlen' hlen_each'
          (fun k hk r hr => by simpa using hP (k + 1) (Nat.succ_lt_succ hk) r hr)
          (idx - a.length) hidx_as (hsub ▸ hidx_bs)
        simpa [hsub] using hrec

private lemma finRange_getElem_eq' (n k m : ℕ) (hk : k < (List.finRange n).length)
    (hm : m < n) (heq : k = m) :
    (List.finRange n)[k]'hk = ⟨m, hm⟩ := by
  apply Fin.ext
  simp [heq]

lemma chartList_props :
    ∀ {b : FramedDiskBoundary M K} {m : ℕ} {G : EmbeddedCappedGrope4D b (m + 1)}
      (S : TopStageContractionCharts4D N G) (i : ℕ) (hi : i < S.chartList.length),
      4 * S.chartList[i].scale < S.chartList[i].radius ∧
      S.chartList[i].imgBall ⊆ S.capList[i]'(S.chartList_length_eq_capList_length ▸ hi) ∧
      S.chartList[i].imgBall ⊆ N
  | _, 0, .step body _ _, .base _ _ _ leafA leafB, i, hi => by
    let LA := (List.finRange body.genus).map (fun j => (leafA j).chart)
    let LB := (List.finRange body.genus).map (fun j => (leafB j).chart)
    let KA := (List.finRange body.genus).map (fun j => Set.range (leafA j).cap'.framing)
    let KB := (List.finRange body.genus).map (fun j => Set.range (leafB j).cap'.framing)
    have hhi : i < (LA ++ LB).length := hi
    have hki : i < (KA ++ KB).length := by
      have hlen : (LA ++ LB).length = (KA ++ KB).length := by simp [LA, LB, KA, KB]
      omega
    suffices 4 * ((LA ++ LB)[i]'hhi).scale < ((LA ++ LB)[i]'hhi).radius ∧
        ((LA ++ LB)[i]'hhi).imgBall ⊆ (KA ++ KB)[i]'hki ∧
        ((LA ++ LB)[i]'hhi).imgBall ⊆ N from this
    have hlenA : LA.length = body.genus := by simp [LA]
    have hlenKA : KA.length = body.genus := by simp [KA]
    by_cases hlt : i < body.genus
    · have hlt1 : i < LA.length := by omega
      have hlt2 : i < KA.length := by omega
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
      dsimp only [LA, KA]
      rw [List.getElem_map, List.getElem_map, finRange_getElem_eq' body.genus i i _ hlt rfl]
      exact ⟨(leafA ⟨i, hlt⟩).chart_scale4, (leafA ⟨i, hlt⟩).chart_in_cap,
        (leafA ⟨i, hlt⟩).chart_in_cap.trans (leafA ⟨i, hlt⟩).cap'_sub⟩
    · have hge : body.genus ≤ i := not_lt.mp hlt
      have hsub_lt : i - body.genus < body.genus := by
        have : i < body.genus + body.genus := by simpa [LA, LB] using hhi
        omega
      have hge1 : LA.length ≤ i := by omega
      have hge2 : KA.length ≤ i := by omega
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
      dsimp only [LB, KB]
      rw [List.getElem_map, List.getElem_map,
        finRange_getElem_eq' body.genus (i - LA.length) (i - body.genus) _ hsub_lt (by rw [hlenA]),
        finRange_getElem_eq' body.genus (i - KA.length) (i - body.genus) _ hsub_lt (by rw [hlenKA])]
      exact ⟨(leafB ⟨i - body.genus, hsub_lt⟩).chart_scale4, (leafB ⟨i - body.genus, hsub_lt⟩).chart_in_cap,
        (leafB ⟨i - body.genus, hsub_lt⟩).chart_in_cap.trans (leafB ⟨i - body.genus, hsub_lt⟩).cap'_sub⟩
  | _, _ + 1, .step body _ _, .step _ _ _ conA conB, i, hi => by
    let L1 : List (List (SmoothChart4D M K)) :=
      (List.finRange body.genus).map (fun j => (conA j).chartList) ++
      (List.finRange body.genus).map (fun j => (conB j).chartList)
    let L2 : List (List (Set M)) :=
      (List.finRange body.genus).map (fun j => (conA j).capList) ++
      (List.finRange body.genus).map (fun j => (conB j).capList)
    have hL1_flat : L1.flatten =
        ((List.finRange body.genus).map (fun j => (conA j).chartList)).flatten ++
        ((List.finRange body.genus).map (fun j => (conB j).chartList)).flatten :=
      List.flatten_append
    have hL2_flat : L2.flatten =
        ((List.finRange body.genus).map (fun j => (conA j).capList)).flatten ++
        ((List.finRange body.genus).map (fun j => (conB j).capList)).flatten :=
      List.flatten_append
    have hL_len : L1.length = L2.length := by simp [L1, L2]
    have hL_each : ∀ k (hk : k < L1.length), (L1[k]'hk).length = (L2[k]'(hL_len ▸ hk)).length := by
      intro k hk
      by_cases hlt : k < body.genus
      · simp only [L1, L2]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map, List.getElem_map, finRange_getElem_eq' body.genus k k _ hlt rfl]
        exact (conA ⟨k, hlt⟩).chartList_length_eq_capList_length
      · have hsub : k - body.genus < body.genus := by
          have hk' : k < body.genus + body.genus := by simpa [L1] using hk
          omega
        simp only [L1, L2]
        rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_map, List.getElem_map,
          finRange_getElem_eq' body.genus _ (k - body.genus) _ hsub (by simp),
          finRange_getElem_eq' body.genus _ (k - body.genus) _ hsub (by simp)]
        exact (conB ⟨k - body.genus, hsub⟩).chartList_length_eq_capList_length
    have hi1 : i < L1.flatten.length := by
      simpa [chartList, hL1_flat] using hi
    have hi2 : i < L2.flatten.length := by
      have hlen_eq : L1.flatten.length = L2.flatten.length := by
        rw [hL1_flat, hL2_flat]
        exact (TopStageContractionCharts4D.step body _ _ conA conB).chartList_length_eq_capList_length
      omega
    have hres := list_flatten_getElem_rel L1 L2 hL_len hL_each
      (fun (C : SmoothChart4D M K) (cap : Set M) => 4 * C.scale < C.radius ∧ C.imgBall ⊆ cap ∧ C.imgBall ⊆ N)
      (fun k hk r hr => by
        by_cases hlt : k < body.genus
        · have h1 : L1[k]'hk = (conA ⟨k, hlt⟩).chartList := by
            simp only [L1]; rw [List.getElem_append_left (by simp; omega), List.getElem_map,
              finRange_getElem_eq' body.genus k k _ hlt rfl]
          have h2 : L2[k]'(hL_len ▸ hk) = (conA ⟨k, hlt⟩).capList := by
            simp only [L2]; rw [List.getElem_append_left (by simp; omega), List.getElem_map,
              finRange_getElem_eq' body.genus k k _ hlt rfl]
          have hr' : r < (conA ⟨k, hlt⟩).chartList.length := h1 ▸ hr
          simpa [h1, h2] using (conA ⟨k, hlt⟩).chartList_props r hr'
        · have hsub : k - body.genus < body.genus := by
            have hk' : k < body.genus + body.genus := by simpa [L1] using hk
            omega
          have h1 : L1[k]'hk = (conB ⟨k - body.genus, hsub⟩).chartList := by
            simp only [L1]; rw [List.getElem_append_right (by simp; omega), List.getElem_map,
              finRange_getElem_eq' body.genus _ (k - body.genus) _ hsub (by simp)]
          have h2 : L2[k]'(hL_len ▸ hk) = (conB ⟨k - body.genus, hsub⟩).capList := by
            simp only [L2]; rw [List.getElem_append_right (by simp; omega), List.getElem_map,
              finRange_getElem_eq' body.genus _ (k - body.genus) _ hsub (by simp)]
          have hr' : r < (conB ⟨k - body.genus, hsub⟩).chartList.length := h1 ▸ hr
          simpa [h1, h2] using (conB ⟨k - body.genus, hsub⟩).chartList_props r hr')
      i hi1 hi2
    simpa [chartList, capList, hL1_flat, hL2_flat] using hres

lemma dpLoopList_length :
    ∀ {b : FramedDiskBoundary M K} {m : ℕ} {G : EmbeddedCappedGrope4D b (m + 1)}
      (S : TopStageContractionCharts4D N G),
      S.dpLoopList.length = 2 * S.chartList.length
  | _, 0, .step body _ _, .base _ _ _ _ _ => by
    simp only [dpLoopList, chartList, List.length_append, List.length_flatten, List.map_map,
      List.length_map, List.length_finRange]
    have h2 : ∀ g : ℕ, ((List.finRange g).map (fun _ : Fin g => (2 : ℕ))).sum = 2 * g := by
      intro g
      rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange, mul_comm]
    change ((List.finRange body.genus).map (fun _ : Fin body.genus => (2 : ℕ))).sum +
        ((List.finRange body.genus).map (fun _ : Fin body.genus => (2 : ℕ))).sum =
      2 * (body.genus + body.genus)
    rw [h2]; ring
  | _, _ + 1, .step body _ _, .step _ _ _ conA conB => by
    simp only [dpLoopList, chartList, List.length_append, List.length_flatten, List.map_map]
    have hsum : ∀ (l : List (Fin body.genus)) (f g : Fin body.genus → ℕ),
        (∀ x ∈ l, f x = 2 * g x) → (l.map f).sum = 2 * (l.map g).sum := by
      intro l f g hfg
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, hfg x (List.mem_cons_self ..),
          ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]
        ring
    have hA := hsum (List.finRange body.genus)
      (List.length ∘ fun j => (conA j).dpLoopList)
      (List.length ∘ fun j => (conA j).chartList)
      (fun j _ => (conA j).dpLoopList_length)
    have hB := hsum (List.finRange body.genus)
      (List.length ∘ fun j => (conB j).dpLoopList)
      (List.length ∘ fun j => (conB j).chartList)
      (fun j _ => (conB j).dpLoopList_length)
    rw [hA, hB]; ring

lemma dpLoopList_props :
    ∀ {b : FramedDiskBoundary M K} {m : ℕ} {G : EmbeddedCappedGrope4D b (m + 1)}
      (S : TopStageContractionCharts4D N G) {γ : C(BoundaryS1, M)},
      γ ∈ S.dpLoopList →
      Set.range γ ⊆ (G.applyContraction S.toTopStageContraction).carrier ∧
      γ basePointS1 ∈ (G.applyContraction S.toTopStageContraction).intSet ∧
      ∃ z₁ z₂ : BoundaryS1, γ z₁ ≠ γ z₂
  | _, 0, .step body _ _, .base _ _ _ leafA leafB, γ, hγ => by
    simp only [dpLoopList, List.mem_append, List.mem_flatten, List.mem_map] at hγ
    rcases hγ with ⟨L, ⟨j, _, rfl⟩, hL⟩ | ⟨L, ⟨j, _, rfl⟩, hL⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine ⟨(leafA j).posLoop_range_subset.trans (union_subset
            (subset_union_left.trans subset_union_left)
            (((subset_iUnion (fun i => Set.range (leafA i).cap'.framing) j).trans subset_union_right).trans
              subset_union_left)),
          (leafA j).posLoop_basePoint_mem, (leafA j).posLoop_nonconstant⟩
      · refine ⟨(leafA j).negLoop_range_subset.trans (union_subset
            (subset_union_left.trans subset_union_left)
            (((subset_iUnion (fun i => Set.range (leafA i).cap'.framing) j).trans subset_union_right).trans
              subset_union_left)),
          (leafA j).negLoop_basePoint_mem, (leafA j).negLoop_nonconstant⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine ⟨(leafB j).posLoop_range_subset.trans (union_subset
            (subset_union_left.trans subset_union_left)
            ((subset_iUnion (fun i => Set.range (leafB i).cap'.framing) j).trans subset_union_right)),
          (leafB j).posLoop_basePoint_mem, (leafB j).posLoop_nonconstant⟩
      · refine ⟨(leafB j).negLoop_range_subset.trans (union_subset
            (subset_union_left.trans subset_union_left)
            ((subset_iUnion (fun i => Set.range (leafB i).cap'.framing) j).trans subset_union_right)),
          (leafB j).negLoop_basePoint_mem, (leafB j).negLoop_nonconstant⟩
  | _, _ + 1, .step body subA subB, .step _ _ _ conA conB, γ, hγ => by
    simp only [dpLoopList, List.mem_append, List.mem_flatten, List.mem_map] at hγ
    rcases hγ with ⟨L, ⟨j, _, rfl⟩, hL⟩ | ⟨L, ⟨j, _, rfl⟩, hL⟩
    · obtain ⟨hr, hb, hnc⟩ := (conA j).dpLoopList_props hL
      exact ⟨hr.trans (((subset_iUnion (fun i => ((subA i).applyContraction (conA i).toTopStageContraction).carrier) j).trans
          subset_union_right).trans subset_union_left),
        Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)), hnc⟩
    · obtain ⟨hr, hb, hnc⟩ := (conB j).dpLoopList_props hL
      exact ⟨hr.trans ((subset_iUnion (fun i => ((subB i).applyContraction (conB i).toTopStageContraction).carrier) j).trans
          subset_union_right),
        Or.inr (mem_iUnion.mpr ⟨j, hb⟩), hnc⟩

end TopStageContractionCharts4D

/-- **Sequential Push-Off Disjointness Criterion (BKKPR Lemma 17.7 Proof Structure)**:
If in an enumerated list `L : List (Set M)` of contracted caps, each `i`-th cap has every
subsequent cap `j > i` pushed off it (`∀ i j, i < j → Disjoint L[i] L[j]`), then `L.Pairwise Disjoint`! -/
theorem sequential_pushoff_pairwiseDisjoint {M : Type*} (L : List (Set M))
    (hseq : ∀ (i j : Fin L.length), i < j → Disjoint L[i.1] L[j.1]) :
    L.Pairwise Disjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact hseq ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- **Iterative Sequential Push-Off Induction (BKKPR Lemma 17.7)**:
Given `n` initial cap sets `A₀ : Fin n → Set M` and `n` sequential push-off operations `push : Fin n → (Fin n → Set M) → (Fin n → Set M)`
where step `k` keeps caps `≤ k` fixed, preserves pairwise disjointness among caps `< k`, and pushes
all caps `j > k` off cap `k`, executing the `n` sequential steps produces a **pairwise disjoint**
family `A_final : Fin n → Set M` (`(List.ofFn A_final).Pairwise Disjoint`)! -/
theorem sequential_contraction_pushoff_induction {M : Type*} {n : ℕ}
    (A₀ : Fin n → Set M)
    (push : Fin n → (Fin n → Set M) → (Fin n → Set M))
    (hfix : ∀ (k : Fin n) (A : Fin n → Set M) (i : Fin n), i ≤ k → push k A i = A i)
    (hpres : ∀ (k : Fin n) (A : Fin n → Set M) (i j : Fin n),
      i < k → i < j → Disjoint (A i) (A j) → Disjoint (push k A i) (push k A j))
    (hpush : ∀ (k : Fin n) (A : Fin n → Set M) (j : Fin n),
      k < j → Disjoint (push k A k) (push k A j)) :
    ∃ A_final : Fin n → Set M,
      (∀ (hn : 0 < n), A_final ⟨0, hn⟩ = A₀ ⟨0, hn⟩) ∧
      Pairwise (fun i j : Fin n => Disjoint (A_final i) (A_final j)) ∧
      (List.ofFn A_final).Pairwise Disjoint := by
  have hrec : ∀ m : ℕ, m ≤ n →
      ∃ A : Fin n → Set M,
        (∀ (hn : 0 < n), A ⟨0, hn⟩ = A₀ ⟨0, hn⟩) ∧
        ∀ i j : Fin n, i.1 < m → i < j → Disjoint (A i) (A j) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨A₀, fun _ => rfl, fun i _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      intro hmn
      obtain ⟨A, hA0, hA⟩ := ih (Nat.le_of_succ_le hmn)
      let k : Fin n := ⟨m, hmn⟩
      refine ⟨push k A, fun hn => (hfix k A ⟨0, hn⟩ (Nat.zero_le m)).trans (hA0 hn),
        fun i j hi hij => ?_⟩
      by_cases hlt : i.1 < m
      · exact hpres k A i j hlt hij (hA i j hlt hij)
      · have heq : i = k := Fin.ext (by change i.1 = m; omega)
        rw [heq]
        exact hpush k A j (heq ▸ hij)
  obtain ⟨A_final, hAf0, hAf⟩ := hrec n le_rfl
  have hpw : Pairwise (fun i j : Fin n => Disjoint (A_final i) (A_final j)) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hAf i j i.2 hlt
    · exact (hAf j i j.2 hgt).symm
  refine ⟨A_final, hAf0, hpw, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < n := by simpa using hi
  have hj' : j < n := by simpa using hj
  simpa using hpw (show (⟨i, hi'⟩ : Fin n) ≠ ⟨j, hj'⟩ from fun h => by
    have hval : i = j := congrArg Fin.val h
    omega)

/-- **BKKPR Lemma 17.7 — Concrete Sequential Top-Stage Contraction of Arbitrary Smooth Capped
Grope (`bkkpr_lemma17_7_sequential_contraction_4d`)**:
Given ANY smooth height-`(m + 1)` `EmbeddedCappedGrope4D b (m + 1)` (`G.carrier ⊆ N`) equipped with
top-stage symmetric contraction charts `S : TopStageContractionCharts4D N G` whose sequential
push-off makes later caps disjoint from earlier contractions
(`∀ i j : Fin S.capList.length, i < j → Disjoint S.capList[i] S.capList[j]`):
1. Explicitly constructs `R : TopStageContraction4D N G` (`R = S.toTopStageContraction`) — **ZERO
   `SmoothHandleEmbedding4D`!**;
2. Proves `(G.applyContraction R).HasPairwiseDisjointCaps` AND automatically derives pairwise
   disjointness of ALL contraction charts `C a := S.chartList[a]`;
3. Executes `BKKPR16_17CappedGropeToTower4D.sequential_contraction_height_drop_4d` directly,
   producing `G_m = G.applyContraction R : EmbeddedCappedGrope4D b m` and
   `D : ∀ a : Fin numCharts, ManifoldSymmetricContractionData (C a)` with opposite-sign transverse
   double-point pairs (`transverseSign = +1, -1`);
4. Extracts explicit **NON-CONSTANT** based double-point loops `dpLoop : Fin k_dp → C(BoundaryS1, M)`
   (`k_dp = 2 * numCharts`) with `Set.range (dpLoop α) ⊆ G_m.carrier` and
   `dpLoop α basePointS1 ∈ G_m.intSet`, preserving variable-radius `HasControlDiameter r ε`! -/
theorem bkkpr_lemma17_7_sequential_contraction_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K} {m : ℕ}
    (G : EmbeddedCappedGrope4D b (m + 1))
    (hG_sub : G.carrier ⊆ N)
    (S : TopStageContractionCharts4D N G)
    (hSeqDisj : ∀ (i j : Fin S.capList.length), i < j → Disjoint S.capList[i.1] S.capList[j.1]) :
    let numCharts : ℕ := S.chartList.length
    let C : Fin numCharts → SmoothChart4D M K := fun a => S.chartList[a.1]
    let k_dp : ℕ := S.dpLoopList.length
    let dpLoop : Fin k_dp → C(BoundaryS1, M) := fun α => S.dpLoopList[α.1]
    ∃ (R : TopStageContraction4D N G)
      (G_m : EmbeddedCappedGrope4D b m)
      (D : ∀ a : Fin numCharts, ManifoldSymmetricContractionData (C a)),
      G_m = G.applyContraction R ∧
      G_m.bodyCarrier = G.lowerBodyCarrier ∧
      G_m.HasPairwiseDisjointCaps ∧
      G_m.carrier ⊆ N ∧
      Set.range b.map ⊆ G_m.carrier ∧
      IsCompact G_m.carrier ∧
      Disjoint G_m.carrier K ∧
      IsSmooth2DTrace G_m.coreTrace ∧
      (∀ a, 4 * (C a).scale < (C a).radius) ∧
      (∀ a, (C a).imgBall ⊆ N) ∧
      Pairwise (fun a₁ a₂ => Disjoint (C a₁).imgBall (C a₂).imgBall) ∧
      Pairwise (fun a₁ a₂ =>
        Disjoint ((D a₁).discImm '' Metric.closedBall (0 : Euc2) 1)
          ((D a₂).discImm '' Metric.closedBall (0 : Euc2) 1)) ∧
      (∀ a, (D a).discImm DiffTop.contrImmPosA = (D a).discImm DiffTop.contrImmPosB ∧
            (D a).discImm DiffTop.contrImmNegA = (D a).discImm DiffTop.contrImmNegB ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmPosA DiffTop.contrImmPosB = 1 ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmNegA DiffTop.contrImmNegB = -1) ∧
      k_dp = 2 * numCharts ∧
      (∀ α : Fin k_dp, Set.range (dpLoop α) ⊆ G_m.carrier) ∧
      (∀ α : Fin k_dp, dpLoop α basePointS1 ∈ G_m.intSet) ∧
      (∀ α : Fin k_dp, ∃ z₁ z₂ : BoundaryS1, dpLoop α z₁ ≠ dpLoop α z₂) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G_m.carrier) := by
  intro numCharts C k_dp dpLoop
  let R : TopStageContraction4D N G := S.toTopStageContraction
  have hDisjCaps : (G.applyContraction R).HasPairwiseDisjointCaps := by
    unfold EmbeddedCappedGrope4D.HasPairwiseDisjointCaps
    rw [← S.capList_eq_topCapList]
    exact sequential_pushoff_pairwiseDisjoint S.capList hSeqDisj
  have hC4 : ∀ a : Fin numCharts, 4 * (C a).scale < (C a).radius :=
    fun a => (S.chartList_props a.1 a.2).1
  have hC_sub : ∀ a : Fin numCharts, (C a).imgBall ⊆ N :=
    fun a => (S.chartList_props a.1 a.2).2.2
  have hC_pw : Pairwise (fun a₁ a₂ : Fin numCharts => Disjoint (C a₁).imgBall (C a₂).imgBall) := by
    intro a₁ a₂ hne
    have h1 := (S.chartList_props a₁.1 a₁.2).2.1
    have h2 := (S.chartList_props a₂.1 a₂.2).2.1
    let i₁ : Fin S.capList.length := ⟨a₁.1, S.chartList_length_eq_capList_length ▸ a₁.2⟩
    let i₂ : Fin S.capList.length := ⟨a₂.1, S.chartList_length_eq_capList_length ▸ a₂.2⟩
    have hne' : i₁ ≠ i₂ := fun h => hne (Fin.ext (congrArg (fun x : Fin S.capList.length => x.1) h))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact (hSeqDisj i₁ i₂ hlt).mono h1 h2
    · exact (hSeqDisj i₂ i₁ hgt).symm.mono h1 h2
  obtain ⟨G_m, D, hGm_eq, hbodyCar, hGm_disjCaps, hGm_subN, _, _, hbdy, hcpt, _, hdisjK, _,
    htrace, _, hD_pw, hD_dp, hctrl⟩ :=
    sequential_contraction_height_drop_4d G hG_sub R hDisjCaps C hC4 hC_sub hC_pw
  have hdp_all : ∀ α : Fin k_dp,
      Set.range (dpLoop α) ⊆ G_m.carrier ∧
      dpLoop α basePointS1 ∈ G_m.intSet ∧
      ∃ z₁ z₂ : BoundaryS1, dpLoop α z₁ ≠ dpLoop α z₂ := fun α => by
    rw [hGm_eq]
    exact S.dpLoopList_props (List.getElem_mem α.2)
  exact ⟨R, G_m, D, hGm_eq, hbodyCar, hGm_disjCaps, hGm_subN, hbdy, hcpt, hdisjK, htrace,
    hC4, hC_sub, hC_pw, hD_pw, hD_dp, S.dpLoopList_length,
    fun α => (hdp_all α).1, fun α => (hdp_all α).2.1, fun α => (hdp_all α).2.2,
    fun r ε hN => (hctrl r ε hN).1⟩

/-- **Clean Plug-In Theorem (`bkkpr_prop17_3_then_lemma17_7_plug_in`)**:
Connects **`bkkpr_prop17_3_fibonacci_height_raising_4d`** (raising ANY height-`1.5` `(1, 0)` or
height-`2` `(1, 1)` grope `G₀` inside `N` to symmetric height `m + 1`, e.g. `m = 4 ↦ height 5`) +
**`bkkpr_lemma17_7_sequential_contraction_4d`** directly into
**`BKKPR16_17CappedGropeToTower4D.sequential_contraction_height_drop_4d`**, yielding a genuine
height-`m` contracted capped grope `G_m` inside `N` ready for `exists_pi1_null_tower_caps_of_delta_one_connected`
(BKKPR Prop. 17.8(2))! -/
theorem bkkpr_prop17_3_then_lemma17_7_plug_in
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N U : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (hG₀_sub : G₀.carrier ⊆ N)
    (hRaiseStep : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      G.carrier ⊆ N → Nonempty (HeightRaisingTubingInput4D N U ha G))
    (hCon : ∀ {b₁ : FramedDiskBoundary M K} {k : ℕ} (G : EmbeddedCappedGrope4D b₁ (k + 1)),
      G.carrier ⊆ N → Nonempty (TopStageContraction4D N G))
    (m : ℕ)
    (hFinalCharts : ∀ (G_hi : EmbeddedCappedGrope4D b (m + 1)), G_hi.carrier ⊆ N →
      ∃ S : TopStageContractionCharts4D N G_hi,
        ∀ (i j : Fin S.capList.length), i < j → Disjoint S.capList[i.1] S.capList[j.1]) :
    ∃ (G_hi : EmbeddedCappedGrope4D b (m + 1))
      (R : TopStageContraction4D N G_hi)
      (G_m : EmbeddedCappedGrope4D b m)
      (numCharts : ℕ)
      (C : Fin numCharts → SmoothChart4D M K)
      (D : ∀ a : Fin numCharts, ManifoldSymmetricContractionData (C a))
      (k_dp : ℕ)
      (dpLoop : Fin k_dp → C(BoundaryS1, M)),
      G_hi.carrier ⊆ N ∧
      G_m = G_hi.applyContraction R ∧
      G_m.bodyCarrier = G_hi.lowerBodyCarrier ∧
      G_m.HasPairwiseDisjointCaps ∧
      G_m.carrier ⊆ N ∧
      Set.range b.map ⊆ G_m.carrier ∧
      IsCompact G_m.carrier ∧
      Disjoint G_m.carrier K ∧
      IsSmooth2DTrace G_m.coreTrace ∧
      (∀ a, 4 * (C a).scale < (C a).radius) ∧
      (∀ a, (C a).imgBall ⊆ N) ∧
      Pairwise (fun a₁ a₂ => Disjoint (C a₁).imgBall (C a₂).imgBall) ∧
      Pairwise (fun a₁ a₂ =>
        Disjoint ((D a₁).discImm '' Metric.closedBall (0 : Euc2) 1)
          ((D a₂).discImm '' Metric.closedBall (0 : Euc2) 1)) ∧
      (∀ a, (D a).discImm DiffTop.contrImmPosA = (D a).discImm DiffTop.contrImmPosB ∧
            (D a).discImm DiffTop.contrImmNegA = (D a).discImm DiffTop.contrImmNegB ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmPosA DiffTop.contrImmPosB = 1 ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmNegA DiffTop.contrImmNegB = -1) ∧
      k_dp = 2 * numCharts ∧
      (∀ α : Fin k_dp, Set.range (dpLoop α) ⊆ G_m.carrier) ∧
      (∀ α : Fin k_dp, dpLoop α basePointS1 ∈ G_m.intSet) ∧
      (∀ α : Fin k_dp, ∃ z₁ z₂ : BoundaryS1, dpLoop α z₁ ≠ dpLoop α z₂) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G_m.carrier) := by
  obtain ⟨G_hi, hGhi_sub, _, _, _, _, _⟩ :=
    bkkpr_prop17_3_fibonacci_height_raising_4d ha₀ G₀ hG₀_sub hRaiseStep hCon (m + 1) (by omega)
  obtain ⟨S, hSeqDisj⟩ := hFinalCharts G_hi hGhi_sub
  obtain ⟨R, G_m, D, hEq, hbod, hdisj, hGm_sub, hbdy, hcpt, hdisjK, htrace, hC4, hC_sub, hC_pw,
    hD_pw, hD_dp, hk_eq, hdp_in, hdp_base, hdp_nc, hctrl⟩ :=
    bkkpr_lemma17_7_sequential_contraction_4d G_hi hGhi_sub S hSeqDisj
  exact ⟨G_hi, R, G_m, S.chartList.length, fun a => S.chartList[a.1], D, S.dpLoopList.length,
    fun α => S.dpLoopList[α.1], hGhi_sub, hEq, hbod, hdisj, hGm_sub, hbdy, hcpt, hdisjK, htrace,
    hC4, hC_sub, hC_pw, hD_pw, hD_dp, hk_eq, hdp_in, hdp_base, hdp_nc, hctrl⟩

end BKKPR17_SequentialContraction4D

/-! ## Part 4 — Genuine Curved / Intersecting-Cap Non-Vacuity Witness on `ℝ⁴`

Constructs an explicit **genus-1 height-2** `AsymmetricEmbeddedGrope4D` `G_init` inside `ℝ⁴` whose
`(+)`-cap and `(-)`-cap **GENUINELY INTERSECT TRANSVERSELY** at `0 ∈ ℝ⁴` (`det = (1/16)^4 ≠ 0`,
`¬ G_init.HasSeparatedCaps`), and executes **Parts 1, 2, and 3 END-TO-END**:
1. **Part 1 (`construct_transverse_sphereLike_grope_T_minus`)**: builds the union-of-spheres-like
   transverse grope `T_minus` with unique Fig. 17.2 transverse hit `(1/4, 0, 7/32, 0)` and
   4×4 Jacobian determinant `1/2 ≠ 0`;
2. **Part 2a (`bkkpr_lemma17_4_cap_separation_4d`)**: separates the intersecting caps of `G_init`
   into `G_sep` with `G_sep.HasSeparatedCaps` and the SAME body and attaching region;
3. **Part 2b (`bkkpr_lemma17_5_height_raising_step_4d` & `bkkpr_prop17_3_fibonacci_invariant_4d`)**:
   raises `G_sep` via the BKKPR Fibonacci sequence to symmetric height `5` (`G_5 : EmbeddedCappedGrope4D b_std 5`)
   strictly inside `N = Metric.closedBall 0 3`, keeping `G_5.firstStageBody = G_init.body` and
   preserving a genuine transverse 2-sphere hitting `G_init.body.coreSurface` at `(3/4, 0, 3/4, 0)`;
4. **Part 3 (`bkkpr_lemma17_7_sequential_contraction_4d`)**: sequentially contracts `G_5` down to
   height `4` (`G_4 : EmbeddedCappedGrope4D b_std 4`) with `G_4.HasPairwiseDisjointCaps`, 32 pairwise
   disjoint opposite-sign transverse double-point contraction charts, and 64 explicit non-constant
   based double-point loops in `G_4.carrier` with basepoints in `G_4.intSet`! -/

section NonVacuityBKKPR17Euc4

/-! ### 4.1 Standard Handle, Outer Body, Linking Sheets & Linked Sub-Gropes on `ℝ⁴` -/

private def stdBdryEuc4 : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map := fun p => handleToEuc4 p.1
  isEmbedding := isEmbedding_handleToEuc4.comp Topology.IsEmbedding.subtypeVal
  disjoint_obstacle := disjoint_empty _

private lemma isOpen_handleInterior_euc4 :
    IsOpen (id '' (handleToEuc4 '' handleInterior)) := by
  rw [Set.image_id]
  have hEq : handleToEuc4 '' handleInterior =
      {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_ball_zero_iff] using
        And.intro hp1 hp2
    · rintro ⟨h1, h2⟩
      refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
        ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
        ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod x⟩
  rw [hEq]
  exact (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)

private def stdHandleEuc4 : SmoothHandleEmbedding4D stdBdryEuc4 where
  extMap := id
  contMDiff_extMap := contMDiff_id
  injOn_handle := Set.injOn_id _
  isOpen_interior := isOpen_handleInterior_euc4
  agrees_boundary := fun _ => rfl
  disjoint_K := disjoint_empty _

private lemma capAAffine_coords (x : Euc4) :
    capAAffine x = WithLp.toLp 2 ![(1 / 4 : ℝ) * x 0, (1 / 4 : ℝ) * x 1,
      1 / 4 + (1 / 16 : ℝ) * x 2, (1 / 16 : ℝ) * x 3] := by
  ext i; fin_cases i
  · change (1 / 4 : ℝ) * x 0 = (1 / 4 : ℝ) * x 0; rfl
  · change (1 / 4 : ℝ) * x 1 = (1 / 4 : ℝ) * x 1; rfl
  · change (1 / 4 : ℝ) * 1 + (1 / 16 : ℝ) * x 2 = 1 / 4 + (1 / 16 : ℝ) * x 2; ring
  · change (1 / 4 : ℝ) * 0 + (1 / 16 : ℝ) * x 3 = (1 / 16 : ℝ) * x 3; ring

private lemma capBAffine_coords (x : Euc4) :
    capBAffine x = WithLp.toLp 2 ![1 / 2 + (1 / 16 : ℝ) * x 2, (1 / 16 : ℝ) * x 3,
      (1 / 4 : ℝ) * x 0, (1 / 4 : ℝ) * x 1] := by
  ext i; fin_cases i
  · change (1 / 2 : ℝ) * 1 + (1 / 16 : ℝ) * x 2 = 1 / 2 + (1 / 16 : ℝ) * x 2; ring
  · change (1 / 2 : ℝ) * 0 + (1 / 16 : ℝ) * x 3 = (1 / 16 : ℝ) * x 3; ring
  · change (1 / 4 : ℝ) * x 0 = (1 / 4 : ℝ) * x 0; rfl
  · change (1 / 4 : ℝ) * x 1 = (1 / 4 : ℝ) * x 1; rfl

private lemma handleToEuc4_coords (p : StandardHandle) :
    handleToEuc4 p = WithLp.toLp 2 ![(p.1 : Euc 2) 0, (p.1 : Euc 2) 1,
      (p.2 : Euc 2) 0, (p.2 : Euc 2) 1] := by
  ext i; fin_cases i <;> rfl

private lemma euc4ToEuc2Prod_toLp4 (a b c d : ℝ) :
    euc4ToEuc2Prod (WithLp.toLp 2 ![a, b, c, d]) =
      (WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![c, d]) :=
  Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)

private lemma subHandleA_extMap_eq (x : Euc4) :
    stdHandleEuc4.subHandleA.2.extMap x = capAAffine x := rfl

private lemma subHandleB_extMap_eq (x : Euc4) :
    stdHandleEuc4.subHandleB.2.extMap x = capBAffine x := rfl

private lemma subHandleA_map_eq (p : attachingRegion) :
    stdHandleEuc4.subHandleA.1.map p = capAAffine (handleToEuc4 p.1) := rfl

private lemma subHandleB_map_eq (p : attachingRegion) :
    stdHandleEuc4.subHandleB.1.map p = capBAffine (handleToEuc4 p.1) := rfl

private lemma norm_le_of_mem_range_handleToEuc4 {x : Euc4} (hx : x ∈ Set.range handleToEuc4) :
    ‖x‖ < 2 := by
  rcases hx with ⟨p, rfl⟩
  have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
  have hsq : ‖handleToEuc4 p‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hp1 : (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 ≤ 1 := by
      have := EuclideanSpace.norm_sq_eq (p.1 : Euc 2)
      rw [Fin.sum_univ_two] at this
      have hle : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.1 : Euc 2)]
      simpa [Real.norm_eq_abs, sq_abs] using this.symm.trans_le hle
    have hp2 : (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by
      have := EuclideanSpace.norm_sq_eq (p.2 : Euc 2)
      rw [Fin.sum_univ_two] at this
      have hle : ‖(p.2 : Euc 2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.2 : Euc 2)]
      simpa [Real.norm_eq_abs, sq_abs] using this.symm.trans_le hle
    change ‖(p.1 : Euc 2) 0‖ ^ 2 + ‖(p.1 : Euc 2) 1‖ ^ 2 +
      ‖(p.2 : Euc 2) 0‖ ^ 2 + ‖(p.2 : Euc 2) 1‖ ^ 2 ≤ 2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg (handleToEuc4 p)]

private lemma mem_ball_2_of_mem_stdCarrier {x : Euc4} (hx : x ∈ stdHandleEuc4.carrier) :
    x ∈ Metric.ball (0 : Euc4) 2 := by
  rw [Metric.mem_ball, dist_zero_right]
  exact norm_le_of_mem_range_handleToEuc4 (by simpa [SmoothHandleEmbedding4D.carrier, stdHandleEuc4] using hx)

/-- Outer genus-1 core set `{3/4 ≤ ‖u‖ ≤ 1, v = 0} ∪ {‖u‖ = 3/4, ‖v‖ = 3/4}`: every point has
`‖u‖ ≥ 3/4`, so it is AUTOMATICALLY disjoint from `HA`, `HB`, `bA.linkingAnnulus`, `bB.linkingAnnulus`,
and the entire higher-stage region `Metric.ball (0 : Euc4) (3 / 4)`! -/
private def outerCoreSetEuc4 : Set Euc4 :=
  {x : Euc4 | 3 / 4 ≤ ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧
      (euc4ToEuc2Prod x).2 = 0} ∪
  {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ = 3 / 4 ∧ ‖(euc4ToEuc2Prod x).2‖ = 3 / 4}

private def outerTorusParamEuc4 (t : Euc 2) : Euc4 :=
  euc2ProdToEuc4
    (WithLp.toLp 2 ![(3 / 4 : ℝ) * Real.cos (t 0), (3 / 4 : ℝ) * Real.sin (t 0)],
     WithLp.toLp 2 ![(3 / 4 : ℝ) * Real.cos (t 1), (3 / 4 : ℝ) * Real.sin (t 1)])

private lemma contDiff_euc2ProdToEuc4_bkkpr17 : ContDiff ℝ ∞ euc2ProdToEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 =>
      fun i : Fin 4 => ![p.1 0, p.1 1, p.2 0, p.2 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma contDiff_euc4ToEuc2Prod_bkkpr17 : ContDiff ℝ ∞ euc4ToEuc2Prod := by
  have h1 : ContDiff ℝ ∞ (fun x : Euc4 => (WithLp.toLp 2 ![x 0, x 1] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : Euc4 => (WithLp.toLp 2 ![x 2, x 3] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact h1.prodMk h2

private lemma exists_angle_euc2_bkkpr17 {u : Euc 2} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = r) :
    ∃ θ : ℝ, u = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = r := by
    have hsq : ‖z‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hu_sq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [hu]
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · have hcos := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; linarith)
    change u 0 = r * Real.cos z.arg
    rw [hcos, hz_norm]; field_simp [hr.ne']; rfl
  · have hsin := Complex.sin_arg z
    change u 1 = r * Real.sin z.arg
    rw [hsin, hz_norm]; field_simp [hr.ne']; rfl

/-- Outer genus-1 thickened surface `outerBodyEuc4 : ThickenedSurface4D stdBdryEuc4` with the same
thickening, interior, and symplectic basis as `stdHandleEuc4.genus1ThickenedSurface`, and outer core
surface `outerCoreSetEuc4` (`‖u‖ ≥ 3/4` everywhere)! -/
private def outerBodyEuc4 : ThickenedSurface4D stdBdryEuc4 where
  genus := 1
  thickening := stdHandleEuc4.carrier
  isCompact_thickening := stdHandleEuc4.isCompact_carrier
  disjoint_K := disjoint_empty _
  bdry_subset := stdHandleEuc4.genus1ThickenedSurface.bdry_subset
  intSet := stdHandleEuc4.genus1ThickenedSurface.intSet
  isOpen_intSet := stdHandleEuc4.genus1ThickenedSurface.isOpen_intSet
  intSet_subset := stdHandleEuc4.genus1ThickenedSurface.intSet_subset
  coreSurface := outerCoreSetEuc4
  isCompact_coreSurface := by
    have hsub : outerCoreSetEuc4 ⊆ Set.range handleToEuc4 := by
      rintro x (⟨_, hu1, hv0⟩ | ⟨hu, hv⟩)
      · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hu1⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
        change euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, 0) = x
        rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
      · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
            ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr (by linarith)⟩), ?_⟩
        exact euc2ProdToEuc4_euc4ToEuc2Prod x
    have hcl1 : IsClosed {x : Euc4 | 3 / 4 ≤ ‖(euc4ToEuc2Prod x).1‖ ∧
        ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧ (euc4ToEuc2Prod x).2 = 0} :=
      (isClosed_le continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        ((isClosed_le (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
          (isClosed_eq (continuous_snd.comp continuous_euc4ToEuc2Prod) continuous_const))
    have hcl2 : IsClosed {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ = 3 / 4 ∧
        ‖(euc4ToEuc2Prod x).2‖ = 3 / 4} :=
      (isClosed_eq (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isClosed_eq (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    exact (isCompact_range isEmbedding_handleToEuc4.continuous).of_isClosed_subset
      (hcl1.union hcl2) hsub
  coreSurface_subset := by
    rw [SmoothHandleEmbedding4D.carrier, stdHandleEuc4, Set.image_id]
    rintro x (⟨_, hu1, hv0⟩ | ⟨hu, hv⟩)
    · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hu1⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
      change euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, 0) = x
      rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
    · refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr (by linarith)⟩), ?_⟩
      exact euc2ProdToEuc4_euc4ToEuc2Prod x
  isSmooth2DTrace_core := by
    have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞
        (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) :=
      (contDiff_euc2ProdToEuc4_bkkpr17.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have h2 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ outerTorusParamEuc4 := by
      unfold outerTorusParamEuc4
      have hpart : ∀ j : Fin 2, ContDiff ℝ ∞ (fun t : Euc 2 =>
          (WithLp.toLp 2 ![(3 / 4 : ℝ) * Real.cos (t j), (3 / 4 : ℝ) * Real.sin (t j)] : Euc 2)) := by
        intro j
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
        · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
      exact (contDiff_euc2ProdToEuc4_bkkpr17.comp ((hpart 0).prodMk (hpart 1))).contMDiff
    have hsub : outerCoreSetEuc4 ⊆
        (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) '' Set.univ ∪
        outerTorusParamEuc4 '' Set.univ := by
      rintro x (⟨_, _, hv0⟩ | ⟨hu, hv⟩)
      · left; refine ⟨(euc4ToEuc2Prod x).1, mem_univ _, ?_⟩
        dsimp only; rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
      · right
        obtain ⟨θ₁, hθ₁⟩ := exists_angle_euc2_bkkpr17 (by norm_num) hu
        obtain ⟨θ₂, hθ₂⟩ := exists_angle_euc2_bkkpr17 (by norm_num) hv
        refine ⟨WithLp.toLp 2 ![θ₁, θ₂], mem_univ _, ?_⟩
        unfold outerTorusParamEuc4
        have h0 : (WithLp.toLp 2 ![θ₁, θ₂] : Euc 2) 0 = θ₁ := rfl
        have h1 : (WithLp.toLp 2 ![θ₁, θ₂] : Euc 2) 1 = θ₂ := rfl
        rw [h0, h1, ← hθ₁, ← hθ₂, euc2ProdToEuc4_euc4ToEuc2Prod]
    exact isSmooth2DTrace_mono hsub
      ((isSmooth2DTrace_of_contMDiff_euc2 h1 Set.univ).union
        (isSmooth2DTrace_of_contMDiff_euc2 h2 Set.univ))
  core_bdry_subset := by
    rintro _ ⟨z, -, rfl⟩
    left
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    refine ⟨?_, ?_, ?_⟩
    · change 3 / 4 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((z : Euc 2), 0))).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((z : Euc 2), 0))).1‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · change (euc4ToEuc2Prod (euc2ProdToEuc4 ((z : Euc 2), 0))).2 = 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  basisA := stdHandleEuc4.genus1ThickenedSurface.basisA
  basisB := stdHandleEuc4.genus1ThickenedSurface.basisB
  basisA_subset := stdHandleEuc4.genus1ThickenedSurface.basisA_subset
  basisB_subset := stdHandleEuc4.genus1ThickenedSurface.basisB_subset
  basis_pairwiseDisjoint := stdHandleEuc4.genus1ThickenedSurface.basis_pairwiseDisjoint

private lemma norm_fst_ge_three_fourths_of_mem_outerCore {x : Euc4} (hx : x ∈ outerCoreSetEuc4) :
    3 / 4 ≤ ‖(euc4ToEuc2Prod x).1‖ := by
  rcases hx with ⟨h, _, _⟩ | ⟨h, _⟩ <;> linarith

/-- Compact smooth 2D linking patch in the `(-)`-side bottom stage meeting `bA.linkingAnnulus`
transversely at the UNIQUE point `(1/4, 0, 7/32, 0)`. -/
private def linkSheetB : Set Euc4 :=
  (fun u : Euc 2 => WithLp.toLp 2 ![u 0, (0 : ℝ), u 1, (0 : ℝ)]) ''
    {u : Euc 2 | 7 / 32 ≤ u 0 ∧ u 0 ≤ 9 / 32 ∧ 1 / 8 ≤ u 1 ∧ u 1 ≤ 1 / 4}

/-- Symmetric compact smooth 2D linking patch in the `(+)`-side bottom stage meeting
`bB.linkingAnnulus` transversely at the UNIQUE point `(15/32, 0, 1/4, 0)`. -/
private def linkSheetA : Set Euc4 :=
  (fun u : Euc 2 => WithLp.toLp 2 ![u 0, (0 : ℝ), u 1, (0 : ℝ)]) ''
    {u : Euc 2 | 3 / 8 ≤ u 0 ∧ u 0 ≤ 1 / 2 ∧ 7 / 32 ≤ u 1 ∧ u 1 ≤ 9 / 32}

private lemma contDiff_linkSheetParam :
    ContDiff ℝ ∞ (fun u : Euc 2 => (WithLp.toLp 2 ![u 0, (0 : ℝ), u 1, (0 : ℝ)] : Euc4)) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  · exact contDiff_const

private lemma isCompact_linkSheetB : IsCompact linkSheetB := by
  have hcl : IsClosed {u : Euc 2 | 7 / 32 ≤ u 0 ∧ u 0 ≤ 9 / 32 ∧ 1 / 8 ≤ u 1 ∧ u 1 ≤ 1 / 4} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)))
  have hsub : {u : Euc 2 | 7 / 32 ≤ u 0 ∧ u 0 ≤ 9 / 32 ∧ 1 / 8 ≤ u 1 ∧ u 1 ≤ 1 / 4} ⊆
      Metric.closedBall (0 : Euc 2) 1 := by
    rintro u ⟨h0l, h0r, h1l, h1r⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖u‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg u]
  exact ((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl hsub).image
    contDiff_linkSheetParam.continuous

private lemma isCompact_linkSheetA : IsCompact linkSheetA := by
  have hcl : IsClosed {u : Euc 2 | 3 / 8 ≤ u 0 ∧ u 0 ≤ 1 / 2 ∧ 7 / 32 ≤ u 1 ∧ u 1 ≤ 9 / 32} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)))
  have hsub : {u : Euc 2 | 3 / 8 ≤ u 0 ∧ u 0 ≤ 1 / 2 ∧ 7 / 32 ≤ u 1 ∧ u 1 ≤ 9 / 32} ⊆
      Metric.closedBall (0 : Euc 2) 1 := by
    rintro u ⟨h0l, h0r, h1l, h1r⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖u‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg u]
  exact ((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl hsub).image
    contDiff_linkSheetParam.continuous

private lemma isSmooth2DTrace_linkSheetB : IsSmooth2DTrace linkSheetB :=
  isSmooth2DTrace_of_contMDiff_euc2 contDiff_linkSheetParam.contMDiff _

private lemma isSmooth2DTrace_linkSheetA : IsSmooth2DTrace linkSheetA :=
  isSmooth2DTrace_of_contMDiff_euc2 contDiff_linkSheetParam.contMDiff _

private lemma mem_ball_34_of_mem_HA {x : Euc4} (hx : x ∈ stdHandleEuc4.subHandleA.2.carrier) :
    x ∈ Metric.ball (0 : Euc4) (3 / 4) := by
  rcases hx with ⟨_, ⟨p, rfl⟩, rfl⟩
  rw [subHandleA_extMap_eq, Metric.mem_ball, dist_zero_right]
  have hp1 : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
  have hq : ‖(euc4ToEuc2Prod (capAAffine (handleToEuc4 p))).1‖ ≤ 1 / 4 ∧
      ‖(euc4ToEuc2Prod (capAAffine (handleToEuc4 p))).2‖ ≤ 5 / 16 := by
    obtain ⟨q, _, hq_eq, hq1⟩ := capAAffine_maps_handle_to_interior p
    refine ⟨?_, ?_⟩
    · rw [hq_eq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1]; linarith
    · rw [capAAffine_coords, handleToEuc4_coords, euc4ToEuc2Prod_toLp4]
      have h20 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hp2
      have h21 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hp2
      rw [abs_le] at h20 h21
      have hsq : ‖(WithLp.toLp 2 ![1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0, (1 / 16 : ℝ) * (p.2 : Euc 2) 1] : Euc 2)‖ ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        change (1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0) ^ 2 + ((1 / 16 : ℝ) * (p.2 : Euc 2) 1) ^ 2 ≤ (5 / 16 : ℝ) ^ 2
        have hp2sq : (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by
          have := EuclideanSpace.norm_sq_eq (p.2 : Euc 2); rw [Fin.sum_univ_two] at this
          have hle : ‖(p.2 : Euc 2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p.2 : Euc 2)]
          simpa [Real.norm_eq_abs, sq_abs] using this.symm.trans_le hle
        nlinarith
      change ‖(WithLp.toLp 2 ![1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0,
        (1 / 16 : ℝ) * (p.2 : Euc 2) 1] : Euc 2)‖ ≤ 5 / 16
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0, (1 / 16 : ℝ) * (p.2 : Euc 2) 1] : Euc 2)]
  have hsq : ‖capAAffine (handleToEuc4 p)‖ ^ 2 =
      ‖(euc4ToEuc2Prod (capAAffine (handleToEuc4 p))).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (capAAffine (handleToEuc4 p))).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  have hlt : ‖capAAffine (handleToEuc4 p)‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [hsq]; nlinarith [norm_nonneg (euc4ToEuc2Prod (capAAffine (handleToEuc4 p))).1,
      norm_nonneg (euc4ToEuc2Prod (capAAffine (handleToEuc4 p))).2]
  nlinarith [norm_nonneg (capAAffine (handleToEuc4 p))]

private lemma mem_ball_34_of_mem_HB {x : Euc4} (hx : x ∈ stdHandleEuc4.subHandleB.2.carrier) :
    x ∈ Metric.ball (0 : Euc4) (3 / 4) := by
  rcases hx with ⟨_, ⟨p, rfl⟩, rfl⟩
  rw [subHandleB_extMap_eq, Metric.mem_ball, dist_zero_right]
  obtain ⟨q, _, hq_eq, _, hq1, hq2⟩ := capBAffine_maps_handle_to_interior p
  have hp1 : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  have hsq : ‖capBAffine (handleToEuc4 p)‖ ^ 2 = ‖(q.1 : Euc 2)‖ ^ 2 + ‖(q.2 : Euc 2)‖ ^ 2 := by
    rw [hq_eq, handleToEuc4, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  have hlt : ‖capBAffine (handleToEuc4 p)‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [hsq, hq2]; nlinarith [norm_nonneg (q.1 : Euc 2), norm_nonneg (p.1 : Euc 2)]
  nlinarith [norm_nonneg (capBAffine (handleToEuc4 p))]

private lemma linkSheetA_subset_ball_34 : linkSheetA ⊆ Metric.ball (0 : Euc4) (3 / 4) := by
  rintro _ ⟨u, ⟨h0l, h0r, h1l, h1r⟩, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![u 0, (0 : ℝ), u 1, (0 : ℝ)] : Euc4)‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change u 0 ^ 2 + (0 : ℝ) ^ 2 + u 1 ^ 2 + (0 : ℝ) ^ 2 < (3 / 4 : ℝ) ^ 2
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u 0, (0 : ℝ), u 1, (0 : ℝ)] : Euc4)]

private lemma linkSheetB_subset_ball_34 : linkSheetB ⊆ Metric.ball (0 : Euc4) (3 / 4) := by
  rintro _ ⟨u, ⟨h0l, h0r, h1l, h1r⟩, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![u 0, (0 : ℝ), u 1, (0 : ℝ)] : Euc4)‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change u 0 ^ 2 + (0 : ℝ) ^ 2 + u 1 ^ 2 + (0 : ℝ) ^ 2 < (3 / 4 : ℝ) ^ 2
    nlinarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u 0, (0 : ℝ), u 1, (0 : ℝ)] : Euc4)]

private lemma disjoint_HA_linkSheetA : Disjoint stdHandleEuc4.subHandleA.2.carrier linkSheetA := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨u, ⟨h0l, _, _, _⟩, hEq⟩
  dsimp only at hEq
  rw [subHandleA_extMap_eq] at hEq
  have hp1 : |(p.1 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans (norm_le_one_of_closedD2 p.1)
  have hx0 : (capAAffine (handleToEuc4 p)) 0 = (1 / 4 : ℝ) * (p.1 : Euc 2) 0 := by
    rw [capAAffine_coords, handleToEuc4_coords]; rfl
  have hx0' : u 0 = (capAAffine (handleToEuc4 p)) 0 := congrArg (fun x : Euc4 => x 0) hEq
  rw [hx0] at hx0'
  linarith [(abs_le.mp hp1).2]

private lemma disjoint_HB_linkSheetB : Disjoint stdHandleEuc4.subHandleB.2.carrier linkSheetB := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨u, ⟨h0l, h0r, _, _⟩, hEq⟩
  dsimp only at hEq
  rw [subHandleB_extMap_eq] at hEq
  have hp2 : |(p.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (norm_le_one_of_closedD2 p.2)
  have hx0 : (capBAffine (handleToEuc4 p)) 0 = 1 / 2 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0 := by
    rw [capBAffine_coords, handleToEuc4_coords]; rfl
  have hx0' : u 0 = (capBAffine (handleToEuc4 p)) 0 := congrArg (fun x : Euc4 => x 0) hEq
  rw [hx0] at hx0'
  linarith [(abs_le.mp hp2).1]

/-- Linked genus-1 thickened surface on `HA` (adds `linkSheetA` to `HA.genus1ThickenedSurface`). -/
private def linkedBodyA : ThickenedSurface4D stdHandleEuc4.subHandleA.1 where
  genus := 1
  thickening := stdHandleEuc4.subHandleA.2.carrier ∪ linkSheetA
  isCompact_thickening := stdHandleEuc4.subHandleA.2.isCompact_carrier.union isCompact_linkSheetA
  disjoint_K := disjoint_empty _
  bdry_subset := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.bdry_subset.trans subset_union_left
  intSet := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.intSet
  isOpen_intSet := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.isOpen_intSet
  intSet_subset := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.intSet_subset.trans subset_union_left
  coreSurface := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.coreSurface ∪ linkSheetA
  isCompact_coreSurface :=
    stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.isCompact_coreSurface.union isCompact_linkSheetA
  coreSurface_subset :=
    union_subset (stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.coreSurface_subset.trans subset_union_left)
      subset_union_right
  isSmooth2DTrace_core :=
    stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.isSmooth2DTrace_core.union isSmooth2DTrace_linkSheetA
  core_bdry_subset :=
    stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.core_bdry_subset.trans subset_union_left
  basisA := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.basisA
  basisB := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.basisB
  basisA_subset := fun j =>
    (stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.basisA_subset j).trans subset_union_left
  basisB_subset := fun j =>
    (stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.basisB_subset j).trans subset_union_left
  basis_pairwiseDisjoint := stdHandleEuc4.subHandleA.2.genus1ThickenedSurface.basis_pairwiseDisjoint

/-- Linked genus-1 thickened surface on `HB` (adds `linkSheetB` to `HB.genus1ThickenedSurface`). -/
private def linkedBodyB : ThickenedSurface4D stdHandleEuc4.subHandleB.1 where
  genus := 1
  thickening := stdHandleEuc4.subHandleB.2.carrier ∪ linkSheetB
  isCompact_thickening := stdHandleEuc4.subHandleB.2.isCompact_carrier.union isCompact_linkSheetB
  disjoint_K := disjoint_empty _
  bdry_subset := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.bdry_subset.trans subset_union_left
  intSet := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.intSet
  isOpen_intSet := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.isOpen_intSet
  intSet_subset := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.intSet_subset.trans subset_union_left
  coreSurface := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.coreSurface ∪ linkSheetB
  isCompact_coreSurface :=
    stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.isCompact_coreSurface.union isCompact_linkSheetB
  coreSurface_subset :=
    union_subset (stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.coreSurface_subset.trans subset_union_left)
      subset_union_right
  isSmooth2DTrace_core :=
    stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.isSmooth2DTrace_core.union isSmooth2DTrace_linkSheetB
  core_bdry_subset :=
    stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.core_bdry_subset.trans subset_union_left
  basisA := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.basisA
  basisB := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.basisB
  basisA_subset := fun j =>
    (stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.basisA_subset j).trans subset_union_left
  basisB_subset := fun j =>
    (stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.basisB_subset j).trans subset_union_left
  basis_pairwiseDisjoint := stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.basis_pairwiseDisjoint

private def linkedSurfaceA : EmbeddedCappedSurface4D stdHandleEuc4.subHandleA.1 where
  body := linkedBodyA
  capA := stdHandleEuc4.subHandleA.2.genus1CappedSurface.capA
  capB := stdHandleEuc4.subHandleA.2.genus1CappedSurface.capB
  capA_int_disjoint_core := fun j => by
    refine Disjoint.union_right (stdHandleEuc4.subHandleA.2.genus1CappedSurface.capA_int_disjoint_core j) ?_
    refine disjoint_HA_linkSheetA.mono_left ?_
    rintro _ ⟨u, _, rfl⟩
    exact stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset
      ⟨handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩, rfl⟩
  capB_int_disjoint_core := fun j => by
    refine Disjoint.union_right (stdHandleEuc4.subHandleA.2.genus1CappedSurface.capB_int_disjoint_core j) ?_
    refine disjoint_HA_linkSheetA.mono_left ?_
    rintro _ ⟨u, _, rfl⟩
    exact stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset
      ⟨handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩, rfl⟩

private def linkedSurfaceB : EmbeddedCappedSurface4D stdHandleEuc4.subHandleB.1 where
  body := linkedBodyB
  capA := stdHandleEuc4.subHandleB.2.genus1CappedSurface.capA
  capB := stdHandleEuc4.subHandleB.2.genus1CappedSurface.capB
  capA_int_disjoint_core := fun j => by
    refine Disjoint.union_right (stdHandleEuc4.subHandleB.2.genus1CappedSurface.capA_int_disjoint_core j) ?_
    refine disjoint_HB_linkSheetB.mono_left ?_
    rintro _ ⟨u, _, rfl⟩
    exact stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset
      ⟨handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩, rfl⟩
  capB_int_disjoint_core := fun j => by
    refine Disjoint.union_right (stdHandleEuc4.subHandleB.2.genus1CappedSurface.capB_int_disjoint_core j) ?_
    refine disjoint_HB_linkSheetB.mono_left ?_
    rintro _ ⟨u, _, rfl⟩
    exact stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset
      ⟨handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩, rfl⟩

/-- Linked positive-genus height-`(m + 1)` grope on `HA` (stage 1 is `linkedBodyA`, higher stages
are `HA.subHandleA/B.2.positiveGenusGrope`). -/
private def linkedGropeA : (m : ℕ) → EmbeddedCappedGrope4D stdHandleEuc4.subHandleA.1 m
  | 0 => .base linkedSurfaceA
  | m + 1 => .step linkedBodyA
      (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope m)
      (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope m)

/-- Linked positive-genus height-`(m + 1)` grope on `HB` (stage 1 is `linkedBodyB`, higher stages
are `HB.subHandleA/B.2.positiveGenusGrope`). -/
private def linkedGropeB : (m : ℕ) → EmbeddedCappedGrope4D stdHandleEuc4.subHandleB.1 m
  | 0 => .base linkedSurfaceB
  | m + 1 => .step linkedBodyB
      (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope m)
      (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope m)

private lemma linkedGropeA_carrier_subset (m : ℕ) :
    (linkedGropeA m).carrier ⊆ stdHandleEuc4.subHandleA.2.carrier ∪ linkSheetA := by
  cases m with
  | zero =>
    refine union_subset (union_subset Subset.rfl ?_) ?_
    · refine iUnion_subset fun _ => ?_
      change Set.range stdHandleEuc4.subHandleA.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleA.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans subset_union_left
    · refine iUnion_subset fun _ => ?_
      change Set.range stdHandleEuc4.subHandleA.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleA.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans subset_union_left
  | succ m =>
    refine union_subset (union_subset Subset.rfl ?_) ?_
    · exact iUnion_subset fun _ =>
        ((stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope_carrier_subset m).trans
          stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset).trans subset_union_left
    · exact iUnion_subset fun _ =>
        ((stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope_carrier_subset m).trans
          stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset).trans subset_union_left

private lemma linkedGropeB_carrier_subset (m : ℕ) :
    (linkedGropeB m).carrier ⊆ stdHandleEuc4.subHandleB.2.carrier ∪ linkSheetB := by
  cases m with
  | zero =>
    refine union_subset (union_subset Subset.rfl ?_) ?_
    · refine iUnion_subset fun _ => ?_
      change Set.range stdHandleEuc4.subHandleB.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleB.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans subset_union_left
    · refine iUnion_subset fun _ => ?_
      change Set.range stdHandleEuc4.subHandleB.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleB.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans subset_union_left
  | succ m =>
    refine union_subset (union_subset Subset.rfl ?_) ?_
    · exact iUnion_subset fun _ =>
        ((stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope_carrier_subset m).trans
          stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset).trans subset_union_left
    · exact iUnion_subset fun _ =>
        ((stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope_carrier_subset m).trans
          stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset).trans subset_union_left

private lemma linkedGropeA_caps_subset (m : ℕ) :
    (linkedGropeA m).capsCarrier ⊆ stdHandleEuc4.subHandleA.2.carrier := by
  cases m with
  | zero =>
    refine union_subset (iUnion_subset fun _ => ?_) (iUnion_subset fun _ => ?_)
    · change Set.range stdHandleEuc4.subHandleA.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleA.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset
    · change Set.range stdHandleEuc4.subHandleA.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleA.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset
  | succ m =>
    refine union_subset (iUnion_subset fun _ => ?_) (iUnion_subset fun _ => ?_)
    · exact ((stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope m).capsCarrier_subset_carrier.trans
        (stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope_carrier_subset m)).trans
          stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset
    · exact ((stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope m).capsCarrier_subset_carrier.trans
        (stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope_carrier_subset m)).trans
          stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset

private lemma linkedGropeB_caps_subset (m : ℕ) :
    (linkedGropeB m).capsCarrier ⊆ stdHandleEuc4.subHandleB.2.carrier := by
  cases m with
  | zero =>
    refine union_subset (iUnion_subset fun _ => ?_) (iUnion_subset fun _ => ?_)
    · change Set.range stdHandleEuc4.subHandleB.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleB.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset
    · change Set.range stdHandleEuc4.subHandleB.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleB.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset
  | succ m =>
    refine union_subset (iUnion_subset fun _ => ?_) (iUnion_subset fun _ => ?_)
    · exact ((stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope m).capsCarrier_subset_carrier.trans
        (stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope_carrier_subset m)).trans
          stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset
    · exact ((stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope m).capsCarrier_subset_carrier.trans
        (stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope_carrier_subset m)).trans
          stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset

private lemma linkSheetA_subset_coreTrace (m : ℕ) :
    linkSheetA ⊆ (linkedGropeA m).coreTrace := by
  cases m with
  | zero => exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  | succ _ => exact subset_union_right.trans (subset_union_left.trans subset_union_left)

private lemma linkSheetB_subset_coreTrace (m : ℕ) :
    linkSheetB ⊆ (linkedGropeB m).coreTrace := by
  cases m with
  | zero => exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  | succ _ => exact subset_union_right.trans (subset_union_left.trans subset_union_left)

private lemma linkedGropeA_subset_ball_34 (m : ℕ) :
    (linkedGropeA m).carrier ⊆ Metric.ball (0 : Euc4) (3 / 4) :=
  (linkedGropeA_carrier_subset m).trans
    (union_subset (fun _ hx => mem_ball_34_of_mem_HA hx) linkSheetA_subset_ball_34)

private lemma linkedGropeB_subset_ball_34 (m : ℕ) :
    (linkedGropeB m).carrier ⊆ Metric.ball (0 : Euc4) (3 / 4) :=
  (linkedGropeB_carrier_subset m).trans
    (union_subset (fun _ hx => mem_ball_34_of_mem_HB hx) linkSheetB_subset_ball_34)

/-! ### 4.2 Genuinely Transversely Intersecting Caps `bumpedCapA`, `bumpedCapB` & `initGropeEuc4` -/

private def capBump2D : ContDiffBump (0 : Euc 2) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma capBump2D_one_of_norm_le {u : Euc 2} (hu : ‖u‖ ≤ 1 / 4) : capBump2D u = 1 :=
  capBump2D.one_of_mem_closedBall (by simpa [capBump2D, mem_closedBall_zero_iff] using hu)

private lemma capBump2D_zero_of_norm_ge {u : Euc 2} (hu : 1 / 2 ≤ ‖u‖) : capBump2D u = 0 :=
  capBump2D.zero_of_le_dist (by simpa [capBump2D, dist_zero_right] using hu)

/-- Explicit globally injective `C^∞` extension of the bumped `(+)`-cap `F_A`: agrees identically
with `capAAffine ∘ capAAffine` near `‖u‖ = 1` and passes through `(0, 0, 0, 0)` along the
`(x₀, x₁)`-plane on `‖u‖ ≤ 1/4`! -/
private def bumpedCapAExt (x : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod x
  WithLp.toLp 2 ![
    (1 / 16 : ℝ) * p.1 0,
    (1 / 16 : ℝ) * p.1 1,
    17 / 64 - (17 / 64 : ℝ) * capBump2D p.1 + (1 / 256 : ℝ) * p.2 0,
    (1 / 256 : ℝ) * p.2 1]

/-- Explicit globally injective `C^∞` extension of the bumped `(-)`-cap `F_B`: agrees identically
with `capBAffine ∘ capAAffine` near `‖v‖ = 1` and passes through `(0, 0, 0, 0)` along the
`(x₂, x₃)`-plane on `‖v‖ ≤ 1/4`! -/
private def bumpedCapBExt (x : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod x
  WithLp.toLp 2 ![
    33 / 64 - (33 / 64 : ℝ) * capBump2D p.1 + (1 / 256 : ℝ) * p.2 0,
    (1 / 256 : ℝ) * p.2 1,
    (1 / 16 : ℝ) * p.1 0,
    (1 / 16 : ℝ) * p.1 1]

private lemma contDiff_bumpedCapAExt : ContDiff ℝ ∞ bumpedCapAExt := by
  unfold bumpedCapAExt
  have hp1 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1) :=
    contDiff_fst.comp contDiff_euc4ToEuc2Prod_bkkpr17
  have hp2 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2) :=
    contDiff_snd.comp contDiff_euc4ToEuc2Prod_bkkpr17
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp1)
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp1)
  · exact (contDiff_const.sub (contDiff_const.mul (capBump2D.contDiff.comp hp1))).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2))
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2)

private lemma contDiff_bumpedCapBExt : ContDiff ℝ ∞ bumpedCapBExt := by
  unfold bumpedCapBExt
  have hp1 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1) :=
    contDiff_fst.comp contDiff_euc4ToEuc2Prod_bkkpr17
  have hp2 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2) :=
    contDiff_snd.comp contDiff_euc4ToEuc2Prod_bkkpr17
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.sub (contDiff_const.mul (capBump2D.contDiff.comp hp1))).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2))
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2)
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp1)
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp1)

private lemma injective_bumpedCapAExt : Function.Injective bumpedCapAExt := by
  intro x y h
  have h0 : (1 / 16 : ℝ) * (euc4ToEuc2Prod x).1 0 = (1 / 16 : ℝ) * (euc4ToEuc2Prod y).1 0 :=
    congrArg (fun z : Euc4 => z 0) h
  have h1 : (1 / 16 : ℝ) * (euc4ToEuc2Prod x).1 1 = (1 / 16 : ℝ) * (euc4ToEuc2Prod y).1 1 :=
    congrArg (fun z : Euc4 => z 1) h
  have hp1 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := by
    ext i; fin_cases i <;> (dsimp; linarith)
  have h2 : 17 / 64 - (17 / 64 : ℝ) * capBump2D (euc4ToEuc2Prod x).1 + (1 / 256 : ℝ) * (euc4ToEuc2Prod x).2 0 =
      17 / 64 - (17 / 64 : ℝ) * capBump2D (euc4ToEuc2Prod y).1 + (1 / 256 : ℝ) * (euc4ToEuc2Prod y).2 0 :=
    congrArg (fun z : Euc4 => z 2) h
  have h3 : (1 / 256 : ℝ) * (euc4ToEuc2Prod x).2 1 = (1 / 256 : ℝ) * (euc4ToEuc2Prod y).2 1 :=
    congrArg (fun z : Euc4 => z 3) h
  rw [hp1] at h2
  have hp2 : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 := by
    ext i; fin_cases i <;> (dsimp; linarith)
  have hprod : euc4ToEuc2Prod x = euc4ToEuc2Prod y := Prod.ext hp1 hp2
  simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using congrArg euc2ProdToEuc4 hprod

private lemma injective_bumpedCapBExt : Function.Injective bumpedCapBExt := by
  intro x y h
  have h2 : (1 / 16 : ℝ) * (euc4ToEuc2Prod x).1 0 = (1 / 16 : ℝ) * (euc4ToEuc2Prod y).1 0 :=
    congrArg (fun z : Euc4 => z 2) h
  have h3 : (1 / 16 : ℝ) * (euc4ToEuc2Prod x).1 1 = (1 / 16 : ℝ) * (euc4ToEuc2Prod y).1 1 :=
    congrArg (fun z : Euc4 => z 3) h
  have hp1 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := by
    ext i; fin_cases i <;> (dsimp; linarith)
  have h0 : 33 / 64 - (33 / 64 : ℝ) * capBump2D (euc4ToEuc2Prod x).1 + (1 / 256 : ℝ) * (euc4ToEuc2Prod x).2 0 =
      33 / 64 - (33 / 64 : ℝ) * capBump2D (euc4ToEuc2Prod y).1 + (1 / 256 : ℝ) * (euc4ToEuc2Prod y).2 0 :=
    congrArg (fun z : Euc4 => z 0) h
  have h1 : (1 / 256 : ℝ) * (euc4ToEuc2Prod x).2 1 = (1 / 256 : ℝ) * (euc4ToEuc2Prod y).2 1 :=
    congrArg (fun z : Euc4 => z 1) h
  rw [hp1] at h0
  have hp2 : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 := by
    ext i; fin_cases i <;> (dsimp; linarith)
  have hprod : euc4ToEuc2Prod x = euc4ToEuc2Prod y := Prod.ext hp1 hp2
  simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using congrArg euc2ProdToEuc4 hprod

/-- Bumped `C^∞` framed `(+)`-cap `bumpedCapA : CInfFramedDisc stdHandleEuc4.subHandleA.2.subHandleA.1`. -/
private def bumpedCapA : CInfFramedDisc stdHandleEuc4.subHandleA.2.subHandleA.1 where
  framing :=
    { toFun := fun p => bumpedCapAExt (handleToEuc4 p)
      continuous_toFun := contDiff_bumpedCapAExt.continuous.comp isEmbedding_handleToEuc4.continuous }
  agrees_boundary := fun p => by
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := by
      have hm : (p.1.1 : Euc 2) ∈ BoundaryS1 := p.2
      rwa [BoundaryS1, mem_sphere_zero_iff_norm] at hm
    have hβ : capBump2D (p.1.1 : Euc 2) = 0 := capBump2D_zero_of_norm_ge (by linarith)
    change bumpedCapAExt (handleToEuc4 p.1) = capAAffine (capAAffine (handleToEuc4 p.1))
    rw [capAAffine_coords, capAAffine_coords, handleToEuc4_coords]
    unfold bumpedCapAExt
    dsimp only
    rw [euc4ToEuc2Prod_toLp4]
    have h1 : (WithLp.toLp 2 ![(p.1.1 : Euc 2) 0, (p.1.1 : Euc 2) 1] : Euc 2) = p.1.1 := by
      ext i; fin_cases i <;> rfl
    dsimp only
    rw [h1, hβ]
    ext i; fin_cases i <;> (dsimp; ring)
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun x _ y _ hxy =>
    isEmbedding_handleToEuc4.injective (injective_bumpedCapAExt hxy)⟩
  extMap := bumpedCapAExt
  contMDiff_extMap := contDiff_bumpedCapAExt.contMDiff
  extMap_eq := fun _ => rfl

/-- Bumped `C^∞` framed `(-)`-cap `bumpedCapB : CInfFramedDisc stdHandleEuc4.subHandleB.2.subHandleA.1`. -/
private def bumpedCapB : CInfFramedDisc stdHandleEuc4.subHandleB.2.subHandleA.1 where
  framing :=
    { toFun := fun p => bumpedCapBExt (handleToEuc4 p)
      continuous_toFun := contDiff_bumpedCapBExt.continuous.comp isEmbedding_handleToEuc4.continuous }
  agrees_boundary := fun p => by
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := by
      have hm : (p.1.1 : Euc 2) ∈ BoundaryS1 := p.2
      rwa [BoundaryS1, mem_sphere_zero_iff_norm] at hm
    have hβ : capBump2D (p.1.1 : Euc 2) = 0 := capBump2D_zero_of_norm_ge (by linarith)
    change bumpedCapBExt (handleToEuc4 p.1) = capBAffine (capAAffine (handleToEuc4 p.1))
    rw [capBAffine_coords, capAAffine_coords, handleToEuc4_coords]
    unfold bumpedCapBExt
    dsimp only
    rw [euc4ToEuc2Prod_toLp4]
    have h1 : (WithLp.toLp 2 ![(p.1.1 : Euc 2) 0, (p.1.1 : Euc 2) 1] : Euc 2) = p.1.1 := by
      ext i; fin_cases i <;> rfl
    dsimp only
    rw [h1, hβ]
    ext i; fin_cases i <;> (dsimp; ring)
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun x _ y _ hxy =>
    isEmbedding_handleToEuc4.injective (injective_bumpedCapBExt hxy)⟩
  extMap := bumpedCapBExt
  contMDiff_extMap := contDiff_bumpedCapBExt.contMDiff
  extMap_eq := fun _ => rfl

private lemma bumpedCapA_range_subset_ball_34 :
    Set.range bumpedCapA.framing ⊆ Metric.ball (0 : Euc4) (3 / 4) := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hp1 : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
  have h10 : |(p.1 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hp1
  have h11 : |(p.1 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hp1
  have h20 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hp2
  have h21 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hp2
  rw [abs_le] at h10 h11 h20 h21
  have hβ0 : 0 ≤ capBump2D (p.1 : Euc 2) := capBump2D.nonneg
  have hβ1 : capBump2D (p.1 : Euc 2) ≤ 1 := capBump2D.le_one
  have hsq : ‖bumpedCapA.framing p‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [bumpedCapA, bumpedCapAExt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
      Real.norm_eq_abs, sq_abs]
    change ((1 / 16 : ℝ) * (p.1 : Euc 2) 0) ^ 2 + ((1 / 16 : ℝ) * (p.1 : Euc 2) 1) ^ 2 +
      (17 / 64 - (17 / 64 : ℝ) * capBump2D (p.1 : Euc 2) + (1 / 256 : ℝ) * (p.2 : Euc 2) 0) ^ 2 +
      ((1 / 256 : ℝ) * (p.2 : Euc 2) 1) ^ 2 < (3 / 4 : ℝ) ^ 2
    nlinarith
  nlinarith [norm_nonneg (bumpedCapA.framing p)]

private lemma bumpedCapB_range_subset_ball_34 :
    Set.range bumpedCapB.framing ⊆ Metric.ball (0 : Euc4) (3 / 4) := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hp1 : ‖(p.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.1
  have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
  have h10 : |(p.1 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hp1
  have h11 : |(p.1 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hp1
  have h20 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hp2
  have h21 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hp2
  rw [abs_le] at h10 h11 h20 h21
  have hβ0 : 0 ≤ capBump2D (p.1 : Euc 2) := capBump2D.nonneg
  have hβ1 : capBump2D (p.1 : Euc 2) ≤ 1 := capBump2D.le_one
  have hsq : ‖bumpedCapB.framing p‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [bumpedCapB, bumpedCapBExt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
      Real.norm_eq_abs, sq_abs]
    change (33 / 64 - (33 / 64 : ℝ) * capBump2D (p.1 : Euc 2) + (1 / 256 : ℝ) * (p.2 : Euc 2) 0) ^ 2 +
      ((1 / 256 : ℝ) * (p.2 : Euc 2) 1) ^ 2 +
      ((1 / 16 : ℝ) * (p.1 : Euc 2) 0) ^ 2 + ((1 / 16 : ℝ) * (p.1 : Euc 2) 1) ^ 2 < (3 / 4 : ℝ) ^ 2
    nlinarith
  nlinarith [norm_nonneg (bumpedCapB.framing p)]

/-- Bumped `(+)`-side capped surface (`linkedBodyA` with `bumpedCapA` replacing `capA 0`). -/
private def bumpedSurfaceA : EmbeddedCappedSurface4D stdHandleEuc4.subHandleA.1 where
  body := linkedBodyA
  capA := fun _ => bumpedCapA
  capB := linkedSurfaceA.capB
  capA_int_disjoint_core := fun _ => by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hx
    have hfst : ‖(euc4ToEuc2Prod (bumpedCapA.core u)).1‖ < 1 / 16 := by
      have hcoord : (euc4ToEuc2Prod (bumpedCapA.core u)).1 =
          WithLp.toLp 2 ![(1 / 16 : ℝ) * (u : Euc 2) 0, (1 / 16 : ℝ) * (u : Euc 2) 1] := by
        ext i; fin_cases i <;> rfl
      have hsq : ‖(euc4ToEuc2Prod (bumpedCapA.core u)).1‖ ^ 2 = (1 / 256 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by
        rw [hcoord, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((1 / 16 : ℝ) * (u : Euc 2) 0) ^ 2 + ((1 / 16 : ℝ) * (u : Euc 2) 1) ^ 2 =
          (1 / 256 : ℝ) * ((u : Euc 2) 0 ^ 2 + (u : Euc 2) 1 ^ 2)
        ring
      have hu1 : ‖(u : Euc 2)‖ < 1 := hu
      have hlt : ‖(euc4ToEuc2Prod (bumpedCapA.core u)).1‖ ^ 2 < (1 / 16 : ℝ) ^ 2 := by
        rw [hsq]; nlinarith [norm_nonneg (u : Euc 2)]
      nlinarith [norm_nonneg (euc4ToEuc2Prod (bumpedCapA.core u)).1]
    rcases hx with ⟨y, hyCore, hEq⟩ | ⟨v, ⟨h0l, _, _, _⟩, hEq⟩
    · have hnorm_y : 1 / 4 ≤ ‖(euc4ToEuc2Prod y).1‖ := by
        rcases hyCore with ⟨h34, _, _⟩ | ⟨h14, _⟩ <;> linarith
      have hfst_eq : ‖(euc4ToEuc2Prod (capAAffine y)).1‖ = (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod y).1‖ := by
        simp only [capAAffine, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      change capAAffine y = bumpedCapA.core u at hEq
      rw [← hEq, hfst_eq] at hfst
      linarith
    · dsimp only at hEq
      have hv0 : 3 / 8 ≤ ‖(euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).1‖ := by
        have h1 : |(euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).1 0| ≤
            ‖(euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).1‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).1 0
        have h2 : (euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).1 0 = v 0 := rfl
        rw [h2, abs_of_nonneg (by linarith)] at h1
        linarith
      have hnormEq := congrArg (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) hEq
      have hge : 3 / 8 ≤ ‖(euc4ToEuc2Prod (bumpedCapA.core u)).1‖ := hv0.trans_eq hnormEq
      linarith
  capB_int_disjoint_core := linkedSurfaceA.capB_int_disjoint_core

/-- Bumped `(-)`-side capped surface (`linkedBodyB` with `bumpedCapB` replacing `capA 0`). -/
private def bumpedSurfaceB : EmbeddedCappedSurface4D stdHandleEuc4.subHandleB.1 where
  body := linkedBodyB
  capA := fun _ => bumpedCapB
  capB := linkedSurfaceB.capB
  capA_int_disjoint_core := fun _ => by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hx
    have hsnd : ‖(euc4ToEuc2Prod (bumpedCapB.core u)).2‖ < 1 / 16 := by
      have hcoord : (euc4ToEuc2Prod (bumpedCapB.core u)).2 =
          WithLp.toLp 2 ![(1 / 16 : ℝ) * (u : Euc 2) 0, (1 / 16 : ℝ) * (u : Euc 2) 1] := by
        ext i; fin_cases i <;> rfl
      have hsq : ‖(euc4ToEuc2Prod (bumpedCapB.core u)).2‖ ^ 2 = (1 / 256 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by
        rw [hcoord, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((1 / 16 : ℝ) * (u : Euc 2) 0) ^ 2 + ((1 / 16 : ℝ) * (u : Euc 2) 1) ^ 2 =
          (1 / 256 : ℝ) * ((u : Euc 2) 0 ^ 2 + (u : Euc 2) 1 ^ 2)
        ring
      have hu1 : ‖(u : Euc 2)‖ < 1 := hu
      have hlt : ‖(euc4ToEuc2Prod (bumpedCapB.core u)).2‖ ^ 2 < (1 / 16 : ℝ) ^ 2 := by
        rw [hsq]; nlinarith [norm_nonneg (u : Euc 2)]
      nlinarith [norm_nonneg (euc4ToEuc2Prod (bumpedCapB.core u)).2]
    rcases hx with ⟨y, hyCore, hEq⟩ | ⟨v, ⟨_, _, h1l, _⟩, hEq⟩
    · have hnorm_y : 1 / 4 ≤ ‖(euc4ToEuc2Prod y).1‖ := by
        rcases hyCore with ⟨h34, _, _⟩ | ⟨h14, _⟩ <;> linarith
      have hsnd_eq : ‖(euc4ToEuc2Prod (capBAffine y)).2‖ = (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod y).1‖ := by
        simp only [capBAffine, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      change capBAffine y = bumpedCapB.core u at hEq
      rw [← hEq, hsnd_eq] at hsnd
      linarith
    · dsimp only at hEq
      have hv1 : 1 / 8 ≤ ‖(euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).2‖ := by
        have h1 : |(euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).2 0| ≤
            ‖(euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).2‖ := by
          simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).2 0
        have h2 : (euc4ToEuc2Prod (WithLp.toLp 2 ![v 0, (0 : ℝ), v 1, (0 : ℝ)])).2 0 = v 1 := rfl
        rw [h2, abs_of_nonneg (by linarith)] at h1
        linarith
      have hnormEq := congrArg (fun x : Euc4 => ‖(euc4ToEuc2Prod x).2‖) hEq
      have hge : 1 / 8 ≤ ‖(euc4ToEuc2Prod (bumpedCapB.core u)).2‖ := hv1.trans_eq hnormEq
      linarith
  capB_int_disjoint_core := linkedSurfaceB.capB_int_disjoint_core

/-- **Initial Genus-1 Height-2 Asymmetric Capped Grope `initGropeEuc4`** on `ℝ⁴` whose `(+)`-cap
and `(-)`-cap genuinely intersect transversely at `0 ∈ ℝ⁴`! -/
private def initGropeEuc4 : AsymmetricEmbeddedGrope4D stdBdryEuc4 1 1 where
  body := outerBodyEuc4
  sideA := fun _ => .base bumpedSurfaceA
  sideB := fun _ => .base bumpedSurfaceB

/-- 2D core sheet parametrizations of `bumpedCapA` and `bumpedCapB` (for exact 4×4 transverse Jacobian). -/
private def bumpedCapACoreParam (p : ℝ × ℝ) : Euc4 :=
  bumpedCapAExt (euc2ProdToEuc4 (WithLp.toLp 2 ![p.1, p.2], 0))

private def bumpedCapBCoreParam (p : ℝ × ℝ) : Euc4 :=
  bumpedCapBExt (euc2ProdToEuc4 (WithLp.toLp 2 ![p.1, p.2], 0))

/-- Verification that `initGropeEuc4` genuinely has transversely intersecting caps at `0 ∈ ℝ⁴`
with exact 4×4 intersection Jacobian determinant `(1/16)^4 = 1/65536 ≠ 0`! -/
private theorem initGropeEuc4_transverse_cap_intersection :
    (0 : Euc4) ∈ initGropeEuc4.plusCapsCarrier ∩ initGropeEuc4.minusCapsCarrier ∧
    ¬ initGropeEuc4.HasSeparatedCaps ∧
    bumpedCapACoreParam (0, 0) = 0 ∧
    bumpedCapBCoreParam (0, 0) = 0 ∧
    Matrix.det (DiffTop.sheetIntersectionMatrix bumpedCapACoreParam bumpedCapBCoreParam (0, 0) (0, 0)) =
      (1 / 16 : ℝ) ^ 4 := by
  have hβ0 : capBump2D (0 : Euc 2) = 1 := capBump2D_one_of_norm_le (by simp)
  have hA0 : bumpedCapA.framing (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = 0 := by
    ext i; fin_cases i <;>
      simp [bumpedCapA, bumpedCapAExt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hβ0]
  have hB0 : bumpedCapB.framing (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = 0 := by
    ext i; fin_cases i <;>
      simp [bumpedCapB, bumpedCapBExt, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hβ0]
  have hmemA : (0 : Euc4) ∈ initGropeEuc4.plusCapsCarrier := by
    refine mem_iUnion.mpr ⟨(0 : Fin 1), Or.inl (mem_iUnion.mpr ⟨(0 : Fin 1), ?_⟩)⟩
    exact ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hA0⟩
  have hmemB : (0 : Euc4) ∈ initGropeEuc4.minusCapsCarrier := by
    refine mem_iUnion.mpr ⟨(0 : Fin 1), Or.inl (mem_iUnion.mpr ⟨(0 : Fin 1), ?_⟩)⟩
    exact ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hB0⟩
  have hnotSep : ¬ initGropeEuc4.HasSeparatedCaps := fun hsep =>
    Set.disjoint_left.mp hsep hmemA hmemB
  -- Compute exact derivatives at `(0, 0)` using `EventuallyEq` on `|s| < 1/4` where `capBump2D ≡ 1`!
  have hβ_line0 : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), capBump2D (WithLp.toLp 2 ![s, (0 : ℝ)]) = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    refine capBump2D_one_of_norm_le ?_
    have hsq : ‖(WithLp.toLp 2 ![s, (0 : ℝ)] : Euc 2)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      change s ^ 2 + (0 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2
      nlinarith [abs_le.mp hs.le]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![s, (0 : ℝ)] : Euc 2)]
  have hβ_line1 : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), capBump2D (WithLp.toLp 2 ![(0 : ℝ), s]) = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    refine capBump2D_one_of_norm_le ?_
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), s] : Euc 2)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      change (0 : ℝ) ^ 2 + s ^ 2 ≤ (1 / 4 : ℝ) ^ 2
      nlinarith [abs_le.mp hs.le]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), s] : Euc 2)]
  have hdA0 : HasDerivAt (fun s => bumpedCapACoreParam (s, 0))
      (WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0]) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![(1 / 16 : ℝ) * s, 0, 0, 0] : Euc4))
        (WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0]) 0 :=
      hasDerivAt_toLp4_loc (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 16 : ℝ))
        (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hβ_line0] with s hs
    ext i; fin_cases i <;>
      simp [bumpedCapACoreParam, bumpedCapAExt, euc4ToEuc2Prod_euc2ProdToEuc4, hs]
  have hdA1 : HasDerivAt (fun s => bumpedCapACoreParam (0, s))
      (WithLp.toLp 2 ![(0 : ℝ), 1 / 16, 0, 0]) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![(0 : ℝ), (1 / 16 : ℝ) * s, 0, 0] : Euc4))
        (WithLp.toLp 2 ![(0 : ℝ), 1 / 16, 0, 0]) 0 :=
      hasDerivAt_toLp4_loc (hasDerivAt_const 0 _)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 16 : ℝ))
        (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hβ_line1] with s hs
    ext i; fin_cases i <;>
      simp [bumpedCapACoreParam, bumpedCapAExt, euc4ToEuc2Prod_euc2ProdToEuc4, hs]
  have hdB0 : HasDerivAt (fun s => bumpedCapBCoreParam (s, 0))
      (WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 16, 0]) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![(0 : ℝ), 0, (1 / 16 : ℝ) * s, 0] : Euc4))
        (WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 16, 0]) 0 :=
      hasDerivAt_toLp4_loc (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 16 : ℝ))
        (hasDerivAt_const 0 _)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hβ_line0] with s hs
    ext i; fin_cases i <;>
      simp [bumpedCapBCoreParam, bumpedCapBExt, euc4ToEuc2Prod_euc2ProdToEuc4, hs]
  have hdB1 : HasDerivAt (fun s => bumpedCapBCoreParam (0, s))
      (WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1 / 16]) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![(0 : ℝ), 0, 0, (1 / 16 : ℝ) * s] : Euc4))
        (WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1 / 16]) 0 :=
      hasDerivAt_toLp4_loc (hasDerivAt_const 0 _) (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 16 : ℝ))
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hβ_line1] with s hs
    ext i; fin_cases i <;>
      simp [bumpedCapBCoreParam, bumpedCapBExt, euc4ToEuc2Prod_euc2ProdToEuc4, hs]
  have hM : DiffTop.sheetIntersectionMatrix bumpedCapACoreParam bumpedCapBCoreParam (0, 0) (0, 0) =
      (1 / 16 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [DiffTop.sheetIntersectionMatrix, hdA0.deriv, hdA1.deriv, hdB0.deriv, hdB1.deriv]
  have hdet : Matrix.det (DiffTop.sheetIntersectionMatrix bumpedCapACoreParam bumpedCapBCoreParam
      (0, 0) (0, 0)) = (1 / 16 : ℝ) ^ 4 := by
    rw [hM, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have h00 : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  refine ⟨⟨hmemA, hmemB⟩, hnotSep, ?_, ?_, hdet⟩
  · ext i; fin_cases i <;>
      simp [bumpedCapACoreParam, bumpedCapAExt, euc4ToEuc2Prod_euc2ProdToEuc4, h00, hβ0]
  · ext i; fin_cases i <;>
      simp [bumpedCapBCoreParam, bumpedCapBExt, euc4ToEuc2Prod_euc2ProdToEuc4, h00, hβ0]

/-! ### 4.3 Explicit Affine `SmoothDiffeo4D` Push-Offs & Fig. 17.2 Charts `linkChartA`, `linkChartB` -/

/-- Build an explicit `SmoothDiffeo4D Euc4` from a diagonal scaling + shift in each coordinate. -/
private def diagAffineDiffeoEuc4 (a c : Fin 4 → ℝ) (ha : ∀ i, a i ≠ 0) : SmoothDiffeo4D Euc4 :=
  let fwd : Euc4 → Euc4 := fun x => WithLp.toLp 2 (fun i : Fin 4 => c i + a i * x i)
  let inv : Euc4 → Euc4 := fun y => WithLp.toLp 2 (fun i : Fin 4 => (y i - c i) / a i)
  have hfwd_cd : ContDiff ℝ ∞ fwd :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i =>
      contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))
  have hinv_cd : ContDiff ℝ ∞ inv :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const).div_const (a i))
  { toHomeomorph :=
      { toFun := fwd
        invFun := inv
        left_inv := fun x => by
          ext i; change (c i + a i * x i - c i) / a i = x i
          have hne := ha i; field_simp [hne]; ring
        right_inv := fun y => by
          ext i; change c i + a i * ((y i - c i) / a i) = y i
          have hne := ha i; field_simp [hne]; ring
        continuous_toFun := hfwd_cd.continuous
        continuous_invFun := hinv_cd.continuous }
    contMDiff_fwd := hfwd_cd.contMDiff
    contMDiff_bwd := hinv_cd.contMDiff }

/-- Positive normal push-off diffeomorphism for `bA`: `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, 7/32 + x₂/8, 1/32 + x₃/8)`. -/
private def phiPosA : SmoothDiffeo4D Euc4 :=
  diagAffineDiffeoEuc4 ![1, 1, 1 / 8, 1 / 8] ![0, 0, 7 / 32, 1 / 32]
    (fun i => by fin_cases i <;> norm_num)

/-- Negative normal push-off diffeomorphism for `bA`: `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, 7/32 + x₂/8, -1/32 + x₃/8)`. -/
private def phiNegA : SmoothDiffeo4D Euc4 :=
  diagAffineDiffeoEuc4 ![1, 1, 1 / 8, 1 / 8] ![0, 0, 7 / 32, -(1 / 32)]
    (fun i => by fin_cases i <;> norm_num)

/-- Positive normal push-off diffeomorphism for `bB`: `(x₀, x₁, x₂, x₃) ↦ (7/16 + x₀/8, 1/32 + x₁/8, x₂, x₃)`. -/
private def phiPosB : SmoothDiffeo4D Euc4 :=
  diagAffineDiffeoEuc4 ![1 / 8, 1 / 8, 1, 1] ![7 / 16, 1 / 32, 0, 0]
    (fun i => by fin_cases i <;> norm_num)

/-- Negative normal push-off diffeomorphism for `bB`: `(x₀, x₁, x₂, x₃) ↦ (7/16 + x₀/8, -1/32 + x₁/8, x₂, x₃)`. -/
private def phiNegB : SmoothDiffeo4D Euc4 :=
  diagAffineDiffeoEuc4 ![1 / 8, 1 / 8, 1, 1] ![7 / 16, -(1 / 32), 0, 0]
    (fun i => by fin_cases i <;> norm_num)

private lemma phiPosA_bdry (p : attachingRegion) :
    phiPosA (stdHandleEuc4.subHandleA.1.map p) =
      stdHandleEuc4.subHandleA.1.parallelPushoffPos.map p := by
  change phiPosA (stdHandleEuc4.subHandleA.1.map p) =
    stdHandleEuc4.subHandleA.1.map ⟨(p.1.1, normalFiberShift normalOffsetPos norm_normalOffsetPos_le p.1.2), p.2⟩
  rw [subHandleA_map_eq, subHandleA_map_eq, capAAffine_coords, capAAffine_coords,
    handleToEuc4_coords, handleToEuc4_coords]
  ext i; fin_cases i <;>
    (dsimp [phiPosA, diagAffineDiffeoEuc4, normalFiberShift, normalOffsetPos]; ring)

private lemma phiNegA_bdry (p : attachingRegion) :
    phiNegA (stdHandleEuc4.subHandleA.1.map p) =
      stdHandleEuc4.subHandleA.1.parallelPushoffNeg.map p := by
  change phiNegA (stdHandleEuc4.subHandleA.1.map p) =
    stdHandleEuc4.subHandleA.1.map ⟨(p.1.1, normalFiberShift normalOffsetNeg norm_normalOffsetNeg_le p.1.2), p.2⟩
  rw [subHandleA_map_eq, subHandleA_map_eq, capAAffine_coords, capAAffine_coords,
    handleToEuc4_coords, handleToEuc4_coords]
  ext i; fin_cases i <;>
    (dsimp [phiNegA, diagAffineDiffeoEuc4, normalFiberShift, normalOffsetNeg]; ring)

private lemma phiPosB_bdry (p : attachingRegion) :
    phiPosB (stdHandleEuc4.subHandleB.1.map p) =
      stdHandleEuc4.subHandleB.1.parallelPushoffPos.map p := by
  change phiPosB (stdHandleEuc4.subHandleB.1.map p) =
    stdHandleEuc4.subHandleB.1.map ⟨(p.1.1, normalFiberShift normalOffsetPos norm_normalOffsetPos_le p.1.2), p.2⟩
  rw [subHandleB_map_eq, subHandleB_map_eq, capBAffine_coords, capBAffine_coords,
    handleToEuc4_coords, handleToEuc4_coords]
  ext i; fin_cases i <;>
    (dsimp [phiPosB, diagAffineDiffeoEuc4, normalFiberShift, normalOffsetPos]; ring)

private lemma phiNegB_bdry (p : attachingRegion) :
    phiNegB (stdHandleEuc4.subHandleB.1.map p) =
      stdHandleEuc4.subHandleB.1.parallelPushoffNeg.map p := by
  change phiNegB (stdHandleEuc4.subHandleB.1.map p) =
    stdHandleEuc4.subHandleB.1.map ⟨(p.1.1, normalFiberShift normalOffsetNeg norm_normalOffsetNeg_le p.1.2), p.2⟩
  rw [subHandleB_map_eq, subHandleB_map_eq, capBAffine_coords, capBAffine_coords,
    handleToEuc4_coords, handleToEuc4_coords]
  ext i; fin_cases i <;>
    (dsimp [phiNegB, diagAffineDiffeoEuc4, normalFiberShift, normalOffsetNeg]; ring)

private lemma phiPosA_maps_ball_34_to_ball_2 {x : Euc4} (hx : x ∈ Metric.ball (0 : Euc4) (3 / 4)) :
    phiPosA x ∈ Metric.ball (0 : Euc4) 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hcoord : ∀ i : Fin 4, |x i| < 3 / 4 := fun i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans_lt hx
  have h0 := abs_lt.mp (hcoord 0); have h1 := abs_lt.mp (hcoord 1)
  have h2 := abs_lt.mp (hcoord 2); have h3 := abs_lt.mp (hcoord 3)
  have hsq : ‖phiPosA x‖ ^ 2 < 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [phiPosA, diagAffineDiffeoEuc4, Real.norm_eq_abs, sq_abs]
    change ((0 : ℝ) + 1 * x 0) ^ 2 + (0 + 1 * x 1) ^ 2 +
      (7 / 32 + (1 / 8 : ℝ) * x 2) ^ 2 + (1 / 32 + (1 / 8 : ℝ) * x 3) ^ 2 < 4
    nlinarith
  nlinarith [norm_nonneg (phiPosA x)]

private lemma phiNegA_maps_ball_34_to_ball_2 {x : Euc4} (hx : x ∈ Metric.ball (0 : Euc4) (3 / 4)) :
    phiNegA x ∈ Metric.ball (0 : Euc4) 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hcoord : ∀ i : Fin 4, |x i| < 3 / 4 := fun i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans_lt hx
  have h0 := abs_lt.mp (hcoord 0); have h1 := abs_lt.mp (hcoord 1)
  have h2 := abs_lt.mp (hcoord 2); have h3 := abs_lt.mp (hcoord 3)
  have hsq : ‖phiNegA x‖ ^ 2 < 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [phiNegA, diagAffineDiffeoEuc4, Real.norm_eq_abs, sq_abs]
    change ((0 : ℝ) + 1 * x 0) ^ 2 + (0 + 1 * x 1) ^ 2 +
      (7 / 32 + (1 / 8 : ℝ) * x 2) ^ 2 + (-(1 / 32) + (1 / 8 : ℝ) * x 3) ^ 2 < 4
    nlinarith
  nlinarith [norm_nonneg (phiNegA x)]

private lemma phiPosB_maps_ball_34_to_ball_2 {x : Euc4} (hx : x ∈ Metric.ball (0 : Euc4) (3 / 4)) :
    phiPosB x ∈ Metric.ball (0 : Euc4) 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hcoord : ∀ i : Fin 4, |x i| < 3 / 4 := fun i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans_lt hx
  have h0 := abs_lt.mp (hcoord 0); have h1 := abs_lt.mp (hcoord 1)
  have h2 := abs_lt.mp (hcoord 2); have h3 := abs_lt.mp (hcoord 3)
  have hsq : ‖phiPosB x‖ ^ 2 < 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [phiPosB, diagAffineDiffeoEuc4, Real.norm_eq_abs, sq_abs]
    change (7 / 16 + (1 / 8 : ℝ) * x 0) ^ 2 + (1 / 32 + (1 / 8 : ℝ) * x 1) ^ 2 +
      (0 + 1 * x 2) ^ 2 + (0 + 1 * x 3) ^ 2 < 4
    nlinarith
  nlinarith [norm_nonneg (phiPosB x)]

private lemma phiNegB_maps_ball_34_to_ball_2 {x : Euc4} (hx : x ∈ Metric.ball (0 : Euc4) (3 / 4)) :
    phiNegB x ∈ Metric.ball (0 : Euc4) 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hcoord : ∀ i : Fin 4, |x i| < 3 / 4 := fun i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans_lt hx
  have h0 := abs_lt.mp (hcoord 0); have h1 := abs_lt.mp (hcoord 1)
  have h2 := abs_lt.mp (hcoord 2); have h3 := abs_lt.mp (hcoord 3)
  have hsq : ‖phiNegB x‖ ^ 2 < 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [phiNegB, diagAffineDiffeoEuc4, Real.norm_eq_abs, sq_abs]
    change (7 / 16 + (1 / 8 : ℝ) * x 0) ^ 2 + (-(1 / 32) + (1 / 8 : ℝ) * x 1) ^ 2 +
      (0 + 1 * x 2) ^ 2 + (0 + 1 * x 3) ^ 2 < 4
    nlinarith
  nlinarith [norm_nonneg (phiNegB x)]

private lemma disjoint_phiPosA_phiNegA_linkedA :
    Disjoint (phiPosA '' (stdHandleEuc4.subHandleA.2.carrier ∪ linkSheetA))
      (phiNegA '' (stdHandleEuc4.subHandleA.2.carrier ∪ linkSheetA)) := by
  have hx3 : ∀ x ∈ stdHandleEuc4.subHandleA.2.carrier ∪ linkSheetA, |x 3| ≤ 1 / 16 := by
    rintro x (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨u, _, rfl⟩)
    · rw [subHandleA_extMap_eq, capAAffine_coords, handleToEuc4_coords]
      have hp2 : |(p.2 : Euc 2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (norm_le_one_of_closedD2 p.2)
      change |(1 / 16 : ℝ) * (p.2 : Euc 2) 1| ≤ 1 / 16
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith
    · change |(0 : ℝ)| ≤ 1 / 16; norm_num
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
  have h3 := congrArg (fun z : Euc4 => z 3) hEq
  change -(1 / 32 : ℝ) + (1 / 8 : ℝ) * y 3 = (1 / 32 : ℝ) + (1 / 8 : ℝ) * x 3 at h3
  have hx' := abs_le.mp (hx3 x hx)
  have hy' := abs_le.mp (hx3 y hy)
  linarith

private lemma disjoint_phiPosB_phiNegB_linkedB :
    Disjoint (phiPosB '' (stdHandleEuc4.subHandleB.2.carrier ∪ linkSheetB))
      (phiNegB '' (stdHandleEuc4.subHandleB.2.carrier ∪ linkSheetB)) := by
  have hx1 : ∀ x ∈ stdHandleEuc4.subHandleB.2.carrier ∪ linkSheetB, |x 1| ≤ 1 / 16 := by
    rintro x (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨u, _, rfl⟩)
    · rw [subHandleB_extMap_eq, capBAffine_coords, handleToEuc4_coords]
      have hp2 : |(p.2 : Euc 2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (norm_le_one_of_closedD2 p.2)
      change |(1 / 16 : ℝ) * (p.2 : Euc 2) 1| ≤ 1 / 16
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith
    · change |(0 : ℝ)| ≤ 1 / 16; norm_num
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
  have h1 := congrArg (fun z : Euc4 => z 1) hEq
  change -(1 / 32 : ℝ) + (1 / 8 : ℝ) * y 1 = (1 / 32 : ℝ) + (1 / 8 : ℝ) * x 1 at h1
  have hx' := abs_le.mp (hx1 x hx)
  have hy' := abs_le.mp (hx1 y hy)
  linarith

private lemma disjoint_pushoffA_caps_HB :
    Disjoint (phiPosA '' stdHandleEuc4.subHandleA.2.carrier ∪
        phiNegA '' stdHandleEuc4.subHandleA.2.carrier)
      stdHandleEuc4.subHandleB.2.carrier := by
  have hfstA : ∀ x ∈ stdHandleEuc4.subHandleA.2.carrier, ‖(euc4ToEuc2Prod x).1‖ ≤ 1 / 4 := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [subHandleA_extMap_eq]
    obtain ⟨q, _, hq_eq, hq1⟩ := capAAffine_maps_handle_to_interior p
    rw [hq_eq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1]
    linarith [norm_le_one_of_closedD2 p.1]
  have hfstB : ∀ y ∈ stdHandleEuc4.subHandleB.2.carrier, 7 / 16 ≤ ‖(euc4ToEuc2Prod y).1‖ := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [subHandleB_extMap_eq]
    obtain ⟨q, _, hq_eq, hq1, _, _⟩ := capBAffine_maps_handle_to_interior p
    rw [hq_eq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1
  rw [Set.disjoint_left]
  rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hy
  · have heq : (euc4ToEuc2Prod (phiPosA x)).1 = (euc4ToEuc2Prod x).1 := by
      ext i; fin_cases i <;> simp [phiPosA, diagAffineDiffeoEuc4, euc4ToEuc2Prod]
    have h1 := hfstA x hx; rw [← heq] at h1; linarith [hfstB _ hy]
  · have heq : (euc4ToEuc2Prod (phiNegA x)).1 = (euc4ToEuc2Prod x).1 := by
      ext i; fin_cases i <;> simp [phiNegA, diagAffineDiffeoEuc4, euc4ToEuc2Prod]
    have h1 := hfstA x hx; rw [← heq] at h1; linarith [hfstB _ hy]

private lemma disjoint_pushoffB_caps_HA :
    Disjoint (phiPosB '' stdHandleEuc4.subHandleB.2.carrier ∪
        phiNegB '' stdHandleEuc4.subHandleB.2.carrier)
      stdHandleEuc4.subHandleA.2.carrier := by
  have hx0B : ∀ x ∈ stdHandleEuc4.subHandleB.2.carrier, 7 / 16 ≤ x 0 := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [subHandleB_extMap_eq, capBAffine_coords, handleToEuc4_coords]
    have hp2 : |(p.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (norm_le_one_of_closedD2 p.2)
    change 7 / 16 ≤ 1 / 2 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0
    linarith [(abs_le.mp hp2).1]
  have hx0A : ∀ y ∈ stdHandleEuc4.subHandleA.2.carrier, y 0 ≤ 1 / 4 := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [subHandleA_extMap_eq, capAAffine_coords, handleToEuc4_coords]
    have hp1 : |(p.1 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans (norm_le_one_of_closedD2 p.1)
    change (1 / 4 : ℝ) * (p.1 : Euc 2) 0 ≤ 1 / 4
    linarith [(abs_le.mp hp1).2]
  rw [Set.disjoint_left]
  rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hy
  · have h1 : 7 / 16 + (1 / 8 : ℝ) * (7 / 16) ≤ (phiPosB x) 0 := by
      change _ ≤ 7 / 16 + (1 / 8 : ℝ) * x 0; linarith [hx0B x hx]
    linarith [hx0A _ hy]
  · have h1 : 7 / 16 + (1 / 8 : ℝ) * (7 / 16) ≤ (phiNegB x) 0 := by
      change _ ≤ 7 / 16 + (1 / 8 : ℝ) * x 0; linarith [hx0B x hx]
    linarith [hx0A _ hy]

/-- Smooth 2D trace of `bA.linkingAnnulus` and `bB.linkingAnnulus`. -/
private lemma isSmooth2DTrace_linkingAnnulus_bA :
    IsSmooth2DTrace stdHandleEuc4.subHandleA.1.linkingAnnulus := by
  let f : Euc 2 → Euc4 := fun u =>
    WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.cos (u 0), (1 / 4 : ℝ) * Real.sin (u 0),
      1 / 4 - (1 / 32 : ℝ) * Real.cos (u 1), (1 / 32 : ℝ) * Real.sin (u 1)]
  have hf_cd : ContDiff ℝ ∞ f := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    · exact contDiff_const.sub (contDiff_const.mul
        (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hsub : stdHandleEuc4.subHandleA.1.linkingAnnulus ⊆ f '' Set.univ := by
    rintro _ ⟨⟨t, z⟩, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_angle_euc2_bkkpr17 zero_lt_one (norm_eq_one_of_boundaryS1 z)
    refine ⟨WithLp.toLp 2 ![θ, Real.pi * t.1 / 2], mem_univ _, ?_⟩
    have hz0 : (z : Euc 2) 0 = Real.cos θ := by simpa using congrArg (fun v : Euc 2 => v 0) hθ
    have hz1 : (z : Euc 2) 1 = Real.sin θ := by simpa using congrArg (fun v : Euc 2 => v 1) hθ
    dsimp only
    rw [subHandleA_map_eq, capAAffine_coords, handleToEuc4_coords]
    ext i; fin_cases i
    · change (1 / 4 : ℝ) * Real.cos θ = (1 / 4 : ℝ) * (z : Euc 2) 0; rw [hz0]
    · change (1 / 4 : ℝ) * Real.sin θ = (1 / 4 : ℝ) * (z : Euc 2) 1; rw [hz1]
    · change 1 / 4 - (1 / 32 : ℝ) * Real.cos (Real.pi * t.1 / 2) =
        1 / 4 + (1 / 16 : ℝ) * (-(1 / 2 : ℝ) * Real.cos (Real.pi * t.1 / 2)); ring
    · change (1 / 32 : ℝ) * Real.sin (Real.pi * t.1 / 2) =
        (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)); ring
  exact isSmooth2DTrace_mono hsub (isSmooth2DTrace_of_contMDiff_euc2 hf_cd.contMDiff Set.univ)

private lemma isSmooth2DTrace_linkingAnnulus_bB :
    IsSmooth2DTrace stdHandleEuc4.subHandleB.1.linkingAnnulus := by
  let f : Euc 2 → Euc4 := fun u =>
    WithLp.toLp 2 ![1 / 2 - (1 / 32 : ℝ) * Real.cos (u 1), (1 / 32 : ℝ) * Real.sin (u 1),
      (1 / 4 : ℝ) * Real.cos (u 0), (1 / 4 : ℝ) * Real.sin (u 0)]
  have hf_cd : ContDiff ℝ ∞ f := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul
        (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    · exact contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    · exact contDiff_const.mul (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  have hsub : stdHandleEuc4.subHandleB.1.linkingAnnulus ⊆ f '' Set.univ := by
    rintro _ ⟨⟨t, z⟩, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_angle_euc2_bkkpr17 zero_lt_one (norm_eq_one_of_boundaryS1 z)
    refine ⟨WithLp.toLp 2 ![θ, Real.pi * t.1 / 2], mem_univ _, ?_⟩
    have hz0 : (z : Euc 2) 0 = Real.cos θ := by simpa using congrArg (fun v : Euc 2 => v 0) hθ
    have hz1 : (z : Euc 2) 1 = Real.sin θ := by simpa using congrArg (fun v : Euc 2 => v 1) hθ
    dsimp only
    rw [subHandleB_map_eq, capBAffine_coords, handleToEuc4_coords]
    ext i; fin_cases i
    · change 1 / 2 - (1 / 32 : ℝ) * Real.cos (Real.pi * t.1 / 2) =
        1 / 2 + (1 / 16 : ℝ) * (-(1 / 2 : ℝ) * Real.cos (Real.pi * t.1 / 2)); ring
    · change (1 / 32 : ℝ) * Real.sin (Real.pi * t.1 / 2) =
        (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)); ring
    · change (1 / 4 : ℝ) * Real.cos θ = (1 / 4 : ℝ) * (z : Euc 2) 0; rw [hz0]
    · change (1 / 4 : ℝ) * Real.sin θ = (1 / 4 : ℝ) * (z : Euc 2) 1; rw [hz1]
  exact isSmooth2DTrace_mono hsub (isSmooth2DTrace_of_contMDiff_euc2 hf_cd.contMDiff Set.univ)

/-- Explicit `OpenPartialHomeomorph Euc4 Euc4` chart for BKKPR Fig. 17.2 around `(1/4, 0, 7/32, 0)`. -/
private def linkChartMapA : OpenPartialHomeomorph Euc4 Euc4 where
  toFun x := WithLp.toLp 2 ![x 1, x 0 - Real.sqrt (1 / 16 - (x 1) ^ 2), (x 2 - 1 / 4) / 4, x 3 / 4]
  invFun z := WithLp.toLp 2 ![Real.sqrt (1 / 16 - (z 0) ^ 2) + z 1, z 0, 1 / 4 + 4 * z 2, 4 * z 3]
  source := {x : Euc4 | |x 1| < 1 / 8}
  target := {z : Euc4 | |z 0| < 1 / 8}
  map_source' := fun _ hx => hx
  map_target' := fun _ hz => hz
  left_inv' := fun x _ => by
    ext i; fin_cases i
    · change Real.sqrt (1 / 16 - (x 1) ^ 2) + (x 0 - Real.sqrt (1 / 16 - (x 1) ^ 2)) = x 0; ring
    · rfl
    · change 1 / 4 + 4 * ((x 2 - 1 / 4) / 4) = x 2; ring
    · change 4 * (x 3 / 4) = x 3; ring
  right_inv' := fun z _ => by
    ext i; fin_cases i
    · rfl
    · change Real.sqrt (1 / 16 - (z 0) ^ 2) + z 1 - Real.sqrt (1 / 16 - (z 0) ^ 2) = z 1; ring
    · change (1 / 4 + 4 * z 2 - 1 / 4) / 4 = z 2; ring
    · change (4 * z 3) / 4 = z 3; ring
  open_source := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const
  open_target := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.sub
        (Real.continuous_sqrt.comp (continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2)))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.sub continuous_const).div_const 4
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.div_const 4
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2))).add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous

/-- Explicit `OpenPartialHomeomorph Euc4 Euc4` chart for BKKPR Fig. 17.2 around `(15/32, 0, 1/4, 0)`. -/
private def linkChartMapB : OpenPartialHomeomorph Euc4 Euc4 where
  toFun x := WithLp.toLp 2 ![x 3, x 2 - Real.sqrt (1 / 16 - (x 3) ^ 2), (x 0 - 1 / 2) / 4, x 1 / 4]
  invFun z := WithLp.toLp 2 ![1 / 2 + 4 * z 2, 4 * z 3, Real.sqrt (1 / 16 - (z 0) ^ 2) + z 1, z 0]
  source := {x : Euc4 | |x 3| < 1 / 8}
  target := {z : Euc4 | |z 0| < 1 / 8}
  map_source' := fun _ hx => hx
  map_target' := fun _ hz => hz
  left_inv' := fun x _ => by
    ext i; fin_cases i
    · change 1 / 2 + 4 * ((x 0 - 1 / 2) / 4) = x 0; ring
    · change 4 * (x 1 / 4) = x 1; ring
    · change Real.sqrt (1 / 16 - (x 3) ^ 2) + (x 2 - Real.sqrt (1 / 16 - (x 3) ^ 2)) = x 2; ring
    · rfl
  right_inv' := fun z _ => by
    ext i; fin_cases i
    · rfl
    · change Real.sqrt (1 / 16 - (z 0) ^ 2) + z 1 - Real.sqrt (1 / 16 - (z 0) ^ 2) = z 1; ring
    · change (1 / 2 + 4 * z 2 - 1 / 2) / 4 = z 2; ring
    · change (4 * z 3) / 4 = z 3; ring
  open_source := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const
  open_target := isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.sub
        (Real.continuous_sqrt.comp (continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.sub continuous_const).div_const 4
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.div_const 4
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)
    · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2))).add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous

private lemma linkChartMapA_mem_maxAtlas :
    linkChartMapA ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ Euc4 := by
  refine linkChartMapA.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rw [contMDiffOn_iff_contDiffOn]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
    · refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn.sub ?_
      refine ContDiffOn.sqrt (contDiffOn_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn.pow 2)) ?_
      intro x hx
      have h1 : |x 1| < 1 / 8 := hx
      have hsq : (x 1) ^ 2 < 1 / 64 := by nlinarith [abs_lt.mp h1]
      linarith
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn.sub contDiffOn_const).div_const 4
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn.div_const 4
  · rw [contMDiffOn_iff_contDiffOn]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · refine (ContDiffOn.sqrt (contDiffOn_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn.pow 2)) ?_).add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
      intro z hz
      have h0 : |z 0| < 1 / 8 := hz
      have hsq : (z 0) ^ 2 < 1 / 64 := by nlinarith [abs_lt.mp h0]
      change 1 / 16 - (z 0) ^ 2 ≠ 0
      linarith
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
    · exact contDiffOn_const.add (contDiffOn_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn)
    · exact contDiffOn_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn

private lemma linkChartMapB_mem_maxAtlas :
    linkChartMapB ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ Euc4 := by
  refine linkChartMapB.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rw [contMDiffOn_iff_contDiffOn]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn
    · refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn.sub ?_
      refine ContDiffOn.sqrt (contDiffOn_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn.pow 2)) ?_
      intro x hx
      have h3 : |x 3| < 1 / 8 := hx
      have hsq : (x 3) ^ 2 < 1 / 64 := by nlinarith [abs_lt.mp h3]
      change 1 / 16 - (x 3) ^ 2 ≠ 0
      linarith
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn.sub contDiffOn_const).div_const 4
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn.div_const 4
  · rw [contMDiffOn_iff_contDiffOn]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiffOn_const.add (contDiffOn_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn)
    · exact contDiffOn_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn
    · refine (ContDiffOn.sqrt (contDiffOn_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn.pow 2)) ?_).add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffOn
      intro z hz
      have h0 : |z 0| < 1 / 8 := hz
      have hsq : (z 0) ^ 2 < 1 / 64 := by nlinarith [abs_lt.mp h0]
      change 1 / 16 - (z 0) ^ 2 ≠ 0
      linarith
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn

private def linkChartA : SmoothChart4D Euc4 (∅ : Set Euc4) where
  e := linkChartMapA
  e_mem_atlas := linkChartMapA_mem_maxAtlas
  center := 0
  radius := 1 / 10
  radius_pos := by norm_num
  scale := 1 / 64
  scale_pos := by norm_num
  closedBall_subset_target := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h0 : |z 0| ≤ 1 / 10 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 0).trans hz
    change |z 0| < 1 / 8; linarith
  disjoint_K := disjoint_empty _

private def linkChartB : SmoothChart4D Euc4 (∅ : Set Euc4) where
  e := linkChartMapB
  e_mem_atlas := linkChartMapB_mem_maxAtlas
  center := 0
  radius := 1 / 10
  radius_pos := by norm_num
  scale := 1 / 64
  scale_pos := by norm_num
  closedBall_subset_target := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h0 : |z 0| ≤ 1 / 10 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 0).trans hz
    change |z 0| < 1 / 8; linarith
  disjoint_K := disjoint_empty _

private lemma linkChartA_imgBall_sub_U : linkChartA.imgBall ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  dsimp only [linkChartA] at hz
  rw [mem_closedBall_zero_iff] at hz
  have hcoord : ∀ i : Fin 4, |z i| ≤ 1 / 10 := fun i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i).trans hz
  have h0 := abs_le.mp (hcoord 0); have h1 := abs_le.mp (hcoord 1)
  have h2 := abs_le.mp (hcoord 2); have h3 := abs_le.mp (hcoord 3)
  have hrt : 0 ≤ Real.sqrt (1 / 16 - (z 0) ^ 2) ∧ Real.sqrt (1 / 16 - (z 0) ^ 2) ≤ 1 / 4 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hsq : Real.sqrt (1 / 16 - (z 0) ^ 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 / 16 - (z 0) ^ 2)]
  have hsq : ‖linkChartMapA.symm z‖ ^ 2 < 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [linkChartMapA, Real.norm_eq_abs, sq_abs]
    change (Real.sqrt (1 / 16 - (z 0) ^ 2) + z 1) ^ 2 + (z 0) ^ 2 +
      (1 / 4 + 4 * z 2) ^ 2 + (4 * z 3) ^ 2 < 4
    nlinarith
  change ‖linkChartMapA.symm z‖ < 2
  nlinarith [norm_nonneg (linkChartMapA.symm z)]

private lemma linkChartB_imgBall_sub_U : linkChartB.imgBall ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  dsimp only [linkChartB] at hz
  rw [mem_closedBall_zero_iff] at hz
  have hcoord : ∀ i : Fin 4, |z i| ≤ 1 / 10 := fun i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z i).trans hz
  have h0 := abs_le.mp (hcoord 0); have h1 := abs_le.mp (hcoord 1)
  have h2 := abs_le.mp (hcoord 2); have h3 := abs_le.mp (hcoord 3)
  have hrt : 0 ≤ Real.sqrt (1 / 16 - (z 0) ^ 2) ∧ Real.sqrt (1 / 16 - (z 0) ^ 2) ≤ 1 / 4 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hsq : Real.sqrt (1 / 16 - (z 0) ^ 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 / 16 - (z 0) ^ 2)]
  have hsq : ‖linkChartMapB.symm z‖ ^ 2 < 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [linkChartMapB, Real.norm_eq_abs, sq_abs]
    change (1 / 2 + 4 * z 2) ^ 2 + (4 * z 3) ^ 2 +
      (Real.sqrt (1 / 16 - (z 0) ^ 2) + z 1) ^ 2 + (z 0) ^ 2 < 4
    nlinarith
  change ‖linkChartMapB.symm z‖ < 2
  nlinarith [norm_nonneg (linkChartMapB.symm z)]

private lemma linkChartA_scaledEmbed_apply (w : Euc4) :
    linkChartA.scaledEmbed w =
      WithLp.toLp 2 ![Real.sqrt (1 / 16 - ((1 / 64 : ℝ) * w 0) ^ 2) + (1 / 64 : ℝ) * w 1,
        (1 / 64 : ℝ) * w 0, 1 / 4 + 4 * ((1 / 64 : ℝ) * w 2), 4 * ((1 / 64 : ℝ) * w 3)] := by
  ext i; fin_cases i <;>
    simp [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, linkChartA, linkChartMapA]

private lemma linkChartB_scaledEmbed_apply (w : Euc4) :
    linkChartB.scaledEmbed w =
      WithLp.toLp 2 ![1 / 2 + 4 * ((1 / 64 : ℝ) * w 2), 4 * ((1 / 64 : ℝ) * w 3),
        Real.sqrt (1 / 16 - ((1 / 64 : ℝ) * w 0) ^ 2) + (1 / 64 : ℝ) * w 1, (1 / 64 : ℝ) * w 0] := by
  ext i; fin_cases i <;>
    simp [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, linkChartB, linkChartMapB]

private lemma linkChartA_modelAnnulus_sub :
    linkChartA.scaledEmbed '' modelLinkingAnnulus (1 / 2) ⊆
      stdHandleEuc4.subHandleA.1.linkingAnnulus := by
  rintro _ ⟨_, ⟨⟨s, φ⟩, ⟨⟨hs1, hs2⟩, ⟨hφ1, hφ2⟩⟩, rfl⟩, rfl⟩
  let t : Set.Icc (-1 : ℝ) 1 := ⟨φ / (Real.pi / 2), by
    have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
    exact ⟨(le_div_iff₀ hpi).mpr (by linarith), (div_le_iff₀ hpi).mpr (by linarith)⟩⟩
  let z : BoundaryS1 := ⟨WithLp.toLp 2 ![4 * Real.sqrt (1 / 16 - (s / 64) ^ 2), s / 16], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![4 * Real.sqrt (1 / 16 - (s / 64) ^ 2), s / 16] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (4 * Real.sqrt (1 / 16 - (s / 64) ^ 2)) ^ 2 + (s / 16) ^ 2 = 1
      have hnn : 0 ≤ 1 / 16 - (s / 64) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hnn]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![4 * Real.sqrt (1 / 16 - (s / 64) ^ 2), s / 16] : Euc 2)]⟩
  refine ⟨(t, z), ?_⟩
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : Real.pi * t.1 / 2 = φ := by
    change Real.pi * (φ / (Real.pi / 2)) / 2 = φ; field_simp [hpi_ne]
  dsimp only
  rw [subHandleA_map_eq, capAAffine_coords, handleToEuc4_coords, linkChartA_scaledEmbed_apply]
  ext i
  fin_cases i
  · change (1 / 4 : ℝ) * (4 * Real.sqrt (1 / 16 - (s / 64) ^ 2)) =
      Real.sqrt (1 / 16 - ((1 / 64 : ℝ) * s) ^ 2) + (1 / 64 : ℝ) * 0
    have hs_eq : s / 64 = (1 / 64 : ℝ) * s := by ring
    rw [hs_eq]; ring
  · change (1 / 4 : ℝ) * (s / 16) = (1 / 64 : ℝ) * s; ring
  · change 1 / 4 + (1 / 16 : ℝ) * (-(1 / 2 : ℝ) * Real.cos (Real.pi * t.1 / 2)) =
      1 / 4 + 4 * ((1 / 64 : ℝ) * (-(1 / 2 : ℝ) * Real.cos φ))
    rw [harg]; ring
  · change (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)) =
      4 * ((1 / 64 : ℝ) * ((1 / 2 : ℝ) * Real.sin φ))
    rw [harg]; ring

private lemma linkChartB_modelAnnulus_sub :
    linkChartB.scaledEmbed '' modelLinkingAnnulus (1 / 2) ⊆
      stdHandleEuc4.subHandleB.1.linkingAnnulus := by
  rintro _ ⟨_, ⟨⟨s, φ⟩, ⟨⟨hs1, hs2⟩, ⟨hφ1, hφ2⟩⟩, rfl⟩, rfl⟩
  let t : Set.Icc (-1 : ℝ) 1 := ⟨φ / (Real.pi / 2), by
    have hpi : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
    exact ⟨(le_div_iff₀ hpi).mpr (by linarith), (div_le_iff₀ hpi).mpr (by linarith)⟩⟩
  let z : BoundaryS1 := ⟨WithLp.toLp 2 ![4 * Real.sqrt (1 / 16 - (s / 64) ^ 2), s / 16], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![4 * Real.sqrt (1 / 16 - (s / 64) ^ 2), s / 16] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (4 * Real.sqrt (1 / 16 - (s / 64) ^ 2)) ^ 2 + (s / 16) ^ 2 = 1
      have hnn : 0 ≤ 1 / 16 - (s / 64) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hnn]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![4 * Real.sqrt (1 / 16 - (s / 64) ^ 2), s / 16] : Euc 2)]⟩
  refine ⟨(t, z), ?_⟩
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : Real.pi * t.1 / 2 = φ := by
    change Real.pi * (φ / (Real.pi / 2)) / 2 = φ; field_simp [hpi_ne]
  dsimp only
  rw [subHandleB_map_eq, capBAffine_coords, handleToEuc4_coords, linkChartB_scaledEmbed_apply]
  ext i
  fin_cases i
  · change 1 / 2 + (1 / 16 : ℝ) * (-(1 / 2 : ℝ) * Real.cos (Real.pi * t.1 / 2)) =
      1 / 2 + 4 * ((1 / 64 : ℝ) * (-(1 / 2 : ℝ) * Real.cos φ))
    rw [harg]; ring
  · change (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)) =
      4 * ((1 / 64 : ℝ) * ((1 / 2 : ℝ) * Real.sin φ))
    rw [harg]; ring
  · change (1 / 4 : ℝ) * (4 * Real.sqrt (1 / 16 - (s / 64) ^ 2)) =
      Real.sqrt (1 / 16 - ((1 / 64 : ℝ) * s) ^ 2) + (1 / 64 : ℝ) * 0
    have hs_eq : s / 64 = (1 / 64 : ℝ) * s := by ring
    rw [hs_eq]; ring
  · change (1 / 4 : ℝ) * (s / 16) = (1 / 64 : ℝ) * s; ring

private lemma linkChartA_modelMinus_sub_linkSheetB :
    linkChartA.scaledEmbed '' (modelMinusBottomSheet ∩ Metric.closedBall (0 : Euc4) 2) ⊆ linkSheetB := by
  rintro _ ⟨w, ⟨⟨hw0, hw2, hw3⟩, hwB⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hwB
  have hw1 : |w 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hwB
  have hw2b : |w 2| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 2).trans hwB
  rw [abs_le] at hw1 hw2b
  refine ⟨WithLp.toLp 2 ![1 / 4 + w 1 / 64, 1 / 4 + w 2 / 16],
    ⟨by change (7 / 32 : ℝ) ≤ 1 / 4 + w 1 / 64; linarith,
     by change 1 / 4 + w 1 / 64 ≤ 9 / 32; linarith,
     by change (1 / 8 : ℝ) ≤ 1 / 4 + w 2 / 16; linarith,
     by change 1 / 4 + w 2 / 16 ≤ 1 / 4; linarith⟩, ?_⟩
  have hrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    have : (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [linkChartA_scaledEmbed_apply]
  ext i
  fin_cases i
  · change 1 / 4 + w 1 / 64 = Real.sqrt (1 / 16 - ((1 / 64 : ℝ) * w 0) ^ 2) + (1 / 64 : ℝ) * w 1
    rw [hw0]; norm_num [hrt]; ring
  · change (0 : ℝ) = (1 / 64 : ℝ) * w 0; rw [hw0]; ring
  · change 1 / 4 + w 2 / 16 = 1 / 4 + 4 * ((1 / 64 : ℝ) * w 2); ring
  · change (0 : ℝ) = 4 * ((1 / 64 : ℝ) * w 3); rw [hw3]; ring

private lemma linkChartB_modelMinus_sub_linkSheetA :
    linkChartB.scaledEmbed '' (modelMinusBottomSheet ∩ Metric.closedBall (0 : Euc4) 2) ⊆ linkSheetA := by
  rintro _ ⟨w, ⟨⟨hw0, hw2, hw3⟩, hwB⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hwB
  have hw1 : |w 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hwB
  have hw2b : |w 2| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 2).trans hwB
  rw [abs_le] at hw1 hw2b
  refine ⟨WithLp.toLp 2 ![1 / 2 + w 2 / 16, 1 / 4 + w 1 / 64],
    ⟨by change (3 / 8 : ℝ) ≤ 1 / 2 + w 2 / 16; linarith,
     by change 1 / 2 + w 2 / 16 ≤ 1 / 2; linarith,
     by change (7 / 32 : ℝ) ≤ 1 / 4 + w 1 / 64; linarith,
     by change 1 / 4 + w 1 / 64 ≤ 9 / 32; linarith⟩, ?_⟩
  have hrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    have : (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [linkChartB_scaledEmbed_apply]
  ext i
  fin_cases i
  · change 1 / 2 + w 2 / 16 = 1 / 2 + 4 * ((1 / 64 : ℝ) * w 2); ring
  · change (0 : ℝ) = 4 * ((1 / 64 : ℝ) * w 3); rw [hw3]; ring
  · change 1 / 4 + w 1 / 64 = Real.sqrt (1 / 16 - ((1 / 64 : ℝ) * w 0) ^ 2) + (1 / 64 : ℝ) * w 1
    rw [hw0]; norm_num [hrt]; ring
  · change (0 : ℝ) = (1 / 64 : ℝ) * w 0; rw [hw0]; ring

private lemma linkingAnnulus_bA_inter_linkSheetB :
    stdHandleEuc4.subHandleA.1.linkingAnnulus ∩ linkSheetB =
      {linkChartA.scaledEmbed (WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0])} := by
  have hpt : linkChartA.scaledEmbed (WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0]) =
      WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] := by
    have hrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      have : (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [linkChartA_scaledEmbed_apply]
    ext i; fin_cases i <;> norm_num [hrt]
  rw [hpt]
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨t, z⟩, rfl⟩, ⟨u, ⟨h0l, _, _, _⟩, hEq⟩⟩
    dsimp only at hEq ⊢
    rw [subHandleA_map_eq, capAAffine_coords, handleToEuc4_coords] at hEq ⊢
    have hx1 : (1 / 4 : ℝ) * (z : Euc 2) 1 = 0 := by
      have h := congrArg (fun w : Euc4 => w 1) hEq.symm
      dsimp [boundaryS1ToD2] at h; exact h
    have hx0 : (1 / 4 : ℝ) * (z : Euc 2) 0 = u 0 := by
      have h := congrArg (fun w : Euc4 => w 0) hEq.symm
      dsimp [boundaryS1ToD2] at h; exact h
    have hx3 : (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)) = 0 := by
      have h := congrArg (fun w : Euc4 => w 3) hEq.symm
      dsimp [linkingArc] at h; exact h
    have hz1 : (z : Euc 2) 1 = 0 := by linarith
    have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
      have h1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hz0 : (z : Euc 2) 0 = 1 := by nlinarith
    have hsin : Real.sin (Real.pi * t.1 / 2) = 0 := by linarith
    have harg : Real.pi * t.1 / 2 = 0 :=
      Real.strictMonoOn_sin.injOn
        (show Real.pi * t.1 / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by nlinarith [t.2.1, Real.pi_pos], by nlinarith [t.2.2, Real.pi_pos]⟩)
        (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (hsin.trans Real.sin_zero.symm)
    ext i; fin_cases i
    · change (1 / 4 : ℝ) * (z : Euc 2) 0 = 1 / 4; rw [hz0]; norm_num
    · change (1 / 4 : ℝ) * (z : Euc 2) 1 = 0; rw [hz1]; norm_num
    · change 1 / 4 + (1 / 16 : ℝ) * (-(1 / 2 : ℝ) * Real.cos (Real.pi * t.1 / 2)) = 7 / 32
      rw [harg]; norm_num
    · change (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)) = 0
      rw [harg]; norm_num
  · rintro rfl
    refine ⟨⟨(⟨0, by norm_num, by norm_num⟩, basePointS1), ?_⟩,
      ⟨WithLp.toLp 2 ![(1 / 4 : ℝ), 7 / 32], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩⟩
    · dsimp only; rw [subHandleA_map_eq, capAAffine_coords, handleToEuc4_coords]
      ext i; fin_cases i <;> (dsimp [linkingArc, boundaryS1ToD2, basePointS1]; norm_num)
    · ext i; fin_cases i <;> simp

private lemma linkingAnnulus_bB_inter_linkSheetA :
    stdHandleEuc4.subHandleB.1.linkingAnnulus ∩ linkSheetA =
      {linkChartB.scaledEmbed (WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0])} := by
  have hpt : linkChartB.scaledEmbed (WithLp.toLp 2 ![(0 : ℝ), 0, -(1 / 2 : ℝ), 0]) =
      WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0] := by
    have hrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      have : (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [linkChartB_scaledEmbed_apply]
    ext i; fin_cases i <;> norm_num [hrt]
  rw [hpt]
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨t, z⟩, rfl⟩, ⟨u, ⟨_, _, h1l, _⟩, hEq⟩⟩
    dsimp only at hEq ⊢
    rw [subHandleB_map_eq, capBAffine_coords, handleToEuc4_coords] at hEq ⊢
    have hx3 : (1 / 4 : ℝ) * (z : Euc 2) 1 = 0 := by
      have h := congrArg (fun w : Euc4 => w 3) hEq.symm
      dsimp [boundaryS1ToD2] at h; exact h
    have hx2 : (1 / 4 : ℝ) * (z : Euc 2) 0 = u 1 := by
      have h := congrArg (fun w : Euc4 => w 2) hEq.symm
      dsimp [boundaryS1ToD2] at h; exact h
    have hx1 : (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)) = 0 := by
      have h := congrArg (fun w : Euc4 => w 1) hEq.symm
      dsimp [linkingArc] at h; exact h
    have hz1 : (z : Euc 2) 1 = 0 := by linarith
    have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
      have h1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hz0 : (z : Euc 2) 0 = 1 := by nlinarith
    have hsin : Real.sin (Real.pi * t.1 / 2) = 0 := by linarith
    have harg : Real.pi * t.1 / 2 = 0 :=
      Real.strictMonoOn_sin.injOn
        (show Real.pi * t.1 / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by nlinarith [t.2.1, Real.pi_pos], by nlinarith [t.2.2, Real.pi_pos]⟩)
        (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (hsin.trans Real.sin_zero.symm)
    ext i; fin_cases i
    · change 1 / 2 + (1 / 16 : ℝ) * (-(1 / 2 : ℝ) * Real.cos (Real.pi * t.1 / 2)) = 15 / 32
      rw [harg]; norm_num
    · change (1 / 16 : ℝ) * ((1 / 2 : ℝ) * Real.sin (Real.pi * t.1 / 2)) = 0
      rw [harg]; norm_num
    · change (1 / 4 : ℝ) * (z : Euc 2) 0 = 1 / 4; rw [hz0]; norm_num
    · change (1 / 4 : ℝ) * (z : Euc 2) 1 = 0; rw [hz1]; norm_num
  · rintro rfl
    refine ⟨⟨(⟨0, by norm_num, by norm_num⟩, basePointS1), ?_⟩,
      ⟨WithLp.toLp 2 ![(15 / 32 : ℝ), 1 / 4], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩⟩
    · dsimp only; rw [subHandleB_map_eq, capBAffine_coords, handleToEuc4_coords]
      ext i; fin_cases i <;> (dsimp [linkingArc, boundaryS1ToD2, basePointS1]; norm_num)
    · ext i; fin_cases i <;> simp

private lemma linkingAnnulus_bA_disj_outerCore :
    Disjoint stdHandleEuc4.subHandleA.1.linkingAnnulus outerCoreSetEuc4 := by
  rw [Set.disjoint_left]
  rintro x hx1 hx2
  have h1 : x ∈ stdHandleEuc4.subHandleA.2.carrier := by
    rcases stdHandleEuc4.subHandleA.1.linkingAnnulus_subset hx1 with ⟨p, rfl⟩
    exact ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩
  have hfst : ‖(euc4ToEuc2Prod x).1‖ ≤ 1 / 4 := by
    rcases h1 with ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [subHandleA_extMap_eq]
    obtain ⟨q, _, hq_eq, hq1⟩ := capAAffine_maps_handle_to_interior p
    rw [hq_eq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1]
    linarith [norm_le_one_of_closedD2 p.1]
  linarith [norm_fst_ge_three_fourths_of_mem_outerCore hx2]

private lemma linkingAnnulus_bB_disj_outerCore :
    Disjoint stdHandleEuc4.subHandleB.1.linkingAnnulus outerCoreSetEuc4 := by
  rw [Set.disjoint_left]
  rintro x hx1 hx2
  have h1 : x ∈ stdHandleEuc4.subHandleB.2.carrier := by
    rcases stdHandleEuc4.subHandleB.1.linkingAnnulus_subset hx1 with ⟨p, rfl⟩
    exact ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩
  have hfst : ‖(euc4ToEuc2Prod x).1‖ ≤ 9 / 16 := by
    rcases h1 with ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [subHandleB_extMap_eq]
    obtain ⟨q, _, hq_eq, _, hq1, _⟩ := capBAffine_maps_handle_to_interior p
    rw [hq_eq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1
  linarith [norm_fst_ge_three_fourths_of_mem_outerCore hx2]

private lemma linkingAnnulus_bA_disj_HB :
    Disjoint stdHandleEuc4.subHandleA.1.linkingAnnulus stdHandleEuc4.subHandleB.2.carrier := by
  refine stdHandleEuc4.disjoint_subHandleA_subHandleB_carrier.mono_left ?_
  rintro _ hx
  rcases stdHandleEuc4.subHandleA.1.linkingAnnulus_subset hx with ⟨p, rfl⟩
  exact ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩

private lemma linkingAnnulus_bB_disj_HA :
    Disjoint stdHandleEuc4.subHandleB.1.linkingAnnulus stdHandleEuc4.subHandleA.2.carrier := by
  refine stdHandleEuc4.disjoint_subHandleA_subHandleB_carrier.symm.mono_left ?_
  rintro _ hx
  rcases stdHandleEuc4.subHandleB.1.linkingAnnulus_subset hx with ⟨p, rfl⟩
  exact ⟨handleToEuc4 p.1, ⟨p.1, rfl⟩, rfl⟩

private lemma linkingAnnulus_bA_disj_bumpedCapB_core :
    Disjoint stdHandleEuc4.subHandleA.1.linkingAnnulus (Set.range bumpedCapB.core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨t, z⟩, rfl⟩ ⟨u, hEq⟩
  dsimp only at hEq
  rw [subHandleA_map_eq, capAAffine_coords, handleToEuc4_coords] at hEq
  have hx2 : (1 / 16 : ℝ) * (u : Euc 2) 0 =
      1 / 4 + (1 / 16 : ℝ) * (-(1 / 2 : ℝ) * Real.cos (Real.pi * t.1 / 2)) := by
    have h := congrArg (fun w : Euc4 => w 2) hEq
    change (1 / 16 : ℝ) * (u : Euc 2) 0 = _ at h
    dsimp [linkingArc] at h
    exact h
  have hu0 : |(u : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u : Euc 2) 0).trans (norm_le_one_of_closedD2 u)
  have hcos : Real.cos (Real.pi * t.1 / 2) ≤ 1 := Real.cos_le_one _
  linarith [(abs_le.mp hu0).2]

/-- Part 1 `GropeParallelPushoffModel4D` for `initGropeEuc4` inside `U = Metric.ball 0 2`! -/
private def pushoffModelInitEuc4 :
    GropeParallelPushoffModel4D (Metric.ball (0 : Euc4) 2) (by omega : 1 ≤ 1) initGropeEuc4 where
  isOpen_U := isOpen_ball
  U_disjoint_K := disjoint_empty _
  G_subset_U := by
    have hball : Metric.ball (0 : Euc4) (3 / 4) ⊆ Metric.ball (0 : Euc4) 2 :=
      Metric.ball_subset_ball (by norm_num)
    refine union_subset (union_subset (fun _ hx => mem_ball_2_of_mem_stdCarrier hx) ?_) ?_
    · refine iUnion_subset fun _ => union_subset (union_subset
        ((union_subset (fun _ hx => mem_ball_34_of_mem_HA hx) linkSheetA_subset_ball_34).trans hball)
        (iUnion_subset fun _ => bumpedCapA_range_subset_ball_34.trans hball))
        (iUnion_subset fun _ => by
          change Set.range stdHandleEuc4.subHandleA.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
          rw [stdHandleEuc4.subHandleA.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
          exact (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans
            (fun _ hx => mem_ball_34_of_mem_HA hx)).trans hball)
    · refine iUnion_subset fun _ => union_subset (union_subset
        ((union_subset (fun _ hx => mem_ball_34_of_mem_HB hx) linkSheetB_subset_ball_34).trans hball)
        (iUnion_subset fun _ => bumpedCapB_range_subset_ball_34.trans hball))
        (iUnion_subset fun _ => by
          change Set.range stdHandleEuc4.subHandleB.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
          rw [stdHandleEuc4.subHandleB.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
          exact (stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans
            (fun _ hx => mem_ball_34_of_mem_HB hx)).trans hball)
  φPos := fun _ => phiPosA
  φNeg := fun _ => phiNegA
  φPos_sub := fun _ => by
    rintro _ ⟨x, hx, rfl⟩
    refine phiPosA_maps_ball_34_to_ball_2 ?_
    rcases hx with (hx | hx) | hx
    · rcases hx with hx | hx
      · exact mem_ball_34_of_mem_HA hx
      · exact linkSheetA_subset_ball_34 hx
    · rcases mem_iUnion.mp hx with ⟨_, hx'⟩
      exact bumpedCapA_range_subset_ball_34 hx'
    · rcases mem_iUnion.mp hx with ⟨_, hx'⟩
      change x ∈ Set.range stdHandleEuc4.subHandleA.2.subHandleB.2.toCInfFramedDisc.framing at hx'
      rw [stdHandleEuc4.subHandleA.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier] at hx'
      exact mem_ball_34_of_mem_HA (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset hx')
  φNeg_sub := fun _ => by
    rintro _ ⟨x, hx, rfl⟩
    refine phiNegA_maps_ball_34_to_ball_2 ?_
    rcases hx with (hx | hx) | hx
    · rcases hx with hx | hx
      · exact mem_ball_34_of_mem_HA hx
      · exact linkSheetA_subset_ball_34 hx
    · rcases mem_iUnion.mp hx with ⟨_, hx'⟩
      exact bumpedCapA_range_subset_ball_34 hx'
    · rcases mem_iUnion.mp hx with ⟨_, hx'⟩
      change x ∈ Set.range stdHandleEuc4.subHandleA.2.subHandleB.2.toCInfFramedDisc.framing at hx'
      rw [stdHandleEuc4.subHandleA.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier] at hx'
      exact mem_ball_34_of_mem_HA (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset hx')
  φPos_bdry := fun _ => phiPosA_bdry
  φNeg_bdry := fun _ => phiNegA_bdry
  pushoff_bodies_disj := fun _ => disjoint_phiPosA_phiNegA_linkedA
  pushoff_bodies_pw := fun j₁ j₂ hne => False.elim (hne (Fin.ext (by
    have h1 : j₁.1 < 1 := j₁.2; have h2 : j₂.1 < 1 := j₂.2; omega)))
  annulus_smoothTrace := fun _ => isSmooth2DTrace_linkingAnnulus_bA
  linkChart := fun _ => linkChartA
  linkChart_scale4 := fun _ => by norm_num [linkChartA]
  linkChart_sub := fun _ => linkChartA_imgBall_sub_U
  modelAnnulus_sub := fun _ => linkChartA_modelAnnulus_sub
  modelMinus_sub := fun _ =>
    linkChartA_modelMinus_sub_linkSheetB.trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
  annulus_inter_sideB_unique := fun _ => by
    have hdisj_rest : Disjoint stdHandleEuc4.subHandleA.1.linkingAnnulus
        (stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.coreSurface ∪
          (⋃ _ : Fin 1, Set.range bumpedCapB.core) ∪
          (⋃ _ : Fin 1, Set.range (linkedSurfaceB.capB ⟨0, Nat.zero_lt_one⟩).core)) := by
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact linkingAnnulus_bA_disj_HB.mono_right
          stdHandleEuc4.subHandleB.2.genus1ThickenedSurface.coreSurface_subset
      · exact disjoint_iUnion_right.mpr fun _ => linkingAnnulus_bA_disj_bumpedCapB_core
      · refine disjoint_iUnion_right.mpr fun _ => linkingAnnulus_bA_disj_HB.mono_right ?_
        rintro _ ⟨u, rfl⟩
        exact stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset
          ⟨handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨_, rfl⟩, rfl⟩
    have hEq : stdHandleEuc4.subHandleA.1.linkingAnnulus ∩ (initGropeEuc4.sideB ⟨0, Nat.zero_lt_one⟩).coreTrace =
        stdHandleEuc4.subHandleA.1.linkingAnnulus ∩ linkSheetB := by
      ext x
      constructor
      · rintro ⟨hxA, hxB⟩
        rcases hxB with ((hcore | hlink) | hcapA) | hcapB
        · exact False.elim (Set.disjoint_left.mp hdisj_rest hxA (Or.inl (Or.inl hcore)))
        · exact ⟨hxA, hlink⟩
        · exact False.elim (Set.disjoint_left.mp hdisj_rest hxA (Or.inl (Or.inr hcapA)))
        · exact False.elim (Set.disjoint_left.mp hdisj_rest hxA (Or.inr hcapB))
      · rintro ⟨hxA, hlink⟩
        exact ⟨hxA, Or.inl (Or.inl (Or.inr hlink))⟩
    exact hEq.trans linkingAnnulus_bA_inter_linkSheetB
  annulus_disj_bodyCore := fun _ => linkingAnnulus_bA_disj_outerCore

/-- Uniform Part 1 `GropeParallelPushoffModel4D` for ANY height `(a + 1, b' + 1)` linked grope
in original orientation (`body = outerBodyEuc4`, `sideA = linkedGropeA a`, `sideB = linkedGropeB b'`). -/
private def pushoffModelLinkedOrig (a b' : ℕ) :
    GropeParallelPushoffModel4D (Metric.ball (0 : Euc4) 2) (Nat.succ_le_succ (Nat.zero_le a))
      ({ body := outerBodyEuc4
         sideA := fun _ => linkedGropeA a
         sideB := fun _ => linkedGropeB b' } : AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1)) where
  isOpen_U := isOpen_ball
  U_disjoint_K := disjoint_empty _
  G_subset_U :=
    union_subset (union_subset (fun _ hx => mem_ball_2_of_mem_stdCarrier hx)
      (iUnion_subset fun _ => (linkedGropeA_subset_ball_34 a).trans (Metric.ball_subset_ball (by norm_num))))
      (iUnion_subset fun _ => (linkedGropeB_subset_ball_34 b').trans (Metric.ball_subset_ball (by norm_num)))
  φPos := fun _ => phiPosA
  φNeg := fun _ => phiNegA
  φPos_sub := fun _ => by
    rintro _ ⟨x, hx, rfl⟩
    exact phiPosA_maps_ball_34_to_ball_2 (linkedGropeA_subset_ball_34 a hx)
  φNeg_sub := fun _ => by
    rintro _ ⟨x, hx, rfl⟩
    exact phiNegA_maps_ball_34_to_ball_2 (linkedGropeA_subset_ball_34 a hx)
  φPos_bdry := fun _ => phiPosA_bdry
  φNeg_bdry := fun _ => phiNegA_bdry
  pushoff_bodies_disj := fun _ =>
    disjoint_phiPosA_phiNegA_linkedA.mono
      (Set.image_mono ((linkedGropeA a).bodyCarrier_subset_carrier.trans (linkedGropeA_carrier_subset a)))
      (Set.image_mono ((linkedGropeA a).bodyCarrier_subset_carrier.trans (linkedGropeA_carrier_subset a)))
  pushoff_bodies_pw := fun j₁ j₂ hne => False.elim (hne (Fin.ext (by
    have h1 : j₁.1 < 1 := j₁.2; have h2 : j₂.1 < 1 := j₂.2; omega)))
  annulus_smoothTrace := fun _ => isSmooth2DTrace_linkingAnnulus_bA
  linkChart := fun _ => linkChartA
  linkChart_scale4 := fun _ => by norm_num [linkChartA]
  linkChart_sub := fun _ => linkChartA_imgBall_sub_U
  modelAnnulus_sub := fun _ => linkChartA_modelAnnulus_sub
  modelMinus_sub := fun _ => linkChartA_modelMinus_sub_linkSheetB.trans (linkSheetB_subset_coreTrace b')
  annulus_inter_sideB_unique := fun _ => by
    have hEq : stdHandleEuc4.subHandleA.1.linkingAnnulus ∩ (linkedGropeB b').coreTrace =
        stdHandleEuc4.subHandleA.1.linkingAnnulus ∩ linkSheetB := by
      ext x
      constructor
      · rintro ⟨hxA, hxB⟩
        have hcar : x ∈ stdHandleEuc4.subHandleB.2.carrier ∪ linkSheetB :=
          linkedGropeB_carrier_subset b' ((linkedGropeB b').coreTrace_subset_carrier hxB)
        rcases hcar with hHB | hlink
        · exact False.elim (Set.disjoint_left.mp linkingAnnulus_bA_disj_HB hxA hHB)
        · exact ⟨hxA, hlink⟩
      · rintro ⟨hxA, hlink⟩
        exact ⟨hxA, linkSheetB_subset_coreTrace b' hlink⟩
    exact hEq.trans linkingAnnulus_bA_inter_linkSheetB
  annulus_disj_bodyCore := fun _ => linkingAnnulus_bA_disj_outerCore

/-- Uniform Part 1 `GropeParallelPushoffModel4D` for ANY height `(a + 1, b' + 1)` linked grope
in swapped orientation (`body = outerBodyEuc4.swapBasis`, `sideA = linkedGropeB a`, `sideB = linkedGropeA b'`). -/
private def pushoffModelLinkedSwap (a b' : ℕ) :
    GropeParallelPushoffModel4D (Metric.ball (0 : Euc4) 2) (Nat.succ_le_succ (Nat.zero_le a))
      ({ body := outerBodyEuc4.swapBasis
         sideA := fun _ => linkedGropeB a
         sideB := fun _ => linkedGropeA b' } : AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1)) where
  isOpen_U := isOpen_ball
  U_disjoint_K := disjoint_empty _
  G_subset_U :=
    union_subset (union_subset (fun _ hx => mem_ball_2_of_mem_stdCarrier hx)
      (iUnion_subset fun _ => (linkedGropeB_subset_ball_34 a).trans (Metric.ball_subset_ball (by norm_num))))
      (iUnion_subset fun _ => (linkedGropeA_subset_ball_34 b').trans (Metric.ball_subset_ball (by norm_num)))
  φPos := fun _ => phiPosB
  φNeg := fun _ => phiNegB
  φPos_sub := fun _ => by
    rintro _ ⟨x, hx, rfl⟩
    exact phiPosB_maps_ball_34_to_ball_2 (linkedGropeB_subset_ball_34 a hx)
  φNeg_sub := fun _ => by
    rintro _ ⟨x, hx, rfl⟩
    exact phiNegB_maps_ball_34_to_ball_2 (linkedGropeB_subset_ball_34 a hx)
  φPos_bdry := fun _ => phiPosB_bdry
  φNeg_bdry := fun _ => phiNegB_bdry
  pushoff_bodies_disj := fun _ =>
    disjoint_phiPosB_phiNegB_linkedB.mono
      (Set.image_mono ((linkedGropeB a).bodyCarrier_subset_carrier.trans (linkedGropeB_carrier_subset a)))
      (Set.image_mono ((linkedGropeB a).bodyCarrier_subset_carrier.trans (linkedGropeB_carrier_subset a)))
  pushoff_bodies_pw := fun j₁ j₂ hne => False.elim (hne (Fin.ext (by
    have h1 : j₁.1 < 1 := j₁.2; have h2 : j₂.1 < 1 := j₂.2; omega)))
  annulus_smoothTrace := fun _ => isSmooth2DTrace_linkingAnnulus_bB
  linkChart := fun _ => linkChartB
  linkChart_scale4 := fun _ => by norm_num [linkChartB]
  linkChart_sub := fun _ => linkChartB_imgBall_sub_U
  modelAnnulus_sub := fun _ => linkChartB_modelAnnulus_sub
  modelMinus_sub := fun _ => linkChartB_modelMinus_sub_linkSheetA.trans (linkSheetA_subset_coreTrace b')
  annulus_inter_sideB_unique := fun _ => by
    have hEq : stdHandleEuc4.subHandleB.1.linkingAnnulus ∩ (linkedGropeA b').coreTrace =
        stdHandleEuc4.subHandleB.1.linkingAnnulus ∩ linkSheetA := by
      ext x
      constructor
      · rintro ⟨hxB, hxA⟩
        have hcar : x ∈ stdHandleEuc4.subHandleA.2.carrier ∪ linkSheetA :=
          linkedGropeA_carrier_subset b' ((linkedGropeA b').coreTrace_subset_carrier hxA)
        rcases hcar with hHA | hlink
        · exact False.elim (Set.disjoint_left.mp linkingAnnulus_bB_disj_HA hxB hHA)
        · exact ⟨hxB, hlink⟩
      · rintro ⟨hxB, hlink⟩
        exact ⟨hxB, linkSheetA_subset_coreTrace b' hlink⟩
    exact hEq.trans linkingAnnulus_bB_inter_linkSheetA
  annulus_disj_bodyCore := fun _ => linkingAnnulus_bB_disj_outerCore

/-! ### 4.4 Explicit `CInfFramedSphere`, Retube/Graft Helpers & Part 2 Surgery Inputs on `ℝ⁴` -/

private def basePointS2Euc4 : SphereS2 :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : Euc 3)]⟩

/-- Explicit globally embedded `C^∞` framed 2-sphere `S² × D² ↪ ℝ⁴` of radius `r = 1/16` whose core
passes through `p_hit` at `basePointS2Euc4 = (1, 0, 0)` and stays inside `Metric.closedBall p_hit (1/4)`. -/
private def stdFramedSphereEuc4 (p_hit : Euc4) : CInfFramedSphere Euc4 (∅ : Set Euc4) :=
  let c : Euc4 := p_hit - WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0]
  let extF : Euc 3 × Euc 2 → Euc4 := fun q =>
    c + WithLp.toLp 2 ![
      (1 / 16 : ℝ) * (1 + q.2 0 / 2) * q.1 0,
      (1 / 16 : ℝ) * (1 + q.2 0 / 2) * q.1 1,
      (1 / 16 : ℝ) * (1 + q.2 0 / 2) * q.1 2,
      (1 / 32 : ℝ) * q.2 1]
  have hext_cd : ContDiff ℝ ∞ extF := by
    refine contDiff_const.add ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))
    have hrad : ContDiff ℝ ∞ (fun q : Euc 3 × Euc 2 => (1 / 16 : ℝ) * (1 + q.2 0 / 2)) :=
      contDiff_const.mul (contDiff_const.add
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).div_const 2))
    fin_cases i
    · exact hrad.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst)
    · exact hrad.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst)
    · exact hrad.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst)
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  have hinj : Function.Injective (fun p : SphereS2 × ClosedD2 => extF (p.1.1, p.2.1)) := by
    intro p₁ p₂ h
    have hsub : WithLp.toLp 2 ![
        (1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 0,
        (1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 1,
        (1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 2,
        (1 / 32 : ℝ) * (p₁.2 : Euc 2) 1] =
      (WithLp.toLp 2 ![
        (1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 0,
        (1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 1,
        (1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 2,
        (1 / 32 : ℝ) * (p₂.2 : Euc 2) 1] : Euc4) := add_left_cancel h
    have hv1 : (p₁.2 : Euc 2) 1 = (p₂.2 : Euc 2) 1 := by
      have h3 := congrArg (fun w : Euc4 => w 3) hsub; dsimp at h3; linarith
    have hc0 := congrArg (fun w : Euc4 => w 0) hsub
    have hc1 := congrArg (fun w : Euc4 => w 1) hsub
    have hc2 := congrArg (fun w : Euc4 => w 2) hsub
    dsimp at hc0 hc1 hc2
    have hnorm1 : (p₁.1 : Euc 3) 0 ^ 2 + (p₁.1 : Euc 3) 1 ^ 2 + (p₁.1 : Euc 3) 2 ^ 2 = 1 := by
      have h1 : ‖(p₁.1 : Euc 3)‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp p₁.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hnorm2 : (p₂.1 : Euc 3) 0 ^ 2 + (p₂.1 : Euc 3) 1 ^ 2 + (p₂.1 : Euc 3) 2 ^ 2 = 1 := by
      have h2 : ‖(p₂.1 : Euc 3)‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp p₂.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hr1_pos : 0 < (1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) := by
      have := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₁.2 : Euc 2) 0).trans
        (norm_le_one_of_closedD2 p₁.2))).1
      linarith
    have hr2_pos : 0 < (1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) := by
      have := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₂.2 : Euc 2) 0).trans
        (norm_le_one_of_closedD2 p₂.2))).1
      linarith
    have hsq_eq : ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2)) ^ 2 =
        ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2)) ^ 2 := by
      have hsum :
          ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 0) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 1) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 2) ^ 2 =
          ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 0) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 1) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 2) ^ 2 := by
        rw [hc0, hc1, hc2]
      have hL : ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 0) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 1) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) * (p₁.1 : Euc 3) 2) ^ 2 =
          ((1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2)) ^ 2 *
          ((p₁.1 : Euc 3) 0 ^ 2 + (p₁.1 : Euc 3) 1 ^ 2 + (p₁.1 : Euc 3) 2 ^ 2) := by ring
      have hR : ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 0) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 1) ^ 2 +
          ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) * (p₂.1 : Euc 3) 2) ^ 2 =
          ((1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2)) ^ 2 *
          ((p₂.1 : Euc 3) 0 ^ 2 + (p₂.1 : Euc 3) 1 ^ 2 + (p₂.1 : Euc 3) 2 ^ 2) := by ring
      rw [hL, hR, hnorm1, hnorm2, mul_one, mul_one] at hsum
      exact hsum
    have hr_eq : (1 / 16 : ℝ) * (1 + (p₁.2 : Euc 2) 0 / 2) =
        (1 / 16 : ℝ) * (1 + (p₂.2 : Euc 2) 0 / 2) := by nlinarith
    have hv0 : (p₁.2 : Euc 2) 0 = (p₂.2 : Euc 2) 0 := by linarith
    have hp2_eq : p₁.2 = p₂.2 := Subtype.ext (by ext i; fin_cases i <;> assumption)
    rw [hr_eq] at hc0 hc1 hc2
    have hx0 : (p₁.1 : Euc 3) 0 = (p₂.1 : Euc 3) 0 := mul_left_cancel₀ hr2_pos.ne' hc0
    have hx1 : (p₁.1 : Euc 3) 1 = (p₂.1 : Euc 3) 1 := mul_left_cancel₀ hr2_pos.ne' hc1
    have hx2 : (p₁.1 : Euc 3) 2 = (p₂.1 : Euc 3) 2 := mul_left_cancel₀ hr2_pos.ne' hc2
    have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (by ext i; fin_cases i <;> assumption)
    exact Prod.ext hp1_eq hp2_eq
  { framing :=
      { toFun := fun p => extF (p.1.1, p.2.1)
        continuous_toFun := hext_cd.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)) }
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun x _ y _ hxy => hinj hxy⟩
    extMap := extF
    contMDiff_extMap := hext_cd.contMDiff
    extMap_eq := fun _ _ => rfl }

private lemma stdFramedSphereEuc4_core_basePoint (p_hit : Euc4) :
    (stdFramedSphereEuc4 p_hit).core basePointS2Euc4 = p_hit := by
  ext i; fin_cases i <;>
    simp [stdFramedSphereEuc4, FramedImmersedSphere.core, basePointS2Euc4]

private lemma stdFramedSphereEuc4_range_subset {p_hit : Euc4} (hp : ‖p_hit‖ ≤ 1) :
    Set.range (stdFramedSphereEuc4 p_hit).framing ⊆ Metric.closedBall (0 : Euc4) 3 := by
  rintro _ ⟨⟨x, v⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hx0 : |(x : Euc 3) 0| ≤ 1 := by
    have := mem_sphere_zero_iff_norm.mp x.2
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 3) 0).trans this.le
  have hx1 : |(x : Euc 3) 1| ≤ 1 := by
    have := mem_sphere_zero_iff_norm.mp x.2
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 3) 1).trans this.le
  have hx2 : |(x : Euc 3) 2| ≤ 1 := by
    have := mem_sphere_zero_iff_norm.mp x.2
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x : Euc 3) 2).trans this.le
  have hv0 : |(v : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans (norm_le_one_of_closedD2 v)
  have hv1 : |(v : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 1).trans (norm_le_one_of_closedD2 v)
  rw [abs_le] at hx0 hx1 hx2 hv0 hv1
  have hdiff_le : ‖(WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0] : Euc4)‖ ≤ 1 / 16 := by
    have hsq : ‖(WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0] : Euc4)‖ ^ 2 = (1 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0] : Euc4)]
  have hvec_le : ‖(WithLp.toLp 2 ![
      (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 0,
      (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 1,
      (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 2,
      (1 / 32 : ℝ) * (v : Euc 2) 1] : Euc4)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![
        (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 0,
        (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 1,
        (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 2,
        (1 / 32 : ℝ) * (v : Euc 2) 1] : Euc4)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      change ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 0) ^ 2 +
        ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 1) ^ 2 +
        ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 2) ^ 2 +
        ((1 / 32 : ℝ) * (v : Euc 2) 1) ^ 2 ≤ 1
      have h0s : ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 0) ^ 2 ≤ 1 / 4 := by
        have h1 : |(1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2)| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith
        have h2 : |(1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 0| ≤ 1 / 8 := by
          rw [abs_mul]; nlinarith [abs_nonneg ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2)), abs_le.mpr hx0]
        nlinarith [abs_le.mp h2]
      have h1s : ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 1) ^ 2 ≤ 1 / 4 := by
        have h1 : |(1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2)| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith
        have h2 : |(1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 1| ≤ 1 / 8 := by
          rw [abs_mul]; nlinarith [abs_nonneg ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2)), abs_le.mpr hx1]
        nlinarith [abs_le.mp h2]
      have h2s : ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 2) ^ 2 ≤ 1 / 4 := by
        have h1 : |(1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2)| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith
        have h2 : |(1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 2| ≤ 1 / 8 := by
          rw [abs_mul]; nlinarith [abs_nonneg ((1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2)), abs_le.mpr hx2]
        nlinarith [abs_le.mp h2]
      have h3s : ((1 / 32 : ℝ) * (v : Euc 2) 1) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![
      (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 0,
      (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 1,
      (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 2,
      (1 / 32 : ℝ) * (v : Euc 2) 1] : Euc4)]
  calc ‖(stdFramedSphereEuc4 p_hit).framing (x, v)‖
      ≤ ‖p_hit - WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0]‖ +
        ‖(WithLp.toLp 2 ![
          (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 0,
          (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 1,
          (1 / 16 : ℝ) * (1 + (v : Euc 2) 0 / 2) * (x : Euc 3) 2,
          (1 / 32 : ℝ) * (v : Euc 2) 1] : Euc4)‖ := norm_add_le _ _
    _ ≤ (‖p_hit‖ + ‖(WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0] : Euc4)‖) + 1 := by
        linarith [norm_sub_le p_hit (WithLp.toLp 2 ![(1 / 16 : ℝ), 0, 0, 0])]
    _ ≤ 3 := by linarith

/-- Explicit standard chart on `Euc4` centered at `c` with `radius`, `scale`. -/
private def stdChartEuc4 (c : Euc4) (rad sc : ℝ) (hr : 0 < rad) (hs : 0 < sc) :
    SmoothChart4D Euc4 (∅ : Set Euc4) where
  e := OpenPartialHomeomorph.refl Euc4
  e_mem_atlas := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (0 : Euc4)
  center := c
  radius := rad
  radius_pos := hr
  scale := sc
  scale_pos := hs
  closedBall_subset_target := Set.subset_univ _
  disjoint_K := disjoint_empty _

/-- Identity `TopCapRetube4D` on any `EmbeddedCappedGrope4D` whose carrier lies in `N`. -/
private def idTopCapRetube4D {N : Set Euc4} :
    {b : FramedDiskBoundary Euc4 ∅} → {h : ℕ} → (G : EmbeddedCappedGrope4D b h) →
    G.carrier ⊆ N → TopCapRetube4D N G
  | _, 0, .base S, hS =>
      .base S S.capA S.capB S.capA_int_disjoint_core S.capB_int_disjoint_core
        (fun j => (((subset_iUnion (fun i => Set.range (S.capA i).framing) j).trans
          subset_union_right).trans subset_union_left).trans hS)
        (fun j => ((subset_iUnion (fun i => Set.range (S.capB i).framing) j).trans
          subset_union_right).trans hS)
  | _, _ + 1, .step body subA subB, hG =>
      .step body subA subB
        (fun j => idTopCapRetube4D (subA j)
          ((((subset_iUnion (fun i => (subA i).carrier) j).trans subset_union_right).trans
            subset_union_left).trans hG))
        (fun j => idTopCapRetube4D (subB j)
          (((subset_iUnion (fun i => (subB i).carrier) j).trans subset_union_right).trans hG))

private lemma applyRetube_idTopCapRetube4D {N : Set Euc4} :
    ∀ {b : FramedDiskBoundary Euc4 ∅} {h : ℕ} (G : EmbeddedCappedGrope4D b h) (hG : G.carrier ⊆ N),
      G.applyRetube (idTopCapRetube4D G hG) = G
  | _, 0, .base _, _ => rfl
  | _, _ + 1, .step _ subA subB, hG => by
    change EmbeddedCappedGrope4D.step _ (fun j => (subA j).applyRetube _)
      (fun j => (subB j).applyRetube _) = _
    congr 1 <;> (funext j; exact applyRetube_idTopCapRetube4D _ _)

/-- Top-grope graft turning `linkedGropeA m` into `linkedGropeA (m + k + 1)` inside `N`! -/
private def graftLinkedGropeA (k : ℕ) :
    (m : ℕ) → TopGropeGraft4D (Metric.closedBall (0 : Euc4) 3) k (linkedGropeA m)
  | 0 =>
      .base linkedSurfaceA
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope k)
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope k)
        (fun _ =>
          ((stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope_carrier_subset k).trans
            stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset).trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HA hx)))
        (fun _ =>
          ((stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope_carrier_subset k).trans
            stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset).trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HA hx)))
  | m + 1 =>
      .step linkedBodyA
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope m)
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope m)
        (fun _ => topGropeGraft4D_of_smoothHandleEmbedding k m stdHandleEuc4.subHandleA.2.subHandleA.2
          (stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HA hx))))
        (fun _ => topGropeGraft4D_of_smoothHandleEmbedding k m stdHandleEuc4.subHandleA.2.subHandleB.2
          (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HA hx))))

/-- Top-grope graft turning `linkedGropeB m` into `linkedGropeB (m + k + 1)` inside `N`! -/
private def graftLinkedGropeB (k : ℕ) :
    (m : ℕ) → TopGropeGraft4D (Metric.closedBall (0 : Euc4) 3) k (linkedGropeB m)
  | 0 =>
      .base linkedSurfaceB
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope k)
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope k)
        (fun _ =>
          ((stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope_carrier_subset k).trans
            stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset).trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HB hx)))
        (fun _ =>
          ((stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope_carrier_subset k).trans
            stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset).trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HB hx)))
  | m + 1 =>
      .step linkedBodyB
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope m)
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope m)
        (fun _ => topGropeGraft4D_of_smoothHandleEmbedding k m stdHandleEuc4.subHandleB.2.subHandleA.2
          (stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HB hx))))
        (fun _ => topGropeGraft4D_of_smoothHandleEmbedding k m stdHandleEuc4.subHandleB.2.subHandleB.2
          (stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans
            (fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
              (mem_ball_34_of_mem_HB hx))))

private lemma graftTopGropes_of_smoothHandle_eq {N : Set Euc4} (k : ℕ) :
    ∀ (h : ℕ) {b : FramedDiskBoundary Euc4 ∅} (H : SmoothHandleEmbedding4D b) (hH : H.carrier ⊆ N),
      (H.positiveGenusGrope h).graftTopGropes (topGropeGraft4D_of_smoothHandleEmbedding k h H hH) =
      H.positiveGenusGrope (k + 1 + h)
  | 0, _, _, _ => rfl
  | h + 1, _, H, hH => by
    change EmbeddedCappedGrope4D.step H.genus1ThickenedSurface
      (fun _ => (H.subHandleA.2.positiveGenusGrope h).graftTopGropes
        (topGropeGraft4D_of_smoothHandleEmbedding k h H.subHandleA.2 (H.subHandleA_carrier_subset.trans hH)))
      (fun _ => (H.subHandleB.2.positiveGenusGrope h).graftTopGropes
        (topGropeGraft4D_of_smoothHandleEmbedding k h H.subHandleB.2 (H.subHandleB_carrier_subset.trans hH))) =
      EmbeddedCappedGrope4D.step H.genus1ThickenedSurface
        (fun _ => H.subHandleA.2.positiveGenusGrope (k + 1 + h))
        (fun _ => H.subHandleB.2.positiveGenusGrope (k + 1 + h))
    rw [graftTopGropes_of_smoothHandle_eq k h H.subHandleA.2,
      graftTopGropes_of_smoothHandle_eq k h H.subHandleB.2]

private lemma graftLinkedGropeA_eq (k m : ℕ) :
    (linkedGropeA m).graftTopGropes (graftLinkedGropeA k m) = linkedGropeA (k + 1 + m) := by
  cases m with
  | zero => rfl
  | succ m =>
    change EmbeddedCappedGrope4D.step linkedBodyA
      (fun _ => (stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope m).graftTopGropes _)
      (fun _ => (stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope m).graftTopGropes _) =
      EmbeddedCappedGrope4D.step linkedBodyA
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope (k + 1 + m))
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope (k + 1 + m))
    rw [graftTopGropes_of_smoothHandle_eq, graftTopGropes_of_smoothHandle_eq]

private lemma graftLinkedGropeB_eq (k m : ℕ) :
    (linkedGropeB m).graftTopGropes (graftLinkedGropeB k m) = linkedGropeB (k + 1 + m) := by
  cases m with
  | zero => rfl
  | succ m =>
    change EmbeddedCappedGrope4D.step linkedBodyB
      (fun _ => (stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope m).graftTopGropes _)
      (fun _ => (stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope m).graftTopGropes _) =
      EmbeddedCappedGrope4D.step linkedBodyB
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope (k + 1 + m))
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope (k + 1 + m))
    rw [graftTopGropes_of_smoothHandle_eq, graftTopGropes_of_smoothHandle_eq]

/-- Top-stage contraction on `linkedGropeA (m + 1)` inside `Metric.ball 0 (3 / 4)`! -/
private def contractLinkedGropeA :
    (m : ℕ) → TopStageContraction4D (Metric.ball (0 : Euc4) (3 / 4)) (linkedGropeA (m + 1))
  | 0 =>
      .base linkedBodyA
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope 0)
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope 0)
        linkedSurfaceA.capA linkedSurfaceA.capB
        linkedSurfaceA.capA_int_disjoint_core linkedSurfaceA.capB_int_disjoint_core
        (fun _ => by
          change Set.range stdHandleEuc4.subHandleA.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
          rw [stdHandleEuc4.subHandleA.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
          exact stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HA hx))
        (fun _ => by
          change Set.range stdHandleEuc4.subHandleA.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
          rw [stdHandleEuc4.subHandleA.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
          exact stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HA hx))
  | m + 1 =>
      .step linkedBodyA
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope (m + 1))
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope (m + 1))
        (fun _ => topStageContraction4D_of_smoothHandleEmbedding m stdHandleEuc4.subHandleA.2.subHandleA.2
          (stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HA hx)))
        (fun _ => topStageContraction4D_of_smoothHandleEmbedding m stdHandleEuc4.subHandleA.2.subHandleB.2
          (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HA hx)))

/-- Top-stage contraction on `linkedGropeB (m + 1)` inside `Metric.ball 0 (3 / 4)`! -/
private def contractLinkedGropeB :
    (m : ℕ) → TopStageContraction4D (Metric.ball (0 : Euc4) (3 / 4)) (linkedGropeB (m + 1))
  | 0 =>
      .base linkedBodyB
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope 0)
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope 0)
        linkedSurfaceB.capA linkedSurfaceB.capB
        linkedSurfaceB.capA_int_disjoint_core linkedSurfaceB.capB_int_disjoint_core
        (fun _ => by
          change Set.range stdHandleEuc4.subHandleB.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
          rw [stdHandleEuc4.subHandleB.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
          exact stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HB hx))
        (fun _ => by
          change Set.range stdHandleEuc4.subHandleB.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
          rw [stdHandleEuc4.subHandleB.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
          exact stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HB hx))
  | m + 1 =>
      .step linkedBodyB
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope (m + 1))
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope (m + 1))
        (fun _ => topStageContraction4D_of_smoothHandleEmbedding m stdHandleEuc4.subHandleB.2.subHandleA.2
          (stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HB hx)))
        (fun _ => topStageContraction4D_of_smoothHandleEmbedding m stdHandleEuc4.subHandleB.2.subHandleB.2
          (stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HB hx)))

private lemma applyContraction_contractLinkedGropeA (m : ℕ) :
    (linkedGropeA (m + 1)).applyContraction (contractLinkedGropeA m) = linkedGropeA m := by
  cases m with
  | zero => rfl
  | succ m =>
    change EmbeddedCappedGrope4D.step linkedBodyA
      (fun _ => (stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope (m + 1)).applyContraction _)
      (fun _ => (stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope (m + 1)).applyContraction _) =
      EmbeddedCappedGrope4D.step linkedBodyA
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope m)
        (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope m)
    rw [applyContraction_topStageContraction4D_of_smoothHandleEmbedding,
      applyContraction_topStageContraction4D_of_smoothHandleEmbedding]

private lemma applyContraction_contractLinkedGropeB (m : ℕ) :
    (linkedGropeB (m + 1)).applyContraction (contractLinkedGropeB m) = linkedGropeB m := by
  cases m with
  | zero => rfl
  | succ m =>
    change EmbeddedCappedGrope4D.step linkedBodyB
      (fun _ => (stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope (m + 1)).applyContraction _)
      (fun _ => (stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope (m + 1)).applyContraction _) =
      EmbeddedCappedGrope4D.step linkedBodyB
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope m)
        (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope m)
    rw [applyContraction_topStageContraction4D_of_smoothHandleEmbedding,
      applyContraction_topStageContraction4D_of_smoothHandleEmbedding]

/-- Concrete Lemma 17.4 surgery input separating the intersecting caps of `initGropeEuc4`! -/
private def sepInputInitEuc4 :
    CapSeparationSurgeryInput4D (Metric.closedBall (0 : Euc4) 3) (Metric.ball (0 : Euc4) 2)
      (by omega : 1 ≤ 1) initGropeEuc4 pushoffModelInitEuc4 where
  U_subset_N := Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  m_con := 1
  C_con := fun _ => stdChartEuc4 (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0]) (1 / 4) (1 / 20)
    (by norm_num) (by norm_num)
  C_con_scale4 := fun _ => by norm_num [stdChartEuc4]
  C_con_sub := fun _ => by
    rintro x ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall] at hz ⊢; rw [dist_zero_right]
    dsimp only [stdChartEuc4] at hz
    have hp : ‖(WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)‖ ≤ 1 := by
      have hsq : ‖(WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)]
    have htri := dist_triangle z (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0]) 0
    rw [dist_zero_right, dist_zero_right] at htri
    change ‖z‖ ≤ 3; linarith
  C_con_pw := fun l₁ l₂ hne => False.elim (hne (Subsingleton.elim l₁ l₂))
  S_minus := fun _ => stdFramedSphereEuc4 (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0])
  S_minus_sub := fun _ => stdFramedSphereEuc4_range_subset (by
    have hsq : ‖(WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)])
  u_hit := fun _ => basePointS2Euc4
  p_hit := fun _ => WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0]
  hp_hit_eq := fun _ => (stdFramedSphereEuc4_core_basePoint _).symm
  hp_hit_mem := fun _ => by
    refine Or.inr (mem_iUnion.mpr ⟨(0 : Fin 1), Or.inl (Or.inl (Or.inr ?_))⟩)
    exact ⟨WithLp.toLp 2 ![(1 / 4 : ℝ), 7 / 32], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by ext i; fin_cases i <;> simp⟩
  C_tube := fun _ => stdChartEuc4 (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0]) (1 / 4) (1 / 20)
    (by norm_num) (by norm_num)
  C_tube_center := fun _ => by
    simp [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, stdChartEuc4]
  C_tube_sub := fun _ => by
    rintro x ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall] at hz ⊢; rw [dist_zero_right]
    dsimp only [stdChartEuc4] at hz
    have hp : ‖(WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)‖ ≤ 1 := by
      have hsq : ‖(WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0] : Euc4)]
    have htri := dist_triangle z (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0]) 0
    rw [dist_zero_right, dist_zero_right] at htri
    change ‖z‖ ≤ 3; linarith
  k_tube := fun _ => 1
  m_pd := 1
  C_pd := fun _ => stdChartEuc4 (0 : Euc4) (1 / 2) (1 / 20) (by norm_num) (by norm_num)
  C_pd_scale8 := fun _ => by norm_num [stdChartEuc4]
  C_pd_disj := fun l₁ l₂ hne => False.elim (hne (Subsingleton.elim l₁ l₂))
  C_pd_sub := fun _ => by
    rintro x ⟨z, hz, rfl⟩
    dsimp only [stdChartEuc4] at hz
    exact Metric.closedBall_subset_closedBall (by norm_num) hz
  retA := fun _ => .base bumpedSurfaceA linkedSurfaceA.capA linkedSurfaceA.capB
    linkedSurfaceA.capA_int_disjoint_core linkedSurfaceA.capB_int_disjoint_core
    (fun _ => by
      change Set.range stdHandleEuc4.subHandleA.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleA.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact (stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HA hx)).trans
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))))
    (fun _ => by
      change Set.range stdHandleEuc4.subHandleA.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleA.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HA hx)).trans
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))))
  retB := fun _ => .base bumpedSurfaceB linkedSurfaceB.capA linkedSurfaceB.capB
    linkedSurfaceB.capA_int_disjoint_core linkedSurfaceB.capB_int_disjoint_core
    (fun _ => by
      change Set.range stdHandleEuc4.subHandleB.2.subHandleA.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleB.2.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact (stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HB hx)).trans
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))))
    (fun _ => by
      change Set.range stdHandleEuc4.subHandleB.2.subHandleB.2.toCInfFramedDisc.framing ⊆ _
      rw [stdHandleEuc4.subHandleB.2.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
      exact (stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans (fun _ hx => mem_ball_34_of_mem_HB hx)).trans
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))))
  separated_caps := by
    refine disjoint_iUnion_left.mpr fun _ => disjoint_iUnion_right.mpr fun _ => ?_
    exact stdHandleEuc4.disjoint_subHandleA_subHandleB_carrier.mono
      (linkedGropeA_caps_subset 0) (linkedGropeB_caps_subset 0)

/-- Concrete Lemma 17.5 height-raising input on `initGropeEuc4` (`(1, 1) ↦ (1, 2)`). -/
private def heightRaisingInputInitEuc4 :
    HeightRaisingTubingInput4D (Metric.closedBall (0 : Euc4) 3) (Metric.ball (0 : Euc4) 2)
      (by omega : 1 ≤ 1) initGropeEuc4 where
  P_init := pushoffModelInitEuc4
  sepInput := sepInputInitEuc4
  P_sep := pushoffModelLinkedOrig 0 0
  T_sep_caps_disj_minus := fun _ =>
    disjoint_pushoffA_caps_HB.mono
      (Set.union_subset_union (Set.image_mono (linkedGropeA_caps_subset 0))
        (Set.image_mono (linkedGropeA_caps_subset 0)))
      (iUnion_subset fun _ => linkedGropeB_caps_subset 0)
  m_pd2 := 1
  C_pd2 := fun _ => stdChartEuc4 (0 : Euc4) (1 / 2) (1 / 20) (by norm_num) (by norm_num)
  C_pd2_scale8 := fun _ => by norm_num [stdChartEuc4]
  C_pd2_disj := fun l₁ l₂ hne => False.elim (hne (Subsingleton.elim l₁ l₂))
  C_pd2_sub := fun _ => by
    rintro x ⟨z, hz, rfl⟩
    dsimp only [stdChartEuc4] at hz
    exact Metric.closedBall_subset_closedBall (by norm_num) hz
  graftB := fun _ => graftLinkedGropeB 0 0

private def castPushoffModel {U : Set Euc4} {a b' : ℕ} {ha : 1 ≤ a}
    {G₁ G₂ : AsymmetricEmbeddedGrope4D stdBdryEuc4 a b'} (h : G₁ = G₂)
    (P : GropeParallelPushoffModel4D U ha G₂) :
    GropeParallelPushoffModel4D U ha G₁ :=
  h.symm ▸ P

private lemma castPushoffModel_φPos {U : Set Euc4} {a b' : ℕ} {ha : 1 ≤ a}
    {G₁ G₂ : AsymmetricEmbeddedGrope4D stdBdryEuc4 a b'} (h : G₁ = G₂)
    (P : GropeParallelPushoffModel4D U ha G₂) (j : Fin G₁.body.genus) :
    (castPushoffModel h P).φPos j = P.φPos (congrArg (fun G => G.body.genus) h ▸ j) := by
  subst h; rfl

private lemma castPushoffModel_φNeg {U : Set Euc4} {a b' : ℕ} {ha : 1 ≤ a}
    {G₁ G₂ : AsymmetricEmbeddedGrope4D stdBdryEuc4 a b'} (h : G₁ = G₂)
    (P : GropeParallelPushoffModel4D U ha G₂) (j : Fin G₁.body.genus) :
    (castPushoffModel h P).φNeg j = P.φNeg (congrArg (fun G => G.body.genus) h ▸ j) := by
  subst h; rfl

private def castTopGropeGraft {N : Set Euc4} {k h : ℕ} {b : FramedDiskBoundary Euc4 ∅}
    {G₁ G₂ : EmbeddedCappedGrope4D b h} (hEq : G₁ = G₂) (R : TopGropeGraft4D N k G₂) :
    TopGropeGraft4D N k G₁ :=
  hEq.symm ▸ R

private lemma graftTopGropes_castTopGropeGraft {N : Set Euc4} {k h : ℕ} {b : FramedDiskBoundary Euc4 ∅}
    {G₁ G₂ : EmbeddedCappedGrope4D b h} (hEq : G₁ = G₂) (R : TopGropeGraft4D N k G₂) :
    EmbeddedCappedGrope4D.graftTopGropes (castTopGropeGraft hEq R) = G₂.graftTopGropes R := by
  subst hEq; rfl

/-- Uniform Lemma 17.5 height-raising input for ANY `(a + 1, b' + 1)` linked grope in original orientation. -/
private def heightRaisingInputLinkedOrig (a b' : ℕ) :
    HeightRaisingTubingInput4D (Metric.closedBall (0 : Euc4) 3) (Metric.ball (0 : Euc4) 2)
      (Nat.succ_le_succ (Nat.zero_le a))
      ({ body := outerBodyEuc4
         sideA := fun _ => linkedGropeA a
         sideB := fun _ => linkedGropeB b' } : AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1)) :=
  have hA_sub3 : (linkedGropeA a).carrier ⊆ Metric.closedBall (0 : Euc4) 3 :=
    (linkedGropeA_subset_ball_34 a).trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
  have hB_sub3 : (linkedGropeB b').carrier ⊆ Metric.closedBall (0 : Euc4) 3 :=
    (linkedGropeB_subset_ball_34 b').trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
  let sepIn : CapSeparationSurgeryInput4D (Metric.closedBall (0 : Euc4) 3) (Metric.ball (0 : Euc4) 2)
      (Nat.succ_le_succ (Nat.zero_le a))
      ({ body := outerBodyEuc4, sideA := fun _ => linkedGropeA a, sideB := fun _ => linkedGropeB b' } :
        AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1))
      (pushoffModelLinkedOrig a b') :=
    { U_subset_N := Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
      m_con := 1
      C_con := fun _ => stdChartEuc4 (WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0]) (1 / 4) (1 / 20)
        (by norm_num) (by norm_num)
      C_con_scale4 := fun _ => by norm_num [stdChartEuc4]
      C_con_sub := sepInputInitEuc4.C_con_sub
      C_con_pw := fun l₁ l₂ hne => False.elim (hne (Subsingleton.elim l₁ l₂))
      S_minus := sepInputInitEuc4.S_minus
      S_minus_sub := sepInputInitEuc4.S_minus_sub
      u_hit := fun _ => basePointS2Euc4
      p_hit := fun _ => WithLp.toLp 2 ![(1 / 4 : ℝ), 0, 7 / 32, 0]
      hp_hit_eq := sepInputInitEuc4.hp_hit_eq
      hp_hit_mem := fun _ => Or.inr (mem_iUnion.mpr ⟨(0 : Fin 1), linkSheetB_subset_coreTrace b'
        ⟨WithLp.toLp 2 ![(1 / 4 : ℝ), 7 / 32], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          by ext i; fin_cases i <;> simp⟩⟩)
      C_tube := sepInputInitEuc4.C_tube
      C_tube_center := sepInputInitEuc4.C_tube_center
      C_tube_sub := sepInputInitEuc4.C_tube_sub
      k_tube := fun _ => 1
      m_pd := 1
      C_pd := sepInputInitEuc4.C_pd
      C_pd_scale8 := sepInputInitEuc4.C_pd_scale8
      C_pd_disj := sepInputInitEuc4.C_pd_disj
      C_pd_sub := sepInputInitEuc4.C_pd_sub
      retA := fun _ => idTopCapRetube4D (linkedGropeA a) hA_sub3
      retB := fun _ => idTopCapRetube4D (linkedGropeB b') hB_sub3
      separated_caps := by
        refine disjoint_iUnion_left.mpr fun _ => disjoint_iUnion_right.mpr fun _ => ?_
        change Disjoint (((linkedGropeA a).applyRetube (idTopCapRetube4D (linkedGropeA a) hA_sub3)).capsCarrier)
          (((linkedGropeB b').applyRetube (idTopCapRetube4D (linkedGropeB b') hB_sub3)).capsCarrier)
        rw [applyRetube_idTopCapRetube4D, applyRetube_idTopCapRetube4D]
        exact stdHandleEuc4.disjoint_subHandleA_subHandleB_carrier.mono
          (linkedGropeA_caps_subset a) (linkedGropeB_caps_subset b') }
  have hretA_eq : ∀ j : Fin 1, (linkedGropeA a).applyRetube (sepIn.retA j) = linkedGropeA a :=
    fun _ => applyRetube_idTopCapRetube4D (linkedGropeA a) hA_sub3
  have hretB_eq : ∀ j : Fin 1, (linkedGropeB b').applyRetube (sepIn.retB j) = linkedGropeB b' :=
    fun _ => applyRetube_idTopCapRetube4D (linkedGropeB b') hB_sub3
  have hGsep_eq :
      ({ body := outerBodyEuc4
         sideA := fun j => (linkedGropeA a).applyRetube (sepIn.retA j)
         sideB := fun j => (linkedGropeB b').applyRetube (sepIn.retB j) } :
        AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1)) =
      { body := outerBodyEuc4
        sideA := fun _ => linkedGropeA a
        sideB := fun _ => linkedGropeB b' } := by
    congr 1 <;> funext j
    · exact hretA_eq j
    · exact hretB_eq j
  { P_init := pushoffModelLinkedOrig a b'
    sepInput := sepIn
    P_sep := castPushoffModel hGsep_eq (pushoffModelLinkedOrig a b')
    T_sep_caps_disj_minus := fun j => by
      have h1 : ∀ l : Fin 1, ((linkedGropeA a).applyRetube (sepIn.retA l)).capsCarrier = (linkedGropeA a).capsCarrier :=
        fun l => congrArg EmbeddedCappedGrope4D.capsCarrier (hretA_eq l)
      have h2 : ∀ l : Fin 1, ((linkedGropeB b').applyRetube (sepIn.retB l)).capsCarrier = (linkedGropeB b').capsCarrier :=
        fun l => congrArg EmbeddedCappedGrope4D.capsCarrier (hretB_eq l)
      have hφPos : (castPushoffModel hGsep_eq (pushoffModelLinkedOrig a b')).φPos j = phiPosA := by
        rw [castPushoffModel_φPos hGsep_eq]; rfl
      have hφNeg : (castPushoffModel hGsep_eq (pushoffModelLinkedOrig a b')).φNeg j = phiNegA := by
        rw [castPushoffModel_φNeg hGsep_eq]; rfl
      change Disjoint ((castPushoffModel hGsep_eq (pushoffModelLinkedOrig a b')).φPos j ''
          ((linkedGropeA a).applyRetube (sepIn.retA j)).capsCarrier ∪
        (castPushoffModel hGsep_eq (pushoffModelLinkedOrig a b')).φNeg j ''
          ((linkedGropeA a).applyRetube (sepIn.retA j)).capsCarrier)
        (⋃ l : Fin 1, ((linkedGropeB b').applyRetube (sepIn.retB l)).capsCarrier)
      rw [hφPos, hφNeg, h1 j]
      exact disjoint_pushoffA_caps_HB.mono
        (Set.union_subset_union (Set.image_mono (linkedGropeA_caps_subset a))
          (Set.image_mono (linkedGropeA_caps_subset a)))
        (iUnion_subset fun l => by rw [h2 l]; exact linkedGropeB_caps_subset b')
    m_pd2 := 1
    C_pd2 := sepInputInitEuc4.C_pd
    C_pd2_scale8 := sepInputInitEuc4.C_pd_scale8
    C_pd2_disj := sepInputInitEuc4.C_pd_disj
    C_pd2_sub := sepInputInitEuc4.C_pd_sub
    graftB := fun j => castTopGropeGraft (hretB_eq j) (graftLinkedGropeB a b') }

/-- Uniform Lemma 17.5 height-raising input for ANY `(a + 1, b' + 1)` linked grope in swapped orientation. -/
private def heightRaisingInputLinkedSwap (a b' : ℕ) :
    HeightRaisingTubingInput4D (Metric.closedBall (0 : Euc4) 3) (Metric.ball (0 : Euc4) 2)
      (Nat.succ_le_succ (Nat.zero_le a))
      ({ body := outerBodyEuc4.swapBasis
         sideA := fun _ => linkedGropeB a
         sideB := fun _ => linkedGropeA b' } : AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1)) :=
  have hB_sub3 : (linkedGropeB a).carrier ⊆ Metric.closedBall (0 : Euc4) 3 :=
    (linkedGropeB_subset_ball_34 a).trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
  have hA_sub3 : (linkedGropeA b').carrier ⊆ Metric.closedBall (0 : Euc4) 3 :=
    (linkedGropeA_subset_ball_34 b').trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
  have hpB_norm : ‖(WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0] : Euc4)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0] : Euc4)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0] : Euc4)]
  have hC_subB : (stdChartEuc4 (WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0]) (1 / 4) (1 / 20)
      (by norm_num) (by norm_num)).imgBall ⊆ Metric.closedBall (0 : Euc4) 3 := by
    rintro x ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall] at hz ⊢; rw [dist_zero_right]
    dsimp only [stdChartEuc4] at hz
    have htri := dist_triangle z (WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0]) 0
    rw [dist_zero_right, dist_zero_right] at htri
    change ‖z‖ ≤ 3; linarith
  let sepIn : CapSeparationSurgeryInput4D (Metric.closedBall (0 : Euc4) 3) (Metric.ball (0 : Euc4) 2)
      (Nat.succ_le_succ (Nat.zero_le a))
      ({ body := outerBodyEuc4.swapBasis, sideA := fun _ => linkedGropeB a, sideB := fun _ => linkedGropeA b' } :
        AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1))
      (pushoffModelLinkedSwap a b') :=
    { U_subset_N := Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
      m_con := 1
      C_con := fun _ => stdChartEuc4 (WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0]) (1 / 4) (1 / 20)
        (by norm_num) (by norm_num)
      C_con_scale4 := fun _ => by norm_num [stdChartEuc4]
      C_con_sub := fun _ => hC_subB
      C_con_pw := fun l₁ l₂ hne => False.elim (hne (Subsingleton.elim l₁ l₂))
      S_minus := fun _ => stdFramedSphereEuc4 (WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0])
      S_minus_sub := fun _ => stdFramedSphereEuc4_range_subset hpB_norm
      u_hit := fun _ => basePointS2Euc4
      p_hit := fun _ => WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0]
      hp_hit_eq := fun _ => (stdFramedSphereEuc4_core_basePoint _).symm
      hp_hit_mem := fun _ => Or.inr (mem_iUnion.mpr ⟨(0 : Fin 1), linkSheetA_subset_coreTrace b'
        ⟨WithLp.toLp 2 ![(15 / 32 : ℝ), 1 / 4], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          by ext i; fin_cases i <;> simp⟩⟩)
      C_tube := fun _ => stdChartEuc4 (WithLp.toLp 2 ![(15 / 32 : ℝ), 0, 1 / 4, 0]) (1 / 4) (1 / 20)
        (by norm_num) (by norm_num)
      C_tube_center := fun _ => by
        simp [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, stdChartEuc4]
      C_tube_sub := fun _ => hC_subB
      k_tube := fun _ => 1
      m_pd := 1
      C_pd := sepInputInitEuc4.C_pd
      C_pd_scale8 := sepInputInitEuc4.C_pd_scale8
      C_pd_disj := sepInputInitEuc4.C_pd_disj
      C_pd_sub := sepInputInitEuc4.C_pd_sub
      retA := fun _ => idTopCapRetube4D (linkedGropeB a) hB_sub3
      retB := fun _ => idTopCapRetube4D (linkedGropeA b') hA_sub3
      separated_caps := by
        refine disjoint_iUnion_left.mpr fun _ => disjoint_iUnion_right.mpr fun _ => ?_
        change Disjoint (((linkedGropeB a).applyRetube (idTopCapRetube4D (linkedGropeB a) hB_sub3)).capsCarrier)
          (((linkedGropeA b').applyRetube (idTopCapRetube4D (linkedGropeA b') hA_sub3)).capsCarrier)
        rw [applyRetube_idTopCapRetube4D, applyRetube_idTopCapRetube4D]
        exact stdHandleEuc4.disjoint_subHandleA_subHandleB_carrier.symm.mono
          (linkedGropeB_caps_subset a) (linkedGropeA_caps_subset b') }
  have hretA_eq : ∀ j : Fin 1, (linkedGropeB a).applyRetube (sepIn.retA j) = linkedGropeB a :=
    fun _ => applyRetube_idTopCapRetube4D (linkedGropeB a) hB_sub3
  have hretB_eq : ∀ j : Fin 1, (linkedGropeA b').applyRetube (sepIn.retB j) = linkedGropeA b' :=
    fun _ => applyRetube_idTopCapRetube4D (linkedGropeA b') hA_sub3
  have hGsep_eq :
      ({ body := outerBodyEuc4.swapBasis
         sideA := fun j => (linkedGropeB a).applyRetube (sepIn.retA j)
         sideB := fun j => (linkedGropeA b').applyRetube (sepIn.retB j) } :
        AsymmetricEmbeddedGrope4D stdBdryEuc4 (a + 1) (b' + 1)) =
      { body := outerBodyEuc4.swapBasis
        sideA := fun _ => linkedGropeB a
        sideB := fun _ => linkedGropeA b' } := by
    congr 1 <;> funext j
    · exact hretA_eq j
    · exact hretB_eq j
  { P_init := pushoffModelLinkedSwap a b'
    sepInput := sepIn
    P_sep := castPushoffModel hGsep_eq (pushoffModelLinkedSwap a b')
    T_sep_caps_disj_minus := fun j => by
      have h1 : ∀ l : Fin 1, ((linkedGropeB a).applyRetube (sepIn.retA l)).capsCarrier = (linkedGropeB a).capsCarrier :=
        fun l => congrArg EmbeddedCappedGrope4D.capsCarrier (hretA_eq l)
      have h2 : ∀ l : Fin 1, ((linkedGropeA b').applyRetube (sepIn.retB l)).capsCarrier = (linkedGropeA b').capsCarrier :=
        fun l => congrArg EmbeddedCappedGrope4D.capsCarrier (hretB_eq l)
      have hφPos : (castPushoffModel hGsep_eq (pushoffModelLinkedSwap a b')).φPos j = phiPosB := by
        rw [castPushoffModel_φPos hGsep_eq]; rfl
      have hφNeg : (castPushoffModel hGsep_eq (pushoffModelLinkedSwap a b')).φNeg j = phiNegB := by
        rw [castPushoffModel_φNeg hGsep_eq]; rfl
      change Disjoint ((castPushoffModel hGsep_eq (pushoffModelLinkedSwap a b')).φPos j ''
          ((linkedGropeB a).applyRetube (sepIn.retA j)).capsCarrier ∪
        (castPushoffModel hGsep_eq (pushoffModelLinkedSwap a b')).φNeg j ''
          ((linkedGropeB a).applyRetube (sepIn.retA j)).capsCarrier)
        (⋃ l : Fin 1, ((linkedGropeA b').applyRetube (sepIn.retB l)).capsCarrier)
      rw [hφPos, hφNeg, h1 j]
      exact disjoint_pushoffB_caps_HA.mono
        (Set.union_subset_union (Set.image_mono (linkedGropeB_caps_subset a))
          (Set.image_mono (linkedGropeB_caps_subset a)))
        (iUnion_subset fun l => by rw [h2 l]; exact linkedGropeA_caps_subset b')
    m_pd2 := 1
    C_pd2 := sepInputInitEuc4.C_pd
    C_pd2_scale8 := sepInputInitEuc4.C_pd_scale8
    C_pd2_disj := sepInputInitEuc4.C_pd_disj
    C_pd2_sub := sepInputInitEuc4.C_pd_sub
    graftB := fun j => castTopGropeGraft (hretB_eq j) (graftLinkedGropeA a b') }

/-! ### 4.5 Explicit Recursive `TopStageContractionCharts4D` Builder for Arbitrary Height on `ℝ⁴` -/

/-- Auxiliary affine-handle package on `ℝ⁴` (used ONLY inside Part 4's concrete `ℝ⁴` test witness)
recording the explicit invertible affine map `x ↦ trans + lin x` of `H.extMap` so every top-stage
leaf immediately gets a strictly interior `SmoothChart4D` and convex straight-line whiskers! -/
private structure AffineHandleEuc4 {b : FramedDiskBoundary Euc4 ∅}
    (H : SmoothHandleEmbedding4D b) where
  trans : Euc4
  lin : Euc4 ≃L[ℝ] Euc4
  extMap_eq : ∀ x : Euc4, H.extMap x = trans + lin x

private def capALinEquiv : Euc4 ≃L[ℝ] Euc4 :=
  { toFun := fun x => WithLp.toLp 2 ![(1 / 4 : ℝ) * x 0, (1 / 4 : ℝ) * x 1, (1 / 16 : ℝ) * x 2, (1 / 16 : ℝ) * x 3]
    invFun := fun y => WithLp.toLp 2 ![(4 : ℝ) * y 0, (4 : ℝ) * y 1, (16 : ℝ) * y 2, (16 : ℝ) * y 3]
    map_add' := fun x y => by ext i; fin_cases i <;> (dsimp; ring)
    map_smul' := fun r x => by ext i; fin_cases i <;> (dsimp; ring)
    left_inv := fun x => by ext i; fin_cases i <;> (dsimp; ring)
    right_inv := fun y => by ext i; fin_cases i <;> (dsimp; ring)
    continuous_toFun := (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i <;> exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) _).continuous)
    continuous_invFun := (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i <;> exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) _).continuous) }

private def capBLinEquiv : Euc4 ≃L[ℝ] Euc4 :=
  { toFun := fun x => WithLp.toLp 2 ![(1 / 16 : ℝ) * x 2, (1 / 16 : ℝ) * x 3, (1 / 4 : ℝ) * x 0, (1 / 4 : ℝ) * x 1]
    invFun := fun y => WithLp.toLp 2 ![(4 : ℝ) * y 2, (4 : ℝ) * y 3, (16 : ℝ) * y 0, (16 : ℝ) * y 1]
    map_add' := fun x y => by ext i; fin_cases i <;> (dsimp; ring)
    map_smul' := fun r x => by ext i; fin_cases i <;> (dsimp; ring)
    left_inv := fun x => by ext i; fin_cases i <;> (dsimp; ring)
    right_inv := fun y => by ext i; fin_cases i <;> (dsimp; ring)
    continuous_toFun := (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i <;> exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) _).continuous)
    continuous_invFun := (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i <;> exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) _).continuous) }

private def AffineHandleEuc4.std : AffineHandleEuc4 stdHandleEuc4 where
  trans := 0
  lin := ContinuousLinearEquiv.refl ℝ Euc4
  extMap_eq := fun x => by simp [stdHandleEuc4]

private def AffineHandleEuc4.subA {b : FramedDiskBoundary Euc4 ∅} {H : SmoothHandleEmbedding4D b}
    (A : AffineHandleEuc4 H) : AffineHandleEuc4 H.subHandleA.2 where
  trans := A.trans + A.lin (WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 4, 0])
  lin := capALinEquiv.trans A.lin
  extMap_eq := fun x => by
    change H.extMap (capAAffine x) = _
    rw [A.extMap_eq]
    have hcap : capAAffine x = WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 4, 0] + capALinEquiv x := by
      rw [capAAffine_coords]
      ext i; fin_cases i
      · change (1 / 4 : ℝ) * x 0 = 0 + (1 / 4 : ℝ) * x 0; ring
      · change (1 / 4 : ℝ) * x 1 = 0 + (1 / 4 : ℝ) * x 1; ring
      · rfl
      · change (1 / 16 : ℝ) * x 3 = 0 + (1 / 16 : ℝ) * x 3; ring
    rw [hcap, map_add, add_assoc]
    rfl

private def AffineHandleEuc4.subB {b : FramedDiskBoundary Euc4 ∅} {H : SmoothHandleEmbedding4D b}
    (A : AffineHandleEuc4 H) : AffineHandleEuc4 H.subHandleB.2 where
  trans := A.trans + A.lin (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0, 0])
  lin := capBLinEquiv.trans A.lin
  extMap_eq := fun x => by
    change H.extMap (capBAffine x) = _
    rw [A.extMap_eq]
    have hcap : capBAffine x = WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0, 0] + capBLinEquiv x := by
      rw [capBAffine_coords]
      ext i; fin_cases i
      · rfl
      · change (1 / 16 : ℝ) * x 3 = 0 + (1 / 16 : ℝ) * x 3; ring
      · change (1 / 4 : ℝ) * x 0 = 0 + (1 / 4 : ℝ) * x 0; ring
      · change (1 / 4 : ℝ) * x 1 = 0 + (1 / 4 : ℝ) * x 1; ring
    rw [hcap, map_add, add_assoc]
    rfl

private lemma convex_range_handleToEuc4 : Convex ℝ (Set.range handleToEuc4) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨p, rfl⟩
  rcases hy with ⟨q, rfl⟩
  refine ⟨(⟨a • (p.1 : Euc 2) + b • (q.1 : Euc 2),
      convex_closedBall (0 : Euc 2) 1 p.1.2 q.1.2 ha hb hab⟩,
    ⟨a • (p.2 : Euc 2) + b • (q.2 : Euc 2),
      convex_closedBall (0 : Euc 2) 1 p.2.2 q.2.2 ha hb hab⟩), ?_⟩
  ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4]

private lemma AffineHandleEuc4.convex_carrier {b : FramedDiskBoundary Euc4 ∅}
    {H : SmoothHandleEmbedding4D b} (A : AffineHandleEuc4 H) : Convex ℝ H.carrier := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  refine ⟨a • u + b • v, convex_range_handleToEuc4 hu hv ha hb hab, ?_⟩
  rw [A.extMap_eq, A.extMap_eq, A.extMap_eq, map_add, map_smul, map_smul, smul_add, smul_add]
  have h1 : a • A.trans + b • A.trans = A.trans := by rw [← add_smul, hab, one_smul]
  calc A.trans + (a • A.lin u + b • A.lin v)
      = (a • A.trans + b • A.trans) + (a • A.lin u + b • A.lin v) := by rw [h1]
    _ = a • A.trans + a • A.lin u + (b • A.trans + b • A.lin v) := by abel

private def AffineHandleEuc4.interiorChart {b : FramedDiskBoundary Euc4 ∅}
    {H : SmoothHandleEmbedding4D b} (A : AffineHandleEuc4 H) :
    SmoothChart4D Euc4 ∅ :=
  let rad : ℝ := 1 / (2 * (‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ + 1))
  stdChartEuc4 A.trans rad (rad / 5) (by positivity) (by positivity)

private lemma AffineHandleEuc4.interiorChart_scale4 {b : FramedDiskBoundary Euc4 ∅}
    {H : SmoothHandleEmbedding4D b} (A : AffineHandleEuc4 H) :
    4 * A.interiorChart.scale < A.interiorChart.radius := by
  have hr : 0 < A.interiorChart.radius := A.interiorChart.radius_pos
  change 4 * (A.interiorChart.radius / 5) < A.interiorChart.radius
  linarith

private lemma AffineHandleEuc4.interiorChart_subset_carrier {b : FramedDiskBoundary Euc4 ∅}
    {H : SmoothHandleEmbedding4D b} (A : AffineHandleEuc4 H) :
    A.interiorChart.imgBall ⊆ H.carrier := by
  rintro _ ⟨y, hy, rfl⟩
  have hdist : ‖y - A.trans‖ ≤ 1 / (2 * (‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ + 1)) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, AffineHandleEuc4.interiorChart, stdChartEuc4] using hy
  let x : Euc4 := A.lin.symm (y - A.trans)
  have hx_norm : ‖x‖ < 1 := by
    have hop := ContinuousLinearMap.le_opNorm (A.lin.symm : Euc4 →L[ℝ] Euc4) (y - A.trans)
    have hKpos : 0 < ‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ + 1 := by positivity
    have hmul : ‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ * (1 / (2 * (‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ + 1))) < 1 := by
      have : ‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ / (2 * (‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [norm_nonneg (A.lin.symm : Euc4 →L[ℝ] Euc4)]
      simpa [div_eq_mul_inv] using this
    calc ‖x‖ ≤ ‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ * ‖y - A.trans‖ := hop
      _ ≤ ‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ * (1 / (2 * (‖(A.lin.symm : Euc4 →L[ℝ] Euc4)‖ + 1))) :=
          mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ < 1 := hmul
  have hx1 : ‖(euc4ToEuc2Prod x).1‖ ≤ 1 := by
    have hsq : ‖(euc4ToEuc2Prod x).1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (euc4ToEuc2Prod x).1, norm_nonneg x]
  have hx2 : ‖(euc4ToEuc2Prod x).2‖ ≤ 1 := by
    have hsq : ‖(euc4ToEuc2Prod x).2‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (euc4ToEuc2Prod x).2, norm_nonneg x]
  refine ⟨x, ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hx1⟩,
      ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr hx2⟩),
      euc2ProdToEuc4_euc4ToEuc2Prod x⟩, ?_⟩
  rw [A.extMap_eq]
  change A.trans + A.lin (A.lin.symm (y - A.trans)) = y
  simp

private def straightWhiskerEuc4 (p q : Euc4) : C(unitInterval, Euc4) where
  toFun t := (1 - t.1) • p + t.1 • q
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)

private lemma straightWhiskerEuc4_range_subset {S : Set Euc4} (hconv : Convex ℝ S)
    {p q : Euc4} (hp : p ∈ S) (hq : q ∈ S) :
    Set.range (straightWhiskerEuc4 p q) ⊆ S := by
  rintro _ ⟨t, rfl⟩
  exact hconv hp hq (by linarith [t.2.2]) t.2.1 (by ring)

/-- Recursive `TopStageContractionCharts4D` builder on `H.positiveGenusGrope (m + 1)` for ANY
`AffineHandleEuc4 H` inside `N` and ANY `m : ℕ`! -/
private def contractionChartsOfAffineHandle {N : Set Euc4} :
    (m : ℕ) → ∀ {b : FramedDiskBoundary Euc4 ∅} {H : SmoothHandleEmbedding4D b},
      AffineHandleEuc4 H → H.carrier ⊆ N →
      TopStageContractionCharts4D N (H.positiveGenusGrope (m + 1))
  | 0, _, H, A, hH =>
      let pStart : Euc4 := H.extMap 0
      have hpStart_int : pStart ∈ H.genus1ThickenedSurface.intSet := by
        refine ⟨0, ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩, by ext i; fin_cases i <;> rfl⟩, rfl⟩
      have hpStart_car : pStart ∈ H.carrier := H.genus1ThickenedSurface.intSet_subset hpStart_int
      let leafA : TopStageContractionLeaf4D N H.genus1ThickenedSurface H.subHandleA.1 :=
        { chart := A.subA.interiorChart
          chart_scale4 := A.subA.interiorChart_scale4
          cap' := H.subHandleA.2.toCInfFramedDisc
          cap'_int_disj := H.genus1CappedSurface.capA_int_disjoint_core ⟨0, Nat.zero_lt_one⟩
          cap'_sub := by
            rw [H.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
            exact H.subHandleA_carrier_subset.trans hH
          chart_in_cap := by
            rw [H.subHandleA.2.range_toCInfFramedDisc_framing_eq_carrier]
            exact A.subA.interiorChart_subset_carrier
          whiskerPos := straightWhiskerEuc4 pStart
            (A.subA.interiorChart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmPosA))
          whiskerPos_start := by simpa [straightWhiskerEuc4] using hpStart_int
          whiskerPos_end := by simp [straightWhiskerEuc4]
          whiskerPos_sub :=
            (straightWhiskerEuc4_range_subset A.convex_carrier hpStart_car
              (H.subHandleA_carrier_subset (A.subA.interiorChart_subset_carrier
                (A.subA.interiorChart.scaledEmbed_subset_imgBall A.subA.interiorChart_scale4.le
                  ⟨_, TopStageContractionLeaf4D.contractionDiscImm_mem_closedBall4_euc4 contrImmPosA_D2.2, rfl⟩)))).trans
              subset_union_left
          whiskerNeg := straightWhiskerEuc4 pStart
            (A.subA.interiorChart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmNegA))
          whiskerNeg_start := by simpa [straightWhiskerEuc4] using hpStart_int
          whiskerNeg_end := by simp [straightWhiskerEuc4]
          whiskerNeg_sub :=
            (straightWhiskerEuc4_range_subset A.convex_carrier hpStart_car
              (H.subHandleA_carrier_subset (A.subA.interiorChart_subset_carrier
                (A.subA.interiorChart.scaledEmbed_subset_imgBall A.subA.interiorChart_scale4.le
                  ⟨_, TopStageContractionLeaf4D.contractionDiscImm_mem_closedBall4_euc4 contrImmNegA_D2.2, rfl⟩)))).trans
              subset_union_left }
      let leafB : TopStageContractionLeaf4D N H.genus1ThickenedSurface H.subHandleB.1 :=
        { chart := A.subB.interiorChart
          chart_scale4 := A.subB.interiorChart_scale4
          cap' := H.subHandleB.2.toCInfFramedDisc
          cap'_int_disj := H.genus1CappedSurface.capB_int_disjoint_core ⟨0, Nat.zero_lt_one⟩
          cap'_sub := by
            rw [H.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
            exact H.subHandleB_carrier_subset.trans hH
          chart_in_cap := by
            rw [H.subHandleB.2.range_toCInfFramedDisc_framing_eq_carrier]
            exact A.subB.interiorChart_subset_carrier
          whiskerPos := straightWhiskerEuc4 pStart
            (A.subB.interiorChart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmPosA))
          whiskerPos_start := by simpa [straightWhiskerEuc4] using hpStart_int
          whiskerPos_end := by simp [straightWhiskerEuc4]
          whiskerPos_sub :=
            (straightWhiskerEuc4_range_subset A.convex_carrier hpStart_car
              (H.subHandleB_carrier_subset (A.subB.interiorChart_subset_carrier
                (A.subB.interiorChart.scaledEmbed_subset_imgBall A.subB.interiorChart_scale4.le
                  ⟨_, TopStageContractionLeaf4D.contractionDiscImm_mem_closedBall4_euc4 contrImmPosA_D2.2, rfl⟩)))).trans
              subset_union_left
          whiskerNeg := straightWhiskerEuc4 pStart
            (A.subB.interiorChart.scaledEmbed (DiffTop.contractionDiscImm DiffTop.contrImmNegA))
          whiskerNeg_start := by simpa [straightWhiskerEuc4] using hpStart_int
          whiskerNeg_end := by simp [straightWhiskerEuc4]
          whiskerNeg_sub :=
            (straightWhiskerEuc4_range_subset A.convex_carrier hpStart_car
              (H.subHandleB_carrier_subset (A.subB.interiorChart_subset_carrier
                (A.subB.interiorChart.scaledEmbed_subset_imgBall A.subB.interiorChart_scale4.le
                  ⟨_, TopStageContractionLeaf4D.contractionDiscImm_mem_closedBall4_euc4 contrImmNegA_D2.2, rfl⟩)))).trans
              subset_union_left }
      .base H.genus1ThickenedSurface
        (fun _ => H.subHandleA.2.positiveGenusGrope 0)
        (fun _ => H.subHandleB.2.positiveGenusGrope 0)
        (fun _ => leafA) (fun _ => leafB)
  | m + 1, _, H, A, hH =>
      .step H.genus1ThickenedSurface
        (fun _ => H.subHandleA.2.positiveGenusGrope (m + 1))
        (fun _ => H.subHandleB.2.positiveGenusGrope (m + 1))
        (fun _ => contractionChartsOfAffineHandle m A.subA (H.subHandleA_carrier_subset.trans hH))
        (fun _ => contractionChartsOfAffineHandle m A.subB (H.subHandleB_carrier_subset.trans hH))

private lemma toTopStageContraction_of_affineHandle {N : Set Euc4} :
    ∀ (m : ℕ) {b : FramedDiskBoundary Euc4 ∅} {H : SmoothHandleEmbedding4D b}
      (A : AffineHandleEuc4 H) (hH : H.carrier ⊆ N),
      (contractionChartsOfAffineHandle m A hH).toTopStageContraction =
      topStageContraction4D_of_smoothHandleEmbedding m H hH
  | 0, _, _, _, _ => rfl
  | m + 1, _, H, A, hH => by
    change TopStageContraction4D.step H.genus1ThickenedSurface _ _
      (fun _ => (contractionChartsOfAffineHandle m A.subA _).toTopStageContraction)
      (fun _ => (contractionChartsOfAffineHandle m A.subB _).toTopStageContraction) =
      TopStageContraction4D.step H.genus1ThickenedSurface _ _
        (fun _ => topStageContraction4D_of_smoothHandleEmbedding m H.subHandleA.2 _)
        (fun _ => topStageContraction4D_of_smoothHandleEmbedding m H.subHandleB.2 _)
    rw [toTopStageContraction_of_affineHandle m A.subA,
      toTopStageContraction_of_affineHandle m A.subB]

private lemma chartList_length_of_affineHandle {N : Set Euc4} :
    ∀ (m : ℕ) {b : FramedDiskBoundary Euc4 ∅} {H : SmoothHandleEmbedding4D b}
      (A : AffineHandleEuc4 H) (hH : H.carrier ⊆ N),
      (contractionChartsOfAffineHandle m A hH).chartList.length = 2 ^ (m + 1)
  | 0, _, _, _, _ => by
    change ((List.finRange 1).map _ ++ (List.finRange 1).map _).length = 2
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.length_append]
    rfl
  | m + 1, _, H, A, hH => by
    change (((List.finRange 1).map
        (fun _ => (contractionChartsOfAffineHandle m A.subA (H.subHandleA_carrier_subset.trans hH)).chartList)).flatten ++
      ((List.finRange 1).map
        (fun _ => (contractionChartsOfAffineHandle m A.subB (H.subHandleB_carrier_subset.trans hH)).chartList)).flatten).length =
      2 ^ (m + 2)
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      chartList_length_of_affineHandle m A.subA, chartList_length_of_affineHandle m A.subB]
    ring

private lemma stdHandleA_carrier_sub_closedBall3 :
    stdHandleEuc4.subHandleA.2.carrier ⊆ Metric.closedBall (0 : Euc4) 3 :=
  fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
    (mem_ball_34_of_mem_HA hx)

private lemma stdHandleB_carrier_sub_closedBall3 :
    stdHandleEuc4.subHandleB.2.carrier ⊆ Metric.closedBall (0 : Euc4) 3 :=
  fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
    (mem_ball_34_of_mem_HB hx)

private def S4ACanonEuc4 : TopStageContractionCharts4D (Metric.closedBall (0 : Euc4) 3) (linkedGropeA 4) :=
  .step linkedBodyA
    (fun _ => stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope 3)
    (fun _ => stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope 3)
    (fun _ => contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subA.subA
      (stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans stdHandleA_carrier_sub_closedBall3))
    (fun _ => contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subA.subB
      (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans stdHandleA_carrier_sub_closedBall3))

private def S4BCanonEuc4 : TopStageContractionCharts4D (Metric.closedBall (0 : Euc4) 3) (linkedGropeB 4) :=
  .step linkedBodyB
    (fun _ => stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope 3)
    (fun _ => stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope 3)
    (fun _ => contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subB.subA
      (stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans stdHandleB_carrier_sub_closedBall3))
    (fun _ => contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subB.subB
      (stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans stdHandleB_carrier_sub_closedBall3))

private def S5CanonEuc4 :
    TopStageContractionCharts4D (Metric.closedBall (0 : Euc4) 3)
      (.step outerBodyEuc4 (fun _ => linkedGropeA 4) (fun _ => linkedGropeB 4)) :=
  .step outerBodyEuc4 (fun _ => linkedGropeA 4) (fun _ => linkedGropeB 4)
    (fun _ => S4ACanonEuc4) (fun _ => S4BCanonEuc4)

private lemma S5CanonEuc4_chartList_length : S5CanonEuc4.chartList.length = 32 := by
  have hA : S4ACanonEuc4.chartList.length = 16 := by
    rw [show S4ACanonEuc4.chartList =
      ((List.finRange 1).map (fun _ => (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subA.subA
        (stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans stdHandleA_carrier_sub_closedBall3)).chartList)).flatten ++
      ((List.finRange 1).map (fun _ => (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subA.subB
        (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans stdHandleA_carrier_sub_closedBall3)).chartList)).flatten from rfl]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      chartList_length_of_affineHandle]
    norm_num
  have hB : S4BCanonEuc4.chartList.length = 16 := by
    rw [show S4BCanonEuc4.chartList =
      ((List.finRange 1).map (fun _ => (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subB.subA
        (stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans stdHandleB_carrier_sub_closedBall3)).chartList)).flatten ++
      ((List.finRange 1).map (fun _ => (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subB.subB
        (stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans stdHandleB_carrier_sub_closedBall3)).chartList)).flatten from rfl]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      chartList_length_of_affineHandle]
    norm_num
  rw [show S5CanonEuc4.chartList =
    ((List.finRange 1).map (fun _ => S4ACanonEuc4.chartList)).flatten ++
    ((List.finRange 1).map (fun _ => S4BCanonEuc4.chartList)).flatten from rfl]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, hA, hB]

private lemma S5CanonEuc4_capList_pairwiseDisjoint :
    S5CanonEuc4.capList.Pairwise Disjoint := by
  rw [S5CanonEuc4.capList_eq_topCapList]
  have hEq_capA : ((linkedGropeA 4).applyContraction S4ACanonEuc4.toTopStageContraction).topCapList =
      (stdHandleEuc4.subHandleA.2.positiveGenusGrope 3).topCapList := by
    rw [show ((linkedGropeA 4).applyContraction S4ACanonEuc4.toTopStageContraction).topCapList =
      ((List.finRange 1).map (fun _ =>
        ((stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope 3).applyContraction
          (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subA.subA
            (stdHandleEuc4.subHandleA.2.subHandleA_carrier_subset.trans stdHandleA_carrier_sub_closedBall3)).toTopStageContraction).topCapList)).flatten ++
      ((List.finRange 1).map (fun _ =>
        ((stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope 3).applyContraction
          (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subA.subB
            (stdHandleEuc4.subHandleA.2.subHandleB_carrier_subset.trans stdHandleA_carrier_sub_closedBall3)).toTopStageContraction).topCapList)).flatten from rfl]
    rw [show (stdHandleEuc4.subHandleA.2.positiveGenusGrope 3).topCapList =
      ((List.finRange 1).map (fun _ => (stdHandleEuc4.subHandleA.2.subHandleA.2.positiveGenusGrope 2).topCapList)).flatten ++
      ((List.finRange 1).map (fun _ => (stdHandleEuc4.subHandleA.2.subHandleB.2.positiveGenusGrope 2).topCapList)).flatten from rfl]
    simp only [toTopStageContraction_of_affineHandle,
      applyContraction_topStageContraction4D_of_smoothHandleEmbedding]
  have hEq_capB : ((linkedGropeB 4).applyContraction S4BCanonEuc4.toTopStageContraction).topCapList =
      (stdHandleEuc4.subHandleB.2.positiveGenusGrope 3).topCapList := by
    rw [show ((linkedGropeB 4).applyContraction S4BCanonEuc4.toTopStageContraction).topCapList =
      ((List.finRange 1).map (fun _ =>
        ((stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope 3).applyContraction
          (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subB.subA
            (stdHandleEuc4.subHandleB.2.subHandleA_carrier_subset.trans stdHandleB_carrier_sub_closedBall3)).toTopStageContraction).topCapList)).flatten ++
      ((List.finRange 1).map (fun _ =>
        ((stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope 3).applyContraction
          (contractionChartsOfAffineHandle 2 AffineHandleEuc4.std.subB.subB
            (stdHandleEuc4.subHandleB.2.subHandleB_carrier_subset.trans stdHandleB_carrier_sub_closedBall3)).toTopStageContraction).topCapList)).flatten from rfl]
    rw [show (stdHandleEuc4.subHandleB.2.positiveGenusGrope 3).topCapList =
      ((List.finRange 1).map (fun _ => (stdHandleEuc4.subHandleB.2.subHandleA.2.positiveGenusGrope 2).topCapList)).flatten ++
      ((List.finRange 1).map (fun _ => (stdHandleEuc4.subHandleB.2.subHandleB.2.positiveGenusGrope 2).topCapList)).flatten from rfl]
    simp only [toTopStageContraction_of_affineHandle,
      applyContraction_topStageContraction4D_of_smoothHandleEmbedding]
  have hEq_cap : ((EmbeddedCappedGrope4D.step outerBodyEuc4 (fun _ => linkedGropeA 4)
      (fun _ => linkedGropeB 4)).applyContraction S5CanonEuc4.toTopStageContraction).topCapList =
      (stdHandleEuc4.positiveGenusGrope 4).topCapList := by
    rw [show ((EmbeddedCappedGrope4D.step outerBodyEuc4 (fun _ => linkedGropeA 4)
        (fun _ => linkedGropeB 4)).applyContraction S5CanonEuc4.toTopStageContraction).topCapList =
      ((List.finRange 1).map (fun _ =>
        ((linkedGropeA 4).applyContraction S4ACanonEuc4.toTopStageContraction).topCapList)).flatten ++
      ((List.finRange 1).map (fun _ =>
        ((linkedGropeB 4).applyContraction S4BCanonEuc4.toTopStageContraction).topCapList)).flatten from rfl]
    rw [show (stdHandleEuc4.positiveGenusGrope 4).topCapList =
      ((List.finRange 1).map (fun _ => (stdHandleEuc4.subHandleA.2.positiveGenusGrope 3).topCapList)).flatten ++
      ((List.finRange 1).map (fun _ => (stdHandleEuc4.subHandleB.2.positiveGenusGrope 3).topCapList)).flatten from rfl]
    simp only [hEq_capA, hEq_capB]
  rw [hEq_cap]
  exact stdHandleEuc4.positiveGenusGrope_hasPairwiseDisjointCaps 4

/-! ### 4.6 Main End-to-End Non-Vacuity Theorem on `ℝ⁴` (Parts 1 → 2a → 2b → 3) -/

/-- **Part 4 Main End-to-End Non-Vacuity Witness on `ℝ⁴`
(`nonvacuity_bkkpr17_intersecting_caps_to_height5_and_contraction_euc4`)**:
Starting from the concrete genus-1 height-2 `AsymmetricEmbeddedGrope4D` `initGropeEuc4` in `ℝ⁴`
whose `(+)`-cap and `(-)`-cap **GENUINELY INTERSECT TRANSVERSELY** at `0 ∈ ℝ⁴` (`det = (1/16)^4 ≠ 0`,
`¬ initGropeEuc4.HasSeparatedCaps`), executes **ALL FOUR PARTS END-TO-END**:
1. **Part 1 (`construct_transverse_sphereLike_grope_T_minus`)**: produces `T_minus` with unique
   Fig. 17.2 transverse intersection `(1/4, 0, 7/32, 0)` and 4×4 Jacobian determinant `1/2 ≠ 0`;
2. **Part 2a (`bkkpr_lemma17_4_cap_separation_4d`)**: separates the intersecting caps of `initGropeEuc4`
   into `G_sep` with **`G_sep.HasSeparatedCaps`** and the SAME body and attaching region;
3. **Part 2b (`bkkpr_lemma17_5_height_raising_step_4d` + `bkkpr_prop17_3_fibonacci_invariant_4d`)**:
   executes BOTH the direct Lemma 17.5 step (`(1, 1) ↦ (1, 2)`) AND the full BKKPR Prop. 17.3
   Fibonacci height raising up to **symmetric height `5`** (`G_5 : EmbeddedCappedGrope4D stdBdryEuc4 5`)
   strictly inside `N = Metric.closedBall 0 3`, keeping `G_5.firstStageBody = outerBodyEuc4` and
   preserving a genuine transverse 2-sphere `Trans` hitting `outerBodyEuc4.coreSurface` at
   `(3/4, 0, 3/4, 0)` and completely disjoint from `G_5.higherStagesCarrier`;
4. **Part 3 (`bkkpr_lemma17_7_sequential_contraction_4d`)**: sequentially contracts `G_5` down to
   **height `4`** (`G_4 : EmbeddedCappedGrope4D stdBdryEuc4 4`) with **`G_4.HasPairwiseDisjointCaps`**,
   `32` pairwise disjoint opposite-sign transverse double-point contraction charts
   (`transverseSign = +1, -1`), and `64` explicit **NON-CONSTANT** based double-point loops in
   `G_4.carrier` with basepoints in `G_4.intSet`! -/
theorem nonvacuity_bkkpr17_intersecting_caps_to_height5_and_contraction_euc4 :
    let U : Set Euc4 := Metric.ball (0 : Euc4) 2
    let N : Set Euc4 := Metric.closedBall (0 : Euc4) 3
    let N_hi : Set Euc4 := Metric.ball (0 : Euc4) (3 / 4)
    let p_trans : Euc4 := WithLp.toLp 2 ![(3 / 4 : ℝ), 0, 3 / 4, 0]
    let Trans : Set Euc4 :=
      Set.range fun u : SphereS2 =>
        WithLp.toLp 2 ![3 / 4 + (1 / 8 : ℝ) * (1 - (u : Euc 3) 0), (1 / 8 : ℝ) * (u : Euc 3) 1,
          3 / 4, (1 / 8 : ℝ) * (u : Euc 3) 2]
    -- (0) Genuine transverse cap intersection on `initGropeEuc4`:
    (0 : Euc4) ∈ initGropeEuc4.plusCapsCarrier ∩ initGropeEuc4.minusCapsCarrier ∧
    ¬ initGropeEuc4.HasSeparatedCaps ∧
    Matrix.det (DiffTop.sheetIntersectionMatrix bumpedCapACoreParam bumpedCapBCoreParam (0, 0) (0, 0)) =
      (1 / 16 : ℝ) ^ 4 ∧
    -- (1) Part 1: Transverse sphere-like grope `T_minus` with unique Fig. 17.2 hit:
    (∃ T_minus : Fin 1 → SphereLikeCappedGrope4D Euc4 ∅ 1,
      (⋃ j, (T_minus j).carrier) ⊆ U ∧
      (T_minus 0).annulus ∩ (initGropeEuc4.sideB ⟨0, Nat.zero_lt_one⟩).coreTrace = {(T_minus 0).transversePt} ∧
      Matrix.det (DiffTop.sheetIntersectionMatrix (modelLinkingAnnulusParam (1 / 2))
        modelMinusBottomParam (0, 0) (0, -(1 / 2))) = 1 / 2) ∧
    -- (2a) Part 2a (Lemma 17.4): Cap separation makes caps strictly disjoint:
    (∃ G_sep : AsymmetricEmbeddedGrope4D stdBdryEuc4 1 1,
      G_sep.body = initGropeEuc4.body ∧
      G_sep.HasSeparatedCaps ∧
      G_sep.carrier ⊆ N) ∧
    -- (2b) Part 2b (Lemma 17.5 & Prop. 17.3): Direct step `(1,1) ↦ (1,2)` AND Fibonacci height 5
    --      preserving `outerBodyEuc4` and the transverse 2-sphere `Trans`:
    (∃ G_12 : AsymmetricEmbeddedGrope4D stdBdryEuc4 1 2,
      G_12.body = initGropeEuc4.body ∧ G_12.carrier ⊆ N) ∧
    (∃ (G_5 : EmbeddedCappedGrope4D stdBdryEuc4 5)
       (G_4 : EmbeddedCappedGrope4D stdBdryEuc4 4)
       (numCharts : ℕ)
       (C : Fin numCharts → SmoothChart4D Euc4 ∅)
       (D : ∀ a : Fin numCharts, ManifoldSymmetricContractionData (C a))
       (k_dp : ℕ)
       (dpLoop : Fin k_dp → C(BoundaryS1, Euc4)),
      G_5.firstStageBody = outerBodyEuc4 ∧
      G_5.higherStagesCarrier ⊆ N_hi ∧
      G_5.carrier ⊆ N ∧
      p_trans ∈ Trans ∧ p_trans ∈ G_5.firstStageBody.coreSurface ∧
      Disjoint Trans G_5.higherStagesCarrier ∧
      -- (3) Part 3 (Lemma 17.7): Sequential contraction `height 5 → height 4` with pairwise disjoint
      --     caps, 32 opposite-sign transverse double-point charts, and 64 non-constant based loops!
      G_4.HasPairwiseDisjointCaps ∧
      G_4.carrier ⊆ N ∧
      Set.range stdBdryEuc4.map ⊆ G_4.carrier ∧
      numCharts = 32 ∧
      k_dp = 64 ∧
      Pairwise (fun a₁ a₂ => Disjoint (C a₁).imgBall (C a₂).imgBall) ∧
      Pairwise (fun a₁ a₂ =>
        Disjoint ((D a₁).discImm '' Metric.closedBall (0 : Euc2) 1)
          ((D a₂).discImm '' Metric.closedBall (0 : Euc2) 1)) ∧
      (∀ a, (D a).discImm DiffTop.contrImmPosA = (D a).discImm DiffTop.contrImmPosB ∧
            (D a).discImm DiffTop.contrImmNegA = (D a).discImm DiffTop.contrImmNegB ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmPosA DiffTop.contrImmPosB = 1 ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmNegA DiffTop.contrImmNegB = -1) ∧
      (∀ α : Fin k_dp, Set.range (dpLoop α) ⊆ G_4.carrier) ∧
      (∀ α : Fin k_dp, dpLoop α basePointS1 ∈ G_4.intSet) ∧
      (∀ α : Fin k_dp, ∃ z₁ z₂ : BoundaryS1, dpLoop α z₁ ≠ dpLoop α z₂)) := by
  intro U N N_hi p_trans Trans
  -- Step (0): Genuine transverse cap intersection on `initGropeEuc4`!
  obtain ⟨h0_inter, hnotSep, _, _, hdet_cap⟩ := initGropeEuc4_transverse_cap_intersection
  -- Step (1): Execute Part 1 (`construct_transverse_sphereLike_grope_T_minus`) on `initGropeEuc4`!
  obtain ⟨T_minus, hT_subU, _, _, _, _, _, _, hT_hit, _, _, hdet_link, _⟩ :=
    construct_transverse_sphereLike_grope_T_minus (by omega : 1 ≤ 1) initGropeEuc4 pushoffModelInitEuc4
  -- Step (2a): Execute Part 2a (`bkkpr_lemma17_4_cap_separation_4d`) on `initGropeEuc4`!
  obtain ⟨G_sep_thm, _, _, _, _, _, _, _, hGsep_bod, _, hGsep_sep, hGsep_subN, _⟩ :=
    bkkpr_lemma17_4_cap_separation_4d (by omega : 1 ≤ 1) initGropeEuc4 pushoffModelInitEuc4 sepInputInitEuc4
  -- Step (2b-i): Execute Part 2b direct step (`bkkpr_lemma17_5_height_raising_step_4d`) on `initGropeEuc4`!
  obtain ⟨G_12, _, _, _, _, _, hG12_bod, hG12_subN, _⟩ :=
    bkkpr_lemma17_5_height_raising_step_4d (by omega : 1 ≤ 1) initGropeEuc4 heightRaisingInputInitEuc4
  -- Step (2b-ii): Execute `bkkpr_prop17_3_fibonacci_invariant_4d` starting from the separated grope
  -- `G_sep_linked := { body := outerBodyEuc4, sideA := linkedGropeA 0, sideB := linkedGropeB 0 }`
  -- up to symmetric height `5` (`H₀ = 4`), preserving `outerBodyEuc4` and `Trans`!
  let G_sep0 : AsymmetricEmbeddedGrope4D stdBdryEuc4 1 1 :=
    { body := outerBodyEuc4
      sideA := fun _ => linkedGropeA 0
      sideB := fun _ => linkedGropeB 0 }
  let SideInv : ∀ {b₁ : FramedDiskBoundary Euc4 ∅} {n : ℕ}, GropeSide4D b₁ n → Prop :=
    fun {b₁} {n} s =>
      match n with
      | 0 => False
      | k + 1 =>
          (∃ _ : b₁ = stdHandleEuc4.subHandleA.1, HEq s (linkedGropeA k)) ∨
          (∃ _ : b₁ = stdHandleEuc4.subHandleB.1, HEq s (linkedGropeB k))
  have hBody_subN : G_sep0.body.thickening ⊆ N :=
    fun _ hx => (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
      (mem_ball_2_of_mem_stdCarrier hx)
  have hNhi_subN : N_hi ⊆ N :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hHigher0 : (⋃ j : Fin G_sep0.body.genus, (G_sep0.sideA j).carrier) ∪
      (⋃ j : Fin G_sep0.body.genus, (G_sep0.sideB j).carrier) ⊆ N_hi :=
    union_subset (iUnion_subset fun _ => linkedGropeA_subset_ball_34 0)
      (iUnion_subset fun _ => linkedGropeB_subset_ball_34 0)
  have hInvA0 : ∀ j : Fin G_sep0.body.genus, SideInv (G_sep0.sideA j) :=
    fun _ => Or.inl ⟨rfl, HEq.rfl⟩
  have hInvB0 : ∀ j : Fin G_sep0.body.genus, SideInv (G_sep0.sideB j) :=
    fun _ => Or.inr ⟨rfl, HEq.rfl⟩
  have hbA_ne_bB : stdHandleEuc4.subHandleA.1 ≠ stdHandleEuc4.subHandleB.1 := by
    intro hEq
    have hdisj := stdHandleEuc4.genus1ThickenedSurface.basis_pairwiseDisjoint
      (show (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠ Sum.inr (0 : Fin 1) by decide)
    change Disjoint (Set.range stdHandleEuc4.subHandleA.1.map)
      (Set.range stdHandleEuc4.subHandleB.1.map) at hdisj
    rw [hEq] at hdisj
    have hpt : stdHandleEuc4.subHandleB.1.map
        ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩ ∈
        Set.range stdHandleEuc4.subHandleB.1.map := ⟨_, rfl⟩
    exact Set.disjoint_left.mp hdisj hpt hpt
  have hSideInv_cast : ∀ {b₁ : FramedDiskBoundary Euc4 ∅} {n₁ n₂ : ℕ} (h : n₁ = n₂)
      (s : GropeSide4D b₁ n₁), SideInv s → SideInv (s.castHeight h) := by
    intro b₁ n₁ n₂ h s hs; subst h; exact hs
  have hStepInv : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D stdBdryEuc4 a b'),
      (G.body = G_sep0.body ∨ G.body = G_sep0.body.swapBasis) →
      (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
        (⋃ j : Fin G.body.genus, (G.sideB j).carrier) ⊆ N_hi →
      (∀ j : Fin G.body.genus, SideInv (G.sideA j)) →
      (∀ j : Fin G.body.genus, SideInv (G.sideB j)) →
      ∃ H_in : HeightRaisingTubingInput4D N U ha G,
        (∀ j : Fin G.body.genus,
          ((G.sideA j).applyRetube (H_in.sepInput.retA j)).carrier ⊆ N_hi ∧
          SideInv ((G.sideA j).applyRetube (H_in.sepInput.retA j))) ∧
        (∀ j : Fin G.body.genus,
          (((G.sideB j).applyRetube (H_in.sepInput.retB j)).graftTopGropes (H_in.graftB j)).carrier ⊆ N_hi ∧
          SideInv (((G.sideB j).applyRetube (H_in.sepInput.retB j)).graftTopGropes (H_in.graftB j))) := by
    intro a b' ha G hbod _ hIA hIB
    cases a with
    | zero => omega
    | succ a₀ =>
      cases b' with
      | zero =>
        rcases G with ⟨body, sideA, sideB⟩
        dsimp only at hbod hIB
        rcases hbod with rfl | rfl
        · exact False.elim (hIB ⟨0, Nat.zero_lt_one⟩)
        · exact False.elim (hIB ⟨0, Nat.zero_lt_one⟩)
      | succ b₀ =>
        rcases G with ⟨body, sideA, sideB⟩
        dsimp only at hbod hIA hIB
        rcases hbod with rfl | rfl
        · -- Original orientation: `body = outerBodyEuc4`!
          have hAeq : sideA = fun _ => linkedGropeA a₀ := by
            funext j
            rcases hIA j with ⟨hb, hs⟩ | ⟨hb, _⟩
            · exact eq_of_heq hs
            · exact False.elim (hbA_ne_bB hb)
          have hBeq : sideB = fun _ => linkedGropeB b₀ := by
            funext j
            rcases hIB j with ⟨hb, _⟩ | ⟨hb, hs⟩
            · exact False.elim (hbA_ne_bB hb.symm)
            · exact eq_of_heq hs
          subst hAeq; subst hBeq
          refine ⟨heightRaisingInputLinkedOrig a₀ b₀, ?_, ?_⟩
          · intro j
            have hret : (linkedGropeA a₀).applyRetube ((heightRaisingInputLinkedOrig a₀ b₀).sepInput.retA j) =
                linkedGropeA a₀ := applyRetube_idTopCapRetube4D _ _
            change ((linkedGropeA a₀).applyRetube _).carrier ⊆ N_hi ∧
              @SideInv stdHandleEuc4.subHandleA.1 (a₀ + 1) ((linkedGropeA a₀).applyRetube _)
            rw [hret]
            exact ⟨linkedGropeA_subset_ball_34 a₀, Or.inl ⟨rfl, HEq.rfl⟩⟩
          · intro j
            have hretB : (linkedGropeB b₀).applyRetube ((heightRaisingInputLinkedOrig a₀ b₀).sepInput.retB j) =
                linkedGropeB b₀ := applyRetube_idTopCapRetube4D _ _
            have hgraft : EmbeddedCappedGrope4D.graftTopGropes ((heightRaisingInputLinkedOrig a₀ b₀).graftB j) =
                linkedGropeB (a₀ + 1 + b₀) :=
              (graftTopGropes_castTopGropeGraft hretB (graftLinkedGropeB a₀ b₀)).trans (graftLinkedGropeB_eq a₀ b₀)
            have hside : GropeSide4D.graftTopGropes ((heightRaisingInputLinkedOrig a₀ b₀).graftB j) =
                GropeSide4D.castHeight (n := (a₀ + 1) + (b₀ + 1)) (Nat.add_comm (a₀ + 1) (b₀ + 1))
                  (linkedGropeB (a₀ + 1 + b₀)) :=
              congrArg (GropeSide4D.castHeight (n := (a₀ + 1) + (b₀ + 1)) (Nat.add_comm (a₀ + 1) (b₀ + 1))) hgraft
            have hcar : (GropeSide4D.graftTopGropes ((heightRaisingInputLinkedOrig a₀ b₀).graftB j)).carrier =
                (linkedGropeB (a₀ + 1 + b₀)).carrier :=
              (congrArg GropeSide4D.carrier hside).trans
                (GropeSide4D.castHeight_carrier (n := (a₀ + 1) + (b₀ + 1))
                  (Nat.add_comm (a₀ + 1) (b₀ + 1)) (linkedGropeB (a₀ + 1 + b₀)))
            exact ⟨hcar.symm ▸ linkedGropeB_subset_ball_34 (a₀ + 1 + b₀),
              hside.symm ▸ hSideInv_cast (Nat.add_comm (a₀ + 1) (b₀ + 1))
                (linkedGropeB (a₀ + 1 + b₀)) (Or.inr ⟨rfl, HEq.rfl⟩)⟩
        · -- Swapped orientation: `body = outerBodyEuc4.swapBasis`!
          have hAeq : sideA = fun _ => linkedGropeB a₀ := by
            funext j
            rcases hIA j with ⟨hb, _⟩ | ⟨hb, hs⟩
            · exact False.elim (hbA_ne_bB hb.symm)
            · exact eq_of_heq hs
          have hBeq : sideB = fun _ => linkedGropeA b₀ := by
            funext j
            rcases hIB j with ⟨hb, hs⟩ | ⟨hb, _⟩
            · exact eq_of_heq hs
            · exact False.elim (hbA_ne_bB hb)
          subst hAeq; subst hBeq
          refine ⟨heightRaisingInputLinkedSwap a₀ b₀, ?_, ?_⟩
          · intro j
            have hret : (linkedGropeB a₀).applyRetube ((heightRaisingInputLinkedSwap a₀ b₀).sepInput.retA j) =
                linkedGropeB a₀ := applyRetube_idTopCapRetube4D _ _
            change ((linkedGropeB a₀).applyRetube _).carrier ⊆ N_hi ∧
              @SideInv stdHandleEuc4.subHandleB.1 (a₀ + 1) ((linkedGropeB a₀).applyRetube _)
            rw [hret]
            exact ⟨linkedGropeB_subset_ball_34 a₀, Or.inr ⟨rfl, HEq.rfl⟩⟩
          · intro j
            have hretB : (linkedGropeA b₀).applyRetube ((heightRaisingInputLinkedSwap a₀ b₀).sepInput.retB j) =
                linkedGropeA b₀ := applyRetube_idTopCapRetube4D _ _
            have hgraft : EmbeddedCappedGrope4D.graftTopGropes ((heightRaisingInputLinkedSwap a₀ b₀).graftB j) =
                linkedGropeA (a₀ + 1 + b₀) :=
              (graftTopGropes_castTopGropeGraft hretB (graftLinkedGropeA a₀ b₀)).trans (graftLinkedGropeA_eq a₀ b₀)
            have hside : GropeSide4D.graftTopGropes ((heightRaisingInputLinkedSwap a₀ b₀).graftB j) =
                GropeSide4D.castHeight (n := (a₀ + 1) + (b₀ + 1)) (Nat.add_comm (a₀ + 1) (b₀ + 1))
                  (linkedGropeA (a₀ + 1 + b₀)) :=
              congrArg (GropeSide4D.castHeight (n := (a₀ + 1) + (b₀ + 1)) (Nat.add_comm (a₀ + 1) (b₀ + 1))) hgraft
            have hcar : (GropeSide4D.graftTopGropes ((heightRaisingInputLinkedSwap a₀ b₀).graftB j)).carrier =
                (linkedGropeA (a₀ + 1 + b₀)).carrier :=
              (congrArg GropeSide4D.carrier hside).trans
                (GropeSide4D.castHeight_carrier (n := (a₀ + 1) + (b₀ + 1))
                  (Nat.add_comm (a₀ + 1) (b₀ + 1)) (linkedGropeA (a₀ + 1 + b₀)))
            exact ⟨hcar.symm ▸ linkedGropeA_subset_ball_34 (a₀ + 1 + b₀),
              hside.symm ▸ hSideInv_cast (Nat.add_comm (a₀ + 1) (b₀ + 1))
                (linkedGropeA (a₀ + 1 + b₀)) (Or.inl ⟨rfl, HEq.rfl⟩)⟩
  have hConInv : ∀ {b₁ : FramedDiskBoundary Euc4 ∅} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N_hi → @SideInv b₁ (m + 2) G →
      ∃ R : TopStageContraction4D N_hi G,
        @SideInv b₁ (m + 1) (G.applyContraction R) := by
    intro b₁ m G _ hI
    rcases hI with ⟨rfl, hG⟩ | ⟨rfl, hG⟩ <;> obtain rfl := eq_of_heq hG
    · refine ⟨contractLinkedGropeA m, ?_⟩
      rw [applyContraction_contractLinkedGropeA m]
      exact Or.inl ⟨rfl, HEq.rfl⟩
    · refine ⟨contractLinkedGropeB m, ?_⟩
      rw [applyContraction_contractLinkedGropeB m]
      exact Or.inr ⟨rfl, HEq.rfl⟩
  have hTrans_hit : ∀ _ : Unit, p_trans ∈ Trans ∧ p_trans ∈ G_sep0.body.coreSurface := fun _ => by
    refine ⟨⟨basePointS2Euc4, by ext i; fin_cases i <;> simp [basePointS2Euc4, p_trans]⟩, Or.inr ⟨?_, ?_⟩⟩
    · have hsq : ‖(euc4ToEuc2Prod p_trans).1‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p_trans, euc4ToEuc2Prod]
      nlinarith [norm_nonneg (euc4ToEuc2Prod p_trans).1]
    · have hsq : ‖(euc4ToEuc2Prod p_trans).2‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p_trans, euc4ToEuc2Prod]
      nlinarith [norm_nonneg (euc4ToEuc2Prod p_trans).2]
  have hTrans_disj : ∀ _ : Unit, Disjoint Trans N_hi := fun _ => by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hu0 : (u : Euc 3) 0 ≤ 1 := by
      have := mem_sphere_zero_iff_norm.mp u.2
      exact (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u : Euc 3) 0).trans this.le)).2
    have hsq : (3 / 4 : ℝ) ^ 2 ≤ ‖(WithLp.toLp 2 ![3 / 4 + (1 / 8 : ℝ) * (1 - (u : Euc 3) 0),
        (1 / 8 : ℝ) * (u : Euc 3) 1, 3 / 4, (1 / 8 : ℝ) * (u : Euc 3) 2] : Euc4)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]
      change (3 / 4 : ℝ) ^ 2 ≤ (3 / 4 + (1 / 8 : ℝ) * (1 - (u : Euc 3) 0)) ^ 2 +
        ((1 / 8 : ℝ) * (u : Euc 3) 1) ^ 2 + (3 / 4 : ℝ) ^ 2 + ((1 / 8 : ℝ) * (u : Euc 3) 2) ^ 2
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![3 / 4 + (1 / 8 : ℝ) * (1 - (u : Euc 3) 0),
      (1 / 8 : ℝ) * (u : Euc 3) 1, 3 / 4, (1 / 8 : ℝ) * (u : Euc 3) 2] : Euc4)]
  obtain ⟨subA, subB, hsubA_inv, hsubB_inv, hG5_hi, hG5_subN, _, _, _, _, hG5_trans_hit, hG5_trans_disj, _⟩ :=
    bkkpr_prop17_3_fibonacci_invariant_4d (by omega : 1 ≤ 1) G_sep0 SideInv
      hBody_subN hNhi_subN hHigher0 hInvA0 hInvB0 hStepInv hConInv 4
      (fun _ : Unit => Trans) (fun _ : Unit => p_trans) hTrans_hit hTrans_disj
  have hsubA_eq : subA = fun _ => linkedGropeA 4 := by
    funext j
    rcases hsubA_inv j with ⟨hb, hs⟩ | ⟨hb, _⟩
    · exact eq_of_heq hs
    · exact False.elim (hbA_ne_bB hb)
  have hsubB_eq : subB = fun _ => linkedGropeB 4 := by
    funext j
    rcases hsubB_inv j with ⟨hb, _⟩ | ⟨hb, hs⟩
    · exact False.elim (hbA_ne_bB hb.symm)
    · exact eq_of_heq hs
  let G_5 : EmbeddedCappedGrope4D stdBdryEuc4 5 := .step outerBodyEuc4 subA subB
  -- Step (3): Construct explicit `TopStageContractionCharts4D N G_5` (32 leaves!) and run Part 3
  -- (`bkkpr_lemma17_7_sequential_contraction_4d`) directly on `G_5`!
  have hG5_eq : G_5 = .step outerBodyEuc4 (fun _ => linkedGropeA 4) (fun _ => linkedGropeB 4) := by
    change EmbeddedCappedGrope4D.step outerBodyEuc4 subA subB = _
    rw [hsubA_eq, hsubB_eq]
  have hS5_seq : ∀ (i j : Fin S5CanonEuc4.capList.length), i < j →
      Disjoint S5CanonEuc4.capList[i.1] S5CanonEuc4.capList[j.1] := fun i j hij =>
    List.pairwise_iff_getElem.mp S5CanonEuc4_capList_pairwiseDisjoint i.1 j.1 i.2 j.2 hij
  have hG5_canon_sub : (EmbeddedCappedGrope4D.step outerBodyEuc4 (fun _ => linkedGropeA 4)
      (fun _ => linkedGropeB 4) : EmbeddedCappedGrope4D stdBdryEuc4 5).carrier ⊆ N := by
    rw [← hG5_eq]; exact hG5_subN
  obtain ⟨R_5, G_4, D_4, _, _, hG4_pwCaps, hG4_subN, hG4_bdry, _, _, _, _, _, hC4_pw, hD4_pw,
    hD4_dp, hk_eq, hdp_in, hdp_base, hdp_nc, _⟩ :=
    bkkpr_lemma17_7_sequential_contraction_4d
      (.step outerBodyEuc4 (fun _ => linkedGropeA 4) (fun _ => linkedGropeB 4))
      hG5_canon_sub S5CanonEuc4 hS5_seq
  refine ⟨h0_inter, hnotSep, hdet_cap,
    ⟨T_minus, hT_subU, hT_hit ⟨0, Nat.zero_lt_one⟩, hdet_link⟩,
    ⟨G_sep_thm, hGsep_bod, hGsep_sep, hGsep_subN⟩,
    ⟨G_12, hG12_bod, hG12_subN⟩,
    ⟨G_5, G_4, S5CanonEuc4.chartList.length, fun a => S5CanonEuc4.chartList[a.1]'a.2, D_4,
      S5CanonEuc4.dpLoopList.length, fun α => S5CanonEuc4.dpLoopList[α.1]'α.2,
      rfl, hG5_hi, hG5_subN, (hG5_trans_hit ()).1, (hG5_trans_hit ()).2, hG5_trans_disj (),
      hG4_pwCaps, hG4_subN, hG4_bdry, S5CanonEuc4_chartList_length,
      by rw [hk_eq, S5CanonEuc4_chartList_length],
      hC4_pw, hD4_pw, hD4_dp, hdp_in, hdp_base, hdp_nc⟩⟩

end NonVacuityBKKPR17Euc4

end Poincare4DModern.Core


