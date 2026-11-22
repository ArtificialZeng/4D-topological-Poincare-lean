import H2JBottomDepth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport DifferentialGeometry.Manifold DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def backedByCap (U : Opens P) : Set (W U) := (fun x : W U => x.val.1) ⁻¹' (U : Set P)

theorem backedByCap_open (U : Opens P) : IsOpen (backedByCap U) :=
  U.isOpen.preimage (continuous_fst.comp continuous_subtype_val)

def topPreimage (b : ℝ) (x : W U) : W U := by
  classical
  exact if h : x.val.1 ∈ U then ⟨(x.val.1,projIcc 0 1 zero_le_one (2*level U x-1+b)),Or.inr h⟩ else x

def topReadBand (b : ℝ) : Set (W U) := backedByCap U ∩ level U ⁻¹' Icc (1-3*b/4) (1-b/2)

private theorem topPreimage_eq {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) {x : W U}
    (hx : x ∈ topReadBand (U := U) b) :
    (topPreimage b x).val.1 = x.val.1 ∧ level U (topPreimage b x) = 2*level U x-1+b := by
  have hlo : 1-3*b/4 ≤ level U x := hx.2.1
  have hhi : level U x ≤ 1-b/2 := hx.2.2
  have hU : x.val.1 ∈ U := hx.1
  have hlev : 2*level U x-1+b ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  unfold topPreimage
  rw [dite_eq_left hU]
  exact ⟨rfl,congrArg Subtype.val (projIcc_of_mem zero_le_one hlev)⟩

private theorem extChart_right_depth (x y : W U) (hx : level U x = 1) :
    shellNormal (extChartAt nativeModel x y) = 1-level U y := by
  change (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) x.val y.val).2 0 = _
  rw [extChartAt_prod]
  change extChartAt (𝓡∂ 1) x.val.2 y.val.2 0 = _
  rw [extChartAt,Icc_chartedSpaceChartAt_of_top_le hx.ge]
  rfl

private theorem extChart_right_source (x y : W U) (hx : level U x = 1) :
    y ∈ (extChartAt nativeModel x).source ↔
      y.val.1 ∈ (chartAt Euclidean4 x.val.1).source ∧ 0 < level U y := by
  rw [extChartAt_source]
  change y ∈ ((chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) x.val).subtypeRestr
    (show Nonempty (CappedBoundary.cappedOpen U) from ⟨x⟩)).source ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  change y.val ∈ ((chartAt Euclidean4 x.val.1).prod (chartAt (EuclideanHalfSpace 1) x.val.2)).source ↔ _
  rw [Icc_chartedSpaceChartAt_of_top_le hx.ge]
  rfl

private def topCoordRead (b : ℝ) (c : Bool) (z : ShellE) : ShellE :=
  (z.1,shellOne (if c then 2-2*shellNormal z-b else 2*shellNormal z-1+b))

private theorem topCoordRead_smooth (b : ℝ) (c : Bool) : ContDiff ℝ ∞ (topCoordRead b c) := by
  cases c <;> unfold topCoordRead <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

private theorem topPreimage_coordinates {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) {x y : W U}
    (hx : x ∈ topReadBand (U := U) b) (hy : y ∈ topReadBand (U := U) b)
    (hstrict : level U (topPreimage b x) < 1 → level U (topPreimage b y) < 1)
    (hs : y ∈ (extChartAt nativeModel x).source) :
    let x₀ := topPreimage b x
    let y₀ := topPreimage b y
    y₀ ∈ (extChartAt nativeModel x₀).source ∧ extChartAt nativeModel x₀ y₀ =
      topCoordRead b (decide (level U x₀ = 1)) (extChartAt nativeModel x y) := by
  let x₀ := topPreimage b x
  let y₀ := topPreimage b y
  obtain ⟨hx₁,hx₂⟩ := topPreimage_eq hb hb' hx
  obtain ⟨hy₁,hy₂⟩ := topPreimage_eq hb hb' hy
  have hxlt : level U x < 1 := hx.2.2.trans_lt (by linarith)
  have hf : y₀.val.1 ∈ (chartAt Euclidean4 x₀.val.1).source := by
    change (topPreimage b y).val.1 ∈ (chartAt Euclidean4 (topPreimage b x).val.1).source
    rw [hx₁,hy₁]
    exact ((extChart_left_source x y hxlt).1 hs).1
  have hypos : 0 < level U y₀ := by change 0 < level U (topPreimage b y); rw [hy₂]; linarith [hy.2.1,hy.2.2]
  have hread := extChart_left_depth x y hxlt
  have exact_first : (extChartAt nativeModel x₀ y₀).1 = (extChartAt nativeModel x y).1 := by
    rw [extChart_first,extChart_first]
    change chartAt Euclidean4 (topPreimage b x).val.1 (topPreimage b y).val.1 = _
    rw [hx₁,hy₁]
  by_cases hh : level U x₀ = 1
  · refine ⟨(extChart_right_source x₀ y₀ hh).2 ⟨hf,hypos⟩,?_⟩
    apply ext_depth_pair_eq
    · exact exact_first
    rw [extChart_right_depth x₀ y₀ hh]
    change 1-level U (topPreimage b y) = shellOne (if decide (level U x₀ = 1) then
      2-2*shellNormal (extChartAt nativeModel x y)-b else
      2*shellNormal (extChartAt nativeModel x y)-1+b) 0
    rw [shellOne_coord,hy₂,hread]
    simp [hh]
    ring
  · have hxl : level U x₀ < 1 := lt_of_le_of_ne x₀.val.2.property.2 hh
    refine ⟨(extChart_left_source x₀ y₀ hxl).2 ⟨hf,hstrict hxl⟩,?_⟩
    apply ext_depth_pair_eq
    · exact exact_first
    rw [extChart_left_depth x₀ y₀ hxl]
    change level U (topPreimage b y) = shellOne (if decide (level U x₀ = 1) then
      2-2*shellNormal (extChartAt nativeModel x y)-b else
      2*shellNormal (extChartAt nativeModel x y)-1+b) 0
    rw [shellOne_coord,hy₂,hread]
    simp [hh]

/-- Local top depth read. The cap condition is indispensable when the
inverse affine formula returns to level 1 of the capped cylinder. -/
theorem local_top_read {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) {f : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) {x : W U}
    (hx : x ∈ topReadBand (U := U) b) :
    ∃ A : Set (W U), IsOpen A ∧ x ∈ A ∧ ∃ F : W U → ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ F A ∧
      EqOn F (f ∘ topPreimage b) (A ∩ topReadBand (U := U) b) := by
  classical
  let x₀ := topPreimage b x
  obtain ⟨V,hV,hzV,_,F,hF,hR⟩ := exists_trim_ambient_function x₀ hf
  let e := interiorChart nativeModel ∞ x
  have hlow : 1-3*b/4 ≤ level U x := hx.2.1
  have hhigh : level U x ≤ 1-b/2 := hx.2.2
  have hxs : x ∈ e.source := (mem_interiorChart_source_iff nativeModel ∞ x).2
    (nativeInterior_of_strict_level x ⟨by linarith,by linarith⟩)
  let H : Set (W U) := if level U x₀ < 1 then level U ⁻¹' Iio (1-b/2) else univ
  have hH : IsOpen H := by
    by_cases h : level U x₀ < 1
    · simpa [H,h] using (isOpen_Iio.preimage (continuous_level U) : IsOpen (level U ⁻¹' Iio (1-b/2)))
    · simp [H,h]
  have hHx : x ∈ H := by
    by_cases ht : level U x₀ < 1
    · have h := (topPreimage_eq hb hb' hx).2
      have ht' : level U x < 1-b/2 := by dsimp [x₀] at ht; linarith
      simpa [H,ht] using ht'
    · simp [H,ht]
  let l := topCoordRead b (decide (level U x₀ = 1))
  let A := (e.source ∩ (l ∘ e) ⁻¹' V) ∩ H
  have hc : ContinuousOn (l ∘ e) e.source :=
    (topCoordRead_smooth _ _).continuous.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn
  have hA : IsOpen A := (hc.isOpen_inter_preimage e.open_source hV).inter hH
  have hxV : (l ∘ e) x ∈ V := by
    have hr := (topPreimage_coordinates hb hb' hx hx id (mem_extChartAt_source (I := nativeModel) x)).2
    change extChartAt nativeModel x₀ x₀ = (l ∘ e) x at hr
    exact hr ▸ hzV
  refine ⟨A,hA,⟨⟨hxs,hxV⟩,hHx⟩,F ∘ l ∘ e,?_,?_⟩
  · have hl : ContMDiffOn nativeModel shellEuclidean ∞ (l ∘ e) A :=
      (topCoordRead_smooth _ _).contMDiff.comp_contMDiffOn
        (e.contMDiffOn.mono (inter_subset_left.trans inter_subset_left))
    exact (contMDiffOn_iff_contDiffOn.mpr hF).comp hl (fun _ h => h.1.2)
  · intro y hy
    have hys : y ∈ (extChartAt nativeModel x).source := by
      have hh : y ∈ (interiorChart nativeModel ∞ x).source := hy.1.1.1
      rw [interiorChart_source] at hh
      rw [extChartAt_source]
      exact hh.1
    have hstrict (hh : level U x₀ < 1) : level U (topPreimage b y) < 1 := by
      have hY : y ∈ H := hy.1.2
      have ht : level U y < 1-b/2 := by simpa [H,hh] using hY
      rw [(topPreimage_eq hb hb' hy.2).2]
      linarith
    obtain ⟨hy₀s,he⟩ := topPreimage_coordinates hb hb' hx hy.2 hstrict hys
    change F ((l ∘ e) y) = f (topPreimage b y)
    change extChartAt nativeModel x₀ (topPreimage b y) = (l ∘ e) y at he
    rw [← he]
    have ht := (extChartAt nativeModel x₀).map_source hy₀s
    rw [hR _ ⟨he.symm ▸ hy.1.1.2,extChartAt_target_subset_range _ ht⟩,
      (extChartAt nativeModel x₀).left_inv hy₀s]

/-- Global smooth read on any closed part of the actual cap-backed top
strip. Compact collar clearances give such closed read sets. -/
theorem smooth_top_read_on_closed (seed : OriginalRealization U) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/4) {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f)
    {K : Set (W U)} (hK : IsClosed K) (hKB : K ⊆ topReadBand (U := U) b) :
    ∃ F : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F ∧ EqOn F (f ∘ topPreimage b) K := by
  classical
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let T := fun x : W U => if x ∈ K then {(f ∘ topPreimage b) x} else (univ : Set ℝ)
  have hconv : ∀ x, Convex ℝ (T x) := by
    intro x
    by_cases hx : x ∈ K <;> simp [T,hx,convex_univ]
  have hloc : ∀ x, ∃ V ∈ 𝓝 x, ∃ F : W U → ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ F V ∧ ∀ y ∈ V, F y ∈ T y := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨A,hA,hxA,F,hFs,hF⟩ := local_top_read hb hb' hf (hKB hx)
      refine ⟨A,hA.mem_nhds hxA,F,hFs,?_⟩
      intro y hy
      by_cases hyK : y ∈ K
      · simpa [T,hyK] using hF ⟨hy,hKB hyK⟩
      · simp [T,hyK]
    · refine ⟨Kᶜ,hK.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      change y ∉ K at hy
      simp [T,hy]
  obtain ⟨F,hmem⟩ := exists_contMDiffMap_forall_mem_convex_of_local nativeModel hconv hloc
  exact ⟨F,F.contMDiff,fun x hx => by simpa [T,hx] using hmem x⟩

end Poincare4D.H2J
