import H2JInwardField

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

/-- A total raw read whose clamp is inactive on the pushed bottom band. -/
def bottomPreimage (b : ℝ) (x : W U) : W U :=
  let t := max 0 (min (1/2 : ℝ) (2*level U x-b))
  have h₀ : 0 ≤ t := le_max_left _ _
  have h₁ : t < 1 := max_lt (by norm_num) ((min_le_left _ _).trans_lt (by norm_num))
  ⟨(x.val.1,⟨t,h₀,h₁.le⟩),Or.inl h₁⟩

def bottomReadBand (b : ℝ) : Set (W U) := level U ⁻¹' Icc (b/2) (3*b/4)

private theorem bottomPreimage_level {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    {x : W U} (hx : x ∈ bottomReadBand (U := U) b) :
    level U (bottomPreimage b x) = 2*level U x-b := by
  have hl : b/2 ≤ level U x := hx.1
  have hh : level U x ≤ 3*b/4 := hx.2
  change max 0 (min (1/2) (2*level U x-b)) = 2*level U x-b
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

private theorem bottomPreimage_coordinates {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    {x y : W U} (hx : x ∈ bottomReadBand (U := U) b) (hy : y ∈ bottomReadBand (U := U) b)
    (hs : y ∈ (extChartAt nativeModel x).source) :
    let x₀ := bottomPreimage b x
    let y₀ := bottomPreimage b y
    y₀ ∈ (extChartAt nativeModel x₀).source ∧
      extChartAt nativeModel x₀ y₀ = (bottomAffine b).symm (extChartAt nativeModel x y) := by
  let x₀ := bottomPreimage b x
  let y₀ := bottomPreimage b y
  have hxlt : level U x < 1 := lt_of_le_of_lt hx.2 (by linarith)
  have h₀ : level U x₀ < 1 := by rw [bottomPreimage_level hb hb' hx]; linarith [hx.2]
  have hy₀ : level U y₀ < 1 := by rw [bottomPreimage_level hb hb' hy]; linarith [hy.2]
  refine ⟨(extChart_left_source x₀ y₀ h₀).2 ⟨((extChart_left_source x y hxlt).1 hs).1,hy₀⟩,?_⟩
  apply ext_depth_pair_eq
  · rw [extChart_first x₀ y₀]
    change chartAt Euclidean4 x.val.1 y.val.1 = (extChartAt nativeModel x y).1
    exact (extChart_first x y).symm
  · rw [bottomAffine_symm_normal,extChart_left_depth x y hxlt,extChart_left_depth x₀ y₀ h₀,
      bottomPreimage_level hb hb' hy]

/-- Local affine reads extend the raw smooth cut through the new physical
level everywhere on the pushed bottom strip. -/
theorem local_bottom_read {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) {f : W U → ℝ}
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) {x : W U}
    (hx : x ∈ bottomReadBand (U := U) b) :
    ∃ A : Set (W U), IsOpen A ∧ x ∈ A ∧ ∃ F : W U → ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ F A ∧
      EqOn F (f ∘ bottomPreimage b) (A ∩ bottomReadBand (U := U) b) := by
  let x₀ := bottomPreimage b x
  obtain ⟨V,hV,hzV,_,F,hF,hread⟩ := exists_trim_ambient_function x₀ hf
  let e := interiorChart nativeModel ∞ x
  have hlow : b/2 ≤ level U x := hx.1
  have hhigh : level U x ≤ 3*b/4 := hx.2
  have hs : x ∈ e.source := (mem_interiorChart_source_iff nativeModel ∞ x).2
    (nativeInterior_of_strict_level x ⟨by linarith,by linarith⟩)
  let l := (bottomAffine b).symm
  let A := e.source ∩ (l ∘ e) ⁻¹' V
  have hpc : ContinuousOn (l ∘ e) e.source :=
    l.continuous.comp_continuousOn e.toOpenPartialHomeomorph.continuousOn
  have hAo : IsOpen A := hpc.isOpen_inter_preimage e.open_source hV
  have hxV : (l ∘ e) x ∈ V := by
    have hs₀ := mem_extChartAt_source (I := nativeModel) x
    have hr := (bottomPreimage_coordinates hb hb' hx hx hs₀).2
    change extChartAt nativeModel x₀ x₀ = (l ∘ e) x at hr
    exact hr ▸ hzV
  refine ⟨A,hAo,⟨hs,hxV⟩,F ∘ l ∘ e,?_,?_⟩
  · have hle : ContMDiffOn nativeModel shellEuclidean ∞ (l ∘ e) A :=
      l.contDiff.contMDiff.comp_contMDiffOn (e.contMDiffOn.mono inter_subset_left)
    exact (contMDiffOn_iff_contDiffOn.mpr hF).comp hle (fun _ h => h.2)
  · intro y hy
    have hys : y ∈ (extChartAt nativeModel x).source := by
      have h : y ∈ e.source := hy.1.1
      change y ∈ (interiorChart nativeModel ∞ x).source at h
      rw [interiorChart_source] at h
      rw [extChartAt_source]
      exact h.1
    obtain ⟨hy₀s,he⟩ := bottomPreimage_coordinates hb hb' hx hy.2 hys
    change F ((l ∘ e) y) = f (bottomPreimage b y)
    change (extChartAt nativeModel x₀) (bottomPreimage b y) = (l ∘ e) y at he
    rw [← he]
    have ht := (extChartAt nativeModel x₀).map_source hy₀s
    rw [hread _ ⟨he.symm ▸ hy.1.2,extChartAt_target_subset_range _ ht⟩,
      (extChartAt nativeModel x₀).left_inv hy₀s]

/-- A global ambient depth for the pushed bottom cut, assembled by
partition of unity with exact values on the whole closed read strip. -/
theorem smooth_bottom_read (seed : OriginalRealization U) {b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/4) {f : W U → ℝ} (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) :
    ∃ F : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F ∧
      EqOn F (f ∘ bottomPreimage b) (bottomReadBand (U := U) b) := by
  classical
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let K := bottomReadBand (U := U) b
  let T := fun x : W U => if x ∈ K then {(f ∘ bottomPreimage b) x} else (univ : Set ℝ)
  have hK : IsClosed K := isClosed_Icc.preimage (continuous_level U)
  have hconv : ∀ x, Convex ℝ (T x) := by
    intro x
    by_cases hx : x ∈ K <;> simp [T,hx,convex_univ]
  have hloc : ∀ x, ∃ V ∈ 𝓝 x, ∃ F : W U → ℝ,
      ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ F V ∧ ∀ y ∈ V, F y ∈ T y := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨A,hA,hxA,F,hFs,hF⟩ := local_bottom_read hb hb' hf hx
      refine ⟨A,hA.mem_nhds hxA,F,hFs,?_⟩
      intro y hy
      by_cases hyK : y ∈ K
      · simpa [T,hyK] using hF ⟨hy,hyK⟩
      · simp [T,hyK]
    · refine ⟨Kᶜ,hK.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      change y ∉ K at hy
      simp [T,hy]
  obtain ⟨F,hmem⟩ := exists_contMDiffMap_forall_mem_convex_of_local nativeModel hconv hloc
  exact ⟨F,F.contMDiff,fun x hx => by simpa [T,show x ∈ K from hx] using hmem x⟩

end Poincare4D.H2J
