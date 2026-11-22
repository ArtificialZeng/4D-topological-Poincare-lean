import H2JNativeFlow
import H2JFieldChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J H2R5 A2X NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def axisRead (f g : W U → ℝ) (v : ℝ × ℝ) (x : W U) : Set (TangentSpace nativeModel x) :=
  {w | mvfderiv nativeModel f x w = v.1 ∧ mvfderiv nativeModel g x w = v.2}

theorem axisRead_convex (f g : W U → ℝ) (v : ℝ × ℝ) (x : W U) : Convex ℝ (axisRead f g v x) := by
  change Convex ℝ (((mvfderiv nativeModel f x) ⁻¹' {v.1}) ∩ ((mvfderiv nativeModel g x) ⁻¹' {v.2}))
  exact ((convex_singleton _).linear_preimage (mvfderiv nativeModel f x).toLinearMap).inter
    ((convex_singleton _).linear_preimage (mvfderiv nativeModel g x).toLinearMap)

def LocalAxisFields (f g : W U → ℝ) (v : ℝ × ℝ) (K : Set (W U)) : Prop :=
  ∀ x ∈ K, ∃ S ∈ 𝓝 x, ∃ L : NativeField U,
    ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) S ∧
      ∀ y ∈ S, L y ∈ axisRead f g v y

theorem axis_affineChart {f g : W U → ℝ} (u : ℝ × ℝ)
    (hf : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (E : PartialDiffeomorph nativeModel shellEuclidean (W U) ShellE ∞)
    (c₁ c₂ : ℝ) (hread : ∀ y ∈ E.source, (f y,g y) = cornerDepths (E y) + (c₁,c₂)) :
    ∃ V : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle nativeModel (W U))) E.source ∧
      ∀ y ∈ E.source, V y ∈ axisRead f g u y := by
  obtain ⟨v,hv⟩ := cornerDepths_surjective u
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp cornerDepths
  let N := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp cornerDepths
  refine ⟨chartVelocity E v,chartVelocity_smooth E v,?_⟩
  intro y hy
  have hz : E y ∈ E.target := E.map_source hy
  have hl : f ∘ E.symm =ᶠ[𝓝 (E y)] fun z => L z + c₁ := by
    filter_upwards [E.open_target.mem_nhds hz] with z hzt
    have h := congrArg Prod.fst (hread (E.symm z) (E.map_target hzt))
    have he : E.toPartialEquiv (E.symm z) = z := E.right_inv hzt
    rw [he] at h
    exact h
  have hn : g ∘ E.symm =ᶠ[𝓝 (E y)] fun z => N z + c₂ := by
    filter_upwards [E.open_target.mem_nhds hz] with z hzt
    have h := congrArg Prod.snd (hread (E.symm z) (E.map_target hzt))
    have he : E.toPartialEquiv (E.symm z) = z := E.right_inv hzt
    rw [he] at h
    exact h
  refine ⟨?_,?_⟩
  · rw [chartVelocity_read E hf v hy,hl.fderiv_eq,fderiv_add_const,L.fderiv]
    exact congrArg Prod.fst hv
  · rw [chartVelocity_read E hg v hy,hn.fderiv_eq,fderiv_add_const,N.fderiv]
    exact congrArg Prod.snd hv

/-- A simultaneous field on the whole closed band, with support in one
specified compact clearance. The original exhaustion supplies countability. -/
theorem axisField_of_local (seed : OriginalRealization U) {f g : W U → ℝ} (v : ℝ × ℝ)
    {K A C : Set (W U)} (hK : IsClosed K) (hA : IsOpen A) (hC : IsCompact C)
    (hKA : K ⊆ A) (hAC : A ⊆ C) (hlocal : LocalAxisFields f g v K) :
    ∃ V : NativeField U,
      ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) ∧
      tsupport V ⊆ C ∧ IsCompact (tsupport V) ∧ ∀ x ∈ K, V x ∈ axisRead f g v x := by
  classical
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let T (x : W U) : Set (TangentSpace nativeModel x) :=
    if x ∈ K then axisRead f g v x else if x ∈ A then univ else {0}
  have hconv (x : W U) : Convex ℝ (T x) := by
    by_cases hx : x ∈ K
    · simpa [T,hx] using axisRead_convex f g v x
    · by_cases ha : x ∈ A
      · simp [T,hx,ha,convex_univ]
      · simp [T,hx,ha]
  have hloc (x : W U) : ∃ J ∈ 𝓝 x, ∃ V : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle nativeModel (W U))) J ∧
        ∀ y ∈ J, V y ∈ T y := by
    by_cases hx : x ∈ K
    · obtain ⟨J,hJ,V,hV,hj⟩ := hlocal x hx
      refine ⟨J ∩ A,inter_mem hJ (hA.mem_nhds (hKA hx)),V,hV.mono inter_subset_left,?_⟩
      intro y hy
      by_cases hyK : y ∈ K
      · simpa [T,hyK] using hj y hy.1
      · simp [T,hyK,hy.2]
    · have hzero : ContMDiff nativeModel nativeModel.tangent ∞
          (fun x : W U => (⟨x,(0 : TangentSpace nativeModel x)⟩ : TangentBundle nativeModel (W U))) :=
        contMDiff_zeroSection ℝ (TangentSpace nativeModel)
      refine ⟨Kᶜ,hK.isOpen_compl.mem_nhds hx,fun _ => 0,hzero.contMDiffOn,?_⟩
      intro y hy
      change y ∉ K at hy
      by_cases ha : y ∈ A <;> simp [T,hy,ha]
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := nativeModel) (n := (⊤ : ℕ∞)) (F_fiber := ShellE) (TangentSpace nativeModel) T hconv hloc
  have hzero : ∀ x ∉ A, s x = 0 := by
    intro x hx
    have h := hs x
    simpa [T,hx,show x ∉ K from fun hn => hx (hKA hn)] using h
  have hsup : tsupport (fun x => s x) ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hxc
    exact hx (hzero x (fun ha => hxc (hAC ha)))
  refine ⟨fun x => s x,s.contMDiff,hsup,hC.of_isClosed_subset isClosed_closure hsup,?_⟩
  intro x hx
  simpa [T,hx] using hs x

end Poincare4D.H2K
