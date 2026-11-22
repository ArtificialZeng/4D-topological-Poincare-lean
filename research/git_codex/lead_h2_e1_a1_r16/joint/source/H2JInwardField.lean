import H2JStatements
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev NativeField (U : Opens P) := ∀ x : W U, TangentSpace nativeModel x

def inwardDirections (f g : W U → ℝ) (x : W U) : Set (TangentSpace nativeModel x) :=
  {v | mvfderiv nativeModel f x v = 1 ∧ mvfderiv nativeModel g x v = 1}

theorem inwardDirections_convex (f g : W U → ℝ) (x : W U) :
    Convex ℝ (inwardDirections f g x) := by
  change Convex ℝ (((mvfderiv nativeModel f x) ⁻¹' ({1} : Set ℝ)) ∩
    ((mvfderiv nativeModel g x) ⁻¹' ({1} : Set ℝ)))
  exact ((convex_singleton (1:ℝ)).linear_preimage (mvfderiv nativeModel f x).toLinearMap).inter
    ((convex_singleton (1:ℝ)).linear_preimage (mvfderiv nativeModel g x).toLinearMap)

/-- Local sections can be given on different charts, with no transition
agreement. On the same closed band all satisfy the two fixed derivatives. -/
def LocalInwardFields (f g : W U → ℝ) (K : Set (W U)) : Prop :=
  ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∃ L : NativeField U,
    ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) V ∧
      ∀ y ∈ V, L y ∈ inwardDirections f g y

/-- A simultaneous field on the whole closed band, with support in one
specified compact clearance. The original exhaustion supplies countability. -/
theorem inwardField_of_local (seed : OriginalRealization U) {f g : W U → ℝ}
    {K A C : Set (W U)} (hK : IsClosed K) (hA : IsOpen A) (hC : IsCompact C)
    (hKA : K ⊆ A) (hAC : A ⊆ C) (hlocal : LocalInwardFields f g K) :
    ∃ V : NativeField U,
      ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) ∧
      tsupport V ⊆ C ∧ IsCompact (tsupport V) ∧ ∀ x ∈ K, V x ∈ inwardDirections f g x := by
  classical
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let T (x : W U) : Set (TangentSpace nativeModel x) :=
    if x ∈ K then inwardDirections f g x else if x ∈ A then univ else {0}
  have hconv (x : W U) : Convex ℝ (T x) := by
    by_cases hx : x ∈ K
    · simpa [T,hx] using inwardDirections_convex f g x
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

end Poincare4D.H2J
