import I4XStatements
import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

private def sideRetract (R : OriginalRealization U) (s : Side) : C(W U, W U) :=
  match s with
  | .bottom => (bottom (U : Set P)).comp R.bottom_retraction
  | .top => (top (U : Set P)).comp R.top_retraction

private theorem sideRetract_mem (R : OriginalRealization U) (s : Side) (x : W U) :
    sideRetract R s x ∈ sideSet U s := by
  cases s with
  | bottom => exact ⟨R.bottom_retraction x, rfl⟩
  | top => exact ⟨R.top_retraction x, rfl⟩

private theorem sideRetract_fixed (R : OriginalRealization U) (s : Side) {x : W U}
    (hx : x ∈ sideSet U s) : sideRetract R s x = x := by
  cases s with
  | bottom =>
    obtain ⟨p, rfl⟩ := hx
    exact congrArg (bottom (U : Set P)) (DFunLike.congr_fun R.bottom_retracts p)
  | top =>
    obtain ⟨p, rfl⟩ := hx
    exact congrArg (top (U : Set P)) (DFunLike.congr_fun R.top_retracts p)

/-- The actual selected ambient side, even as a subtype of the compact enlargement,
is an integral H₁-zero retract of the original contractible W. -/
theorem ambientSide_h1_subsingleton (R : OriginalRealization U) (n : ℕ) (X : Set (W U)) :
    Subsingleton (integralSingularHomology 1
      ({x | x.val ∈ sideSet U (minusSide n)} : Set (ambientBase n X))) := by
  let V : Set (ambientBase n X) := {x | x.val ∈ sideSet U (minusSide n)}
  let j : C(V, W U) := (singularSubspaceInclusion (ambientBase n X)).comp
    (singularSubspaceInclusion V)
  let r : C(W U, V) :=
    ⟨fun x => ⟨⟨sideRetract R (minusSide n) x, Or.inl (sideRetract_mem R _ x)⟩,
        sideRetract_mem R _ x⟩, ((sideRetract R _).continuous.subtype_mk _).subtype_mk _⟩
  have hr : r.comp j = ContinuousMap.id V := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact sideRetract_fixed R _ x.property
  let _ := R.contractible
  let _ := integralSingularHomology_subsingleton_of_contractible 1 (by decide) (W U)
  have hm := integralSingularHomologyMap_comp 1 j r
  rw [hr, integralSingularHomologyMap_id] at hm
  refine ⟨fun x y => ?_⟩
  change x = y
  have hxy : integralSingularHomologyMap 1 j x = integralSingularHomologyMap 1 j y :=
    Subsingleton.elim _ _
  have hx := DFunLike.congr_fun hm x
  have hy := DFunLike.congr_fun hm y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  exact hx.trans ((congrArg (integralSingularHomologyMap 1 r) hxy).trans hy.symm)

/-- The finite-generation deduction uses the original pair connecting map.
The sole compact homology input is degree one on the actual compact pair. -/
theorem finiteGeneration_of_compact_pair (R : OriginalRealization U)
    (hcol : CollarExcisionLeaf R) (hcmp : CompactSideExcisionLeaf R)
    (hfinite : CompactPairFiniteLeaf R) : FiniteGenerationLeaf R := by
  intro d m n h X N hX
  let B := ambientBase n X
  let V : Set B := {x | x.val ∈ sideSet U (minusSide n)}
  let _ := hfinite d m n h X N hX
  let _ : Module.Finite ℤ (integralRelativeHomology 1 V) :=
    Module.Finite.of_surjective
      (integralRelativeHomologyMap 1 _ (compactSide_maps n X)) (hcmp d m n h X N hX).2
  have hz := ambientSide_h1_subsingleton R n X
  have hinj : Injective (integralAbsoluteToRelative 1 V) := by
    apply (LinearMap.injective_iff_eq_zero_of_exact (integralRelative_exact_absolute 1 V)).mpr
    ext a
    have ha : a = 0 := hz.allEq a 0
    simp [ha]
  let _ : Module.Finite ℤ (integralSingularHomology 1 B) :=
    Module.Finite.of_injective (integralAbsoluteToRelative 1 V) hinj
  let _ := R.contractible
  let e := integralRelativeConnectingEquivOfContractible 1 (by decide) B
  exact Module.Finite.of_injective (e.toLinearMap.comp
    (integralRelativeHomologyMap 2 (singularSubspaceInclusion X) (minusBoundary_maps n X)))
    (e.injective.comp (hcol d m n h X N hX).1)

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem finiteDiskSpan_of_finite (n : ℕ) (X : Set (W U))
    (hfinite : Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X)))
    (hspan : Submodule.span ℤ (diskClasses n X) = ⊤) : FiniteDiskSpan n X := by
  let _ := hfinite
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := ℤ)
    (M := integralRelativeHomology 2 (minusBoundary n X))
  have hT' : (↑T : Set (integralRelativeHomology 2 (minusBoundary n X))) ⊆
      Submodule.span ℤ (diskClasses n X) := by rw [hspan]; exact subset_univ _
  obtain ⟨S, hS, hTS⟩ := Submodule.subset_span_finite_of_subset_span hT'
  refine ⟨S, hS, top_unique ?_⟩
  rw [← hT]
  exact Submodule.span_le.mpr hTS

end Poincare4D.H1.Handle.I4X
