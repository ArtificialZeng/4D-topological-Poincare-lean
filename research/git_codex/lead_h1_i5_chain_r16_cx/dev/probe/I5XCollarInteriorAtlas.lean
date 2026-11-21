import I5XCollarAssembly
import DifferentialGeometry.Topology.Manifold.ContMDiff.Interior
import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior
import ReferenceEmbeddedSlices

noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev I5CollarInterior (U : Opens P) := intrinsicInterior nativeModel ∞ (by simp) (M := W U)

instance : ChartedSpace DGP.nativeCoords (I5CollarInterior U) :=
  interiorChartedSpace nativeModel ∞

private def interiorCoords : DGP.nativeCoords ≃L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [DGP.nativeCoords, Euclidean4, Disk, Module.finrank_prod])

abbrev i5CollarInteriorModel := (𝓘(ℝ, DGP.nativeCoords)).transContinuousLinearEquiv interiorCoords

instance : IsManifold 𝓘(ℝ, DGP.nativeCoords) ∞ (I5CollarInterior U) :=
  interiorIsManifold nativeModel ∞

instance : i5CollarInteriorModel.Boundaryless where
  range_eq_univ := by
    rw [i5CollarInteriorModel, ModelWithCorners.transContinuousLinearEquiv_range,
      ModelWithCorners.range_eq_univ, image_univ]
    exact interiorCoords.surjective.range_eq

theorem i5CollarInterior_val_smooth :
    ContMDiff i5CollarInteriorModel nativeModel ∞ (Subtype.val : I5CollarInterior U → W U) := by
  have h : ContMDiff 𝓘(ℝ,DGP.nativeCoords) nativeModel ∞
      (Subtype.val : I5CollarInterior U → W U) :=
    contMDiff_intrinsicInterior_val nativeModel ∞ (by simp)
  simpa only [i5CollarInteriorModel, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left]
    using h

/-- The original defining scalar remains regular on the genuine boundaryless
native interior, in the five-coordinate model accepted by the loop engine. -/
theorem i5CollarInterior_level_regular {X : Set (W U)} (N : NeatFrontier U X)
    (x : I5CollarInterior U) (hx : N.ρ x.val = N.c) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt i5CollarInteriorModel
      (fun y : I5CollarInterior U => N.ρ y.val) x := by
  let f (y : I5CollarInterior U) := N.ρ y.val
  have hgold : ContMDiff nativeModel 𝓘(ℝ) ∞ f := N.smooth.comp contMDiff_subtype_val
  have hg : ContMDiff 𝓘(ℝ,DGP.nativeCoords) 𝓘(ℝ) ∞ f :=
    hgold.comp (contMDiff_interiorAtlas_id nativeModel ∞)
  have hi := mfderiv_interiorAtlas nativeModel hgold x
  have hu := mfderiv_openRestriction nativeModel N.smooth x x.property
  change mfderiv i5CollarInteriorModel 𝓘(ℝ) f x ≠ 0
  intro h0
  let e : Diffeomorph 𝓘(ℝ,DGP.nativeCoords) i5CollarInteriorModel
      (I5CollarInterior U) (I5CollarInterior U) ∞ :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv 𝓘(ℝ,DGP.nativeCoords)
      (I5CollarInterior U) interiorCoords
  have hcomp := mfderiv_comp x
    ((N.smooth.comp i5CollarInterior_val_smooth).mdifferentiableAt (by simp) (x := e x))
    (e.mdifferentiable (by simp) x)
  change mfderiv 𝓘(ℝ,DGP.nativeCoords) 𝓘(ℝ) f x =
    (mfderiv i5CollarInteriorModel 𝓘(ℝ) f x).comp
      (mfderiv 𝓘(ℝ,DGP.nativeCoords) i5CollarInteriorModel e x) at hcomp
  apply N.regular x hx
  refine (hi.trans hu).symm.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : DGP.nativeCoords →L[ℝ] ℝ => L v) hcomp
  have hzero := congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ =>
    L (mfderiv 𝓘(ℝ,DGP.nativeCoords) i5CollarInteriorModel e x v)) h0
  exact hv.trans hzero

/-- An actual four-dimensional coordinate slice on every interior point
of the neat frontier. The ambient scalar is one of the five coordinates. -/
theorem i5CollarInterior_level_chart {X : Set (W U)} (N : NeatFrontier U X)
    (x : I5CollarInterior U) (hx : x.val ∈ frontier X) :
    ∃ (ψ : OpenPartialHomeomorph (Fin 5 → ℝ) (I5CollarInterior U))
      (i : Fin 5) (r : ℝ), 0 < r ∧ ball 0 r ⊆ ψ.source ∧ ψ 0 = x ∧
      ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) i5CollarInteriorModel ∞ ψ ψ.source ∧
      ContMDiffOn i5CollarInteriorModel 𝓘(ℝ,Fin 5 → ℝ) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.source, N.ρ (ψ y).val = N.c + y i := by
  rw [neat_frontier_eq N] at hx
  have heq : N.ρ x.val = N.c := hx
  obtain ⟨ψ,i,r,hr,hball,hx0,hψ,hinv,hread⟩ :=
    DifferentialGeometry.Topology.IndexOnePartner.exists_levelChart
      (I := i5CollarInteriorModel) (N.smooth.comp i5CollarInterior_val_smooth)
      (i5CollarInterior_level_regular N x heq)
  refine ⟨ψ,i,r,hr,hball,hx0,hψ,hinv,fun y hy => (hread y hy).trans ?_⟩
  change N.ρ x.val + y i = N.c + y i
  rw [heq]

end Poincare4D.H1.Handle.I5X
