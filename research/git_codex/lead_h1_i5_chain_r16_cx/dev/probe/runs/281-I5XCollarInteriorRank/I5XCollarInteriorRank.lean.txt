import I5XCollarInteriorAtlas

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem i5CollarInterior_val_rank (x : I5CollarInterior U) :
    Injective (mfderiv i5CollarInteriorModel nativeModel
      (Subtype.val : I5CollarInterior U → W U) x) := by
  classical
  let A := I5CollarInterior U
  let q (y : W U) : A := if h : y ∈ A then ⟨y,h⟩ else x
  have he : ((Subtype.val : A → W U) ∘ q) =ᶠ[𝓝 x.val] id := by
    filter_upwards [A.isOpen.mem_nhds x.property] with y hy
    change y ∈ A at hy
    simp [q,hy]
  have hqOld : ContMDiffAt nativeModel nativeModel ∞ q x.val :=
    (ContMDiffAt.subtypeVal_comp_iff A q x.val).mp (contMDiffAt_id.congr_of_eventuallyEq he)
  have hqEuclid : ContMDiffAt nativeModel 𝓘(ℝ,DGP.nativeCoords) ∞ q x.val :=
    (contMDiff_id_interiorAtlas nativeModel ∞ (M := A)).contMDiffAt.comp x.val hqOld
  have hq : ContMDiffAt nativeModel i5CollarInteriorModel ∞ q x.val := by
    apply (ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right _).mpr
    exact hqEuclid
  have hEq : q ∘ (Subtype.val : A → W U) = id := by
    funext y
    simp [q,y.property]
  have hv := mfderiv_comp x (hq.mdifferentiableAt (by simp))
    (i5CollarInterior_val_smooth.mdifferentiableAt (by simp))
  rw [hEq,mfderiv_id] at hv
  intro v w heq
  have h := congrArg (mfderiv nativeModel i5CollarInteriorModel q x.val) heq
  exact (congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) => L v) hv).trans
    (h.trans (congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) => L w) hv).symm)

end Poincare4D.H1.Handle.I5X
