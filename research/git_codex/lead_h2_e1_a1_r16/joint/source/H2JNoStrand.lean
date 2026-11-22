import H2JStatements
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport DifferentialGeometry.Manifold DifferentialGeometry.Topology
open CompactTriadInterface (triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A full-dimensional smooth inclusion cannot have a neighbourhood
confined to one collar strand in the native interior. -/
theorem no_corneredPiece_of_strand {C : Set (W U)} (x : C)
    (hx : nativeModel.IsInteriorPoint x.val)
    (hstrand : ∀ᶠ y : W U in 𝓝 x.val, y ∈ C → y.val.1 = x.val.val.1) :
    IsEmpty (CorneredPiece C) := by
  refine ⟨fun A => ?_⟩
  let : ChartedSpace _ C := A.charts
  let : IsManifold triadModel ∞ C := A.manifold
  let E := interiorChart nativeModel ∞ x.val
  have hxE : x.val ∈ E.source := (mem_interiorChart_source_iff nativeModel ∞ x.val).2 hx
  let f : W U → Euclidean4 := fun y => (E y).1
  have hf : MDifferentiableAt nativeModel 𝓘(ℝ,Euclidean4) f x.val :=
    ((contDiff_fst.contMDiff : ContMDiff shellEuclidean 𝓘(ℝ,Euclidean4) ∞
      (Prod.fst : ShellE → Euclidean4)).contMDiffAt.comp x.val
        (E.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hxE))).mdifferentiableAt (by simp)
  have heq : f ∘ (Subtype.val : C → W U) =ᶠ[𝓝 x] fun _ => f x.val := by
    filter_upwards [continuous_subtype_val.continuousAt hstrand] with y hy
    have he := hy y.property
    change (extChartAt nativeModel x.val y.val).1 = (extChartAt nativeModel x.val x.val).1
    rw [extChart_first,extChart_first,he]
  let L := mfderiv triadModel nativeModel (Subtype.val : C → W U) x
  have hL : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) (by rfl)).mp
      (A.inclusion_tangent x)
  have hz : mfderiv triadModel 𝓘(ℝ,Euclidean4) (f ∘ (Subtype.val : C → W U)) x = 0 := by
    have hh := heq.mfderiv_eq (I := triadModel) (I' := 𝓘(ℝ,Euclidean4))
    simpa only [mfderiv_const,ContinuousLinearMap.comp_zero] using hh
  have hder : mfderiv nativeModel 𝓘(ℝ,Euclidean4) f x.val = 0 := by
    have hc := mfderiv_comp x hf ((A.inclusion_smooth x).mdifferentiableAt (by simp))
    rw [hz] at hc
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := hL v
    exact (congrArg (fun M : ShellE →L[ℝ] Euclidean4 => M w) hc).symm
  have hxt : E x.val ∈ E.target := E.map_source hxE
  have hc := mfderiv_comp (E x.val)
    (show MDifferentiableAt nativeModel 𝓘(ℝ,Euclidean4) f (E.symm (E x.val)) from
      (E.left_inv hxE).symm ▸ hf) (E.symm.mdifferentiableAt (by simp) hxt)
  have hh : E.symm.toPartialEquiv (E x.val) = x.val := E.left_inv hxE
  rw [hh,hder] at hc
  have hp : f ∘ E.symm =ᶠ[𝓝 (E x.val)] (Prod.fst : ShellE → Euclidean4) := by
    filter_upwards [E.open_target.mem_nhds hxt] with q hq
    exact congrArg Prod.fst (E.right_inv hq)
  have hfder := hp.fderiv_eq (𝕜 := ℝ)
  have vv : fderiv ℝ (f ∘ E.symm) (E x.val) = 0 := by
    rw [mfderiv_eq_fderiv] at hc
    apply ContinuousLinearMap.ext
    intro v
    have h := congrArg (fun M : ShellE →L[ℝ] Euclidean4 => M v) hc
    change fderiv ℝ (f ∘ E.symm) (E x.val) v = 0 at h
    exact h
  rw [vv,fderiv_fst] at hfder
  have htest := congrArg (fun M : ShellE →L[ℝ] Euclidean4 => M (EuclideanSpace.single 0 1,0) 0) hfder
  norm_num at htest

end Poincare4D.H2J
