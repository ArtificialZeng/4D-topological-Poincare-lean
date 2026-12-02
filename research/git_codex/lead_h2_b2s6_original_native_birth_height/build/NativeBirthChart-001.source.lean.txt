import B2SLiteralLocalBirth
import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts
import DifferentialGeometry.Topology.Morse.Rearrangement.DistinctValues
import DifferentialGeometry.Topology.Morse.ModelTransport

noncomputable section
set_option autoImplicit false

open Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S

section Transport

variable {E F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Criticality and the Hessian signature through an interior model chart. -/
theorem nativeBirthChart_critical_data
    (e : PartialDiffeomorph 𝓘(ℝ,F) I F M ∞)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) {y : F} (hy : y ∈ e.source) :
    (IsCriticalPointAt I g (e y) ↔ fderiv ℝ (g ∘ e) y = 0) ∧
    (IsCriticalPointAt I g (e y) →
      (IsNondegenerateCriticalPointAt I g (e y) ↔
        IsNondegenerateCriticalPointAt 𝓘(ℝ,F) (g ∘ e) y) ∧
      morseIndex I g (e y) = morseIndex 𝓘(ℝ,F) (g ∘ e) y) := by
  let p := e y
  have he : MDifferentiableAt 𝓘(ℝ,F) I e y := e.mdifferentiableAt (by simp) hy
  have hgd : MDifferentiableAt I 𝓘(ℝ,ℝ) g p := (hg p).mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv 𝓘(ℝ,F) I e y) :=
    ((e.isLocalDiffeomorphAt _ _ _ hy).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hcomp : fderiv ℝ (g ∘ e) y =
      (mfderiv I 𝓘(ℝ,ℝ) g p).comp (mfderiv 𝓘(ℝ,F) I e y) := by
    exact (mfderiv_eq_fderiv (𝕜 := ℝ) (f := g ∘ e) (x := y)).symm.trans (mfderiv_comp y hgd he)
  have hcrit : IsCriticalPointAt I g p ↔ fderiv ℝ (g ∘ e) y = 0 := by
    unfold IsCriticalPointAt
    rw [hcomp]
    constructor
    · intro h
      ext v
      rw [h]
      rfl
    · intro h
      ext v
      obtain ⟨w, rfl⟩ := hsurj v
      exact DFunLike.congr_fun h w
  refine ⟨hcrit, fun hc => ?_⟩
  have hp : I.IsInteriorPoint p :=
    ((e.isLocalDiffeomorphAt _ _ _ hy).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  let ψ := DifferentialGeometry.Manifold.interiorChart I ∞ p
  have hpψ : p ∈ ψ.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ p).2 hp
  let η := e.trans ψ
  have hyη : y ∈ η.source := ⟨hy, hpψ⟩
  let G : E → ℝ := g ∘ (extChartAt I p).symm
  have hG2 : ContDiffAt ℝ 2 G (η y) :=
    (DifferentialGeometry.Manifold.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint
      I hg hp).of_le (by simp)
  have hη2 : ContDiffAt ℝ 2 η y :=
    (contMDiffAt_iff_contDiffAt.mp ((η.isLocalDiffeomorphAt _ _ _ hyη).contMDiffAt)).of_le (by simp)
  have hGcrit : fderiv ℝ G (η y) = 0 :=
    (DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint
      I hgd hp).symm.trans hc
  have hgerm : g ∘ e =ᶠ[𝓝 y] G ∘ η := by
    filter_upwards [η.open_source.mem_nhds hyη] with z hz
    exact congrArg g (ψ.left_inv hz.2).symm
  let A : F ≃L[ℝ] E := (η.isLocalDiffeomorphAt _ _ _ hyη).mfderivToContinuousLinearEquiv (by simp)
  have hA : (A : F →L[ℝ] E) = fderiv ℝ η y := mfderiv_eq_fderiv
  have hH : chartHessianAt (g ∘ e) y = (hessianAt I g p).comp A.toLinearEquiv.toLinearMap := by
    rw [MorseExistence.chartHessianAt_congr hgerm]
    ext v
    change fderiv ℝ (fderiv ℝ (G ∘ η)) y v v =
      fderiv ℝ (fderiv ℝ G) (η y) (A v) (A v)
    rw [DifferentialGeometry.Morse.fderiv_fderiv_comp_at_critical hG2 hη2 hGcrit, ← hA]
    rfl
  constructor
  · have hce : IsCriticalPointAt 𝓘(ℝ,F) (g ∘ e) y := by
      exact (mfderiv_eq_fderiv (𝕜 := ℝ) (f := g ∘ e) (x := y)).trans (hcrit.mp hc)
    change (IsCriticalPointAt I g p ∧ (QuadraticMap.associated (hessianAt I g p)).SeparatingLeft) ↔
      (IsCriticalPointAt 𝓘(ℝ,F) (g ∘ e) y ∧
        (QuadraticMap.associated (chartHessianAt (g ∘ e) y)).SeparatingLeft)
    refine and_congr (iff_of_true hc hce) ?_
    rw [hH, QuadraticMap.associated_comp]
    symm
    convert! LinearMap.separatingLeft_congr_iff
      (B := QuadraticMap.associated (hessianAt I g p)) A.symm.toLinearEquiv A.symm.toLinearEquiv
  · change sigNeg (hessianAt I g p) = sigNeg (chartHessianAt (g ∘ e) y)
    rw [hH]
    exact (show (hessianAt I g p).Equivalent _ from
      ⟨QuadraticMap.isometryEquivOfCompLinearEquiv _ A.toLinearEquiv⟩).sigNeg_eq

end Transport
end Poincare4D.B2S
