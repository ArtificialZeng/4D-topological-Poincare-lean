import ActualAmbientRegularWhitneyBoundaryArcs
import CoordinateSphereDerivatives
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Independence of transverse curve velocities at an actual meeting

This is the bounded linear-algebra helper for DS100.  At an actual meeting
`e (Γ t) = f (Δ t)` of two ambient smooth curves, actual transversality of the
two sphere derivatives `D e` and `D f` (with the second derivative transported
to the first tangent fiber by the equality proof) implies that the two actual
forward curve velocities are linearly independent, provided each is nonzero.

The proof is the chain rule plus the disjointness half of the actual
complementarity `MeetTransverseAt`.  No immersion, rank, determinant, framing,
disk, Whitney move or desired-corner hypothesis is added.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualWhitneyCorners
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.OriginalSmoothSphereTubes
open Poincare4D.TransverseSphereIntersections

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- At an actual transverse meeting of the two original sphere maps, the two
actual forward curve velocities are linearly independent in the common tangent
fiber.  The second velocity is transported by the exact equality proof, in the
same direction as the actual definition of `MeetTransverseAt`. -/
theorem transverse_curve_velocities_independent
    (e f : CellBoundary 3 → X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (Γ Δ : ℝ → CellBoundary 3)
    (hΓ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ Γ)
    (hΔ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ Δ)
    (t : ℝ)
    (h : e (Γ t) = f (Δ t))
    (ht : MeetTransverseAt e f (Γ t) (Δ t) h)
    (hvΓ : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (fun s => e (Γ s)) t (1 : ℝ) ≠ 0)
    (hvΔ : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (fun s => f (Δ s)) t (1 : ℝ) ≠ 0) :
    LinearIndependent ℝ ![
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
        (fun s => e (Γ s)) t (1 : ℝ),
      equalTangentFiber (𝓡∂ 4) h.symm
        (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s => f (Δ s)) t (1 : ℝ))] := by
  -- The actual sphere derivatives, the second transported to the first fiber.
  let A : E2 →L[ℝ] TangentSpace (𝓡∂ 4) (e (Γ t)) :=
    mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e (Γ t)
  let B : E2 →L[ℝ] TangentSpace (𝓡∂ 4) (e (Γ t)) :=
    ((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap).comp
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f (Δ t))
  -- The two actual forward velocities in the actual common tangent fiber.
  let vΓ : TangentSpace (𝓡∂ 4) (e (Γ t)) :=
    mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => e (Γ s)) t (1 : ℝ)
  let vΔ : TangentSpace (𝓡∂ 4) (e (Γ t)) :=
    equalTangentFiber (𝓡∂ 4) h.symm
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => f (Δ s)) t (1 : ℝ))
  have hcompl : IsCompl A.range B.range := ht
  -- The first velocity is an actual value of the first sphere derivative.
  have hmemΓ : vΓ ∈ A.range := by
    refine ⟨mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Γ t (1 : ℝ), ?_⟩
    have hchain := mfderiv_comp (g := e) (f := Γ) (x := t)
      (he.mdifferentiableAt (by simp)) (hΓ.mdifferentiableAt (by simp))
    change (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e (Γ t))
        ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Γ t) (1 : ℝ)) =
      (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (e ∘ Γ) t) (1 : ℝ)
    rw [hchain]
    rfl
  -- The second velocity is an actual value of the transported second
  -- sphere derivative, exactly through the same equality proof.
  have hmemΔ : vΔ ∈ B.range := by
    refine ⟨mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) Δ t (1 : ℝ), ?_⟩
    have hchain := mfderiv_comp_apply (g := f) (f := Δ) (x := t)
      (hf.mdifferentiableAt (by simp)) (hΔ.mdifferentiableAt (by simp))
        (1 : TangentSpace 𝓘(ℝ,ℝ) t)
    simp only [B, vΔ]
    exact congrArg (equalTangentFiber (𝓡∂ 4) h.symm) hchain.symm
  -- The transported second velocity is nonzero because the transport is an
  -- equivalence and the actual second velocity is nonzero.
  have hvΔ0 : vΔ ≠ 0 := by
    intro hzero
    apply hvΔ
    exact (equalTangentFiber (𝓡∂ 4) h.symm).injective (by simpa [vΔ] using hzero)
  -- Two-vector independence from actual range disjointness.
  show LinearIndependent ℝ ![vΓ, vΔ]
  refine LinearIndependent.pair_iff.mpr ?_
  intro c d hcd
  have hmem : c • vΓ ∈ A.range := A.range.smul_mem c hmemΓ
  have hneg : c • vΓ = -(d • vΔ) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hcd
  have hmemB : c • vΓ ∈ B.range := by
    rw [hneg]
    exact B.range.neg_mem (B.range.smul_mem d hmemΔ)
  -- Complementarity forces the shared vector to vanish.
  have hzero : c • vΓ = 0 :=
    Submodule.disjoint_def.mp hcompl.disjoint _ hmem hmemB
  have hc : c = 0 := by
    rcases smul_eq_zero.mp hzero with hc | hv
    · exact hc
    · exact absurd hv hvΓ
  have hd : d = 0 := by
    have hzero' : d • vΔ = 0 := by
      simpa [hc] using hcd
    rcases smul_eq_zero.mp hzero' with hd | hv
    · exact hd
    · exact absurd hv hvΔ0
  exact ⟨hc, hd⟩

end Poincare4D.ActualWhitneyCorners
