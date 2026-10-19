import SmoothTubeNormalFraming

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseSphereNormalFraming
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

abbrev SphereTangentQuotient (f : CellBoundary 3→M) (u : CellBoundary 3) :=
  TangentSpace J (f u) ⧸ (mfderiv 𝓘(ℝ,E2) J f u).range

/-- Reindex only along a PROVED equality of entire original sphere maps,
so both tangent basepoints AND their derivative subspaces are preserved. -/
def equalSphereNormalEquiv {e f : CellBoundary 3→M} (h : e=f) (u : CellBoundary 3)
    (A : SphereTangentQuotient (J:=J) e u ≃ₗ[ℝ] NormalPlane) :
    SphereTangentQuotient (J:=J) f u ≃ₗ[ℝ] NormalPlane := h ▸ A

def equalSphereNormalBasis {e f : CellBoundary 3→M} (h : e=f) (u : CellBoundary 3)
    (B : Module.Basis (Fin 2) ℝ (SphereTangentQuotient (J:=J) e u)) :
    Module.Basis (Fin 2) ℝ (SphereTangentQuotient (J:=J) f u) := h ▸ B

def equalSphereNormalVector {e f : CellBoundary 3→M} (h : e=f) (u : CellBoundary 3)
    (v : TangentSpace J (e u)) : TangentSpace J (f u) := h ▸ v

/-- Actual quotient representative formula survives true equal-map
transport. No arbitrary identification of tangent fibers is used. -/
theorem equalSphereNormalBasis_apply {e f : CellBoundary 3→M} (h : e=f)
    (u : CellBoundary 3) (B : Module.Basis (Fin 2) ℝ (SphereTangentQuotient (J:=J) e u))
    (v : Fin 2→TangentSpace J (e u))
    (hB : ∀i, B i=Submodule.Quotient.mk (v i)) (i : Fin 2) :
    equalSphereNormalBasis (J:=J) h u B i=
      Submodule.Quotient.mk (equalSphereNormalVector (J:=J) h u (v i)) := by
  cases h
  exact hB i

end Poincare4D.ActualMorseSphereNormalFraming
