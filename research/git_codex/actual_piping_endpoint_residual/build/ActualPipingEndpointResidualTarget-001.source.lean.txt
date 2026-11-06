import NativeWhitneyPipingTransitionBlocksTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualPipingEndpointResidual
open ManifoldArcRealization (ArcModel ArcParameters)
open ActualNativeWhitneyPipingTransitionBlocks (PipingNormal)

def pipingEndpointNormalBase (B : ℝ → PipingNormal →L[ℝ] PipingNormal)
    (z : ArcParameters) : ArcParameters :=
  (z.1,B z.1 z.2)

def pipingEndpointResidual
    (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (B : ℝ → PipingNormal →L[ℝ] PipingNormal) (χ : ArcParameters → ℝ)
    (z : ArcParameters) : ArcParameters :=
  χ z • (U z - pipingEndpointNormalBase B z)

/-- The same endpoint transition contributes an everywhere smooth
correction. Its transverse derivative is zero on the entire axis,
and its exact time shear is retained as an everywhere smooth map. -/
def actualPipingEndpointResidualTarget : Prop :=
  ∀ (U : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞)
    (c δ : ℝ) (a : ℝ → PipingNormal →L[ℝ] ℝ)
    (B : ℝ → PipingNormal →L[ℝ] PipingNormal),
    let J := ball c δ
    let box := J ×ˢ ball (0 : PipingNormal) δ
    0 < δ → box ⊆ U.source →
    (∀ t ∈ J, U (t,0) = (t,0)) →
    ContDiffOn ℝ ∞ (fun t => (a t,B t)) J →
    (∀ t ∈ J, ∀ (s : ℝ) (w : PipingNormal),
      mfderiv ArcModel ArcModel U (t,0) (s,w) = (s+a t w,B t w)) →
    ∃ (χ : ArcParameters → ℝ) (ε : ℝ),
      let R := pipingEndpointResidual U B χ
      let σ := fun t : ℝ => χ (t,0) • a t
      let small := ball c ε ×ˢ ball (0 : PipingNormal) ε
      0 < ε ∧ ε < δ ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ box ∧
      ContDiff ℝ ∞ R ∧ tsupport R ⊆ box ∧
      ContDiff ℝ ∞ σ ∧
      (∀ t : ℝ, R (t,0) = 0) ∧
      (∀ (t s : ℝ) (w : PipingNormal), fderiv ℝ R (t,0) (s,w) = (σ t w,0)) ∧
      ∀ z ∈ small, z ∈ U.source ∧ χ z = 1 ∧ pipingEndpointNormalBase B z + R z = U z

end Poincare4D.ActualPipingEndpointResidual
#print axioms Poincare4D.ActualPipingEndpointResidual.actualPipingEndpointResidualTarget
