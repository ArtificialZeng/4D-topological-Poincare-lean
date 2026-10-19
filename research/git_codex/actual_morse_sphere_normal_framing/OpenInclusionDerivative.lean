import DiffeomorphDerivative
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMorseSphereNormalFraming

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Real open-subset inclusion is a local diffeomorphism. Its actual
partial inverse is differentiable on its actual open target; no rank is input. -/
theorem openInclusion_partial_differentiable (U : Opens M) (x : U) :
    (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).MDifferentiable I I := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  constructor
  · intro y _hy
    exact (contMDiff_subtype_val (I:=I) (U:=U) (n:=∞)).contMDiffAt.mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt
  · intro y hy
    have hs : ContMDiffOn I I ∞ (fun z : M => (e.symm z).val) e.target := by
      apply contMDiffOn_id.congr
      intro z hz
      exact e.right_inv hz
    exact ((ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target y).mp
      (hs y hy)).mdifferentiableWithinAt (by simp)

/-- Transfer of true tangent vectors from an actual open tube to the WHOLE
original regular level. This is the actual inclusion derivative, not merely
a cast between equal model-vector carriers. -/
def openInclusionDerivative (U : Opens M) (x : U) :
    TangentSpace I x ≃L[ℝ] TangentSpace I x.val :=
  (openInclusion_partial_differentiable (I:=I) U x).mfderiv (by simp)

@[simp] theorem openInclusionDerivative_apply (U : Opens M) (x : U)
    (v : TangentSpace I x) :
    openInclusionDerivative (I:=I) U x v=
      mfderiv I I (Subtype.val : U→M) x v := rfl

end Poincare4D.ActualMorseSphereNormalFraming
