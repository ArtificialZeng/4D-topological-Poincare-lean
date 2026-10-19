import UniformClusterRounding
import LocalCommonCut

noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualEndRoundingScalesContract
open NativeCriticalAttachment NativeFiniteCluster
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment

/-- The finite family can mix actual bottom and top charts (different ambient
spaces). Only numerical chart radii may shrink: the original point, coordinate
map and smoothness radius remain literally unchanged. The common crossing cut is
`q.ε = b/4`, never the auxiliary rounding thickness `q.δ = b/20`.

This proposition is an outstanding producer specification, not a theorem. In
particular no desired rounding or physical support bound is an input. -/
def PhysicalUniformRoundingInput : Prop :=
  ∀ {ι : Type} [Finite ι]
    {n k : ι → ℕ} {hk : ∀ i, k i ≤ n i} {c : ι → ℝ}
    {H X : ι → Type} [∀ i, TopologicalSpace (H i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace (H i) (X i)]
    {I : ∀ i, ModelWithCorners ℝ (MorseModel (n i)) (H i)}
    {g : ∀ i, X i → ℝ}
    (D : ∀ i, MorseChart (n i) (k i) (hk i) (c i) (I i) (g i))
    (e : ι → ℝ), (∀ i, 0 < e i) →
    ∀ a : ℝ, 0 < a →
    ∃ D' : ∀ i, MorseChart (n i) (k i) (hk i) (c i) (I i) (g i),
      (∀ i, (D' i).χ = (D i).χ ∧ (D' i).p = (D i).p ∧
        (D' i).smoothRadius = (D i).smoothRadius ∧ (D' i).R ≤ (D i).R) ∧
      ∃ b : ℝ, 0 < b ∧ b ≤ a ∧
        ∃ q : ∀ i, RoundingData (D' i) a,
          ∀ i, (q i).ε = b/4 ∧ (q i).r = Real.sqrt b/2 ∧
            (q i).δ = b/20 ∧ (q i).θ = b/20 ∧ (q i).τ = b/200 ∧
            (q i).R₂ < handleRadius (D i) ∧
            (q i).R₂^2 < e i ∧
            (q i).ε < handleHeight (D i)/2

/- The homogeneous family already covered by the existing common-scale lemma
is a subcase. DS071 must add original physical support and may not merely quote
that existing theorem and drop these final three inequalities. -/
#check PhysicalUniformRoundingInput
#check NativeFiniteCluster.exists_roundingData_with_scales
#check NativeFiniteCluster.exists_uniform_roundings

end Poincare4D.ActualEndRoundingScalesContract
