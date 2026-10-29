import MarkedQuotientBasisCore
import MarkedBoundaryContinuityCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualNormalQuotientBundle ActualNormalTransition ActualWhitneyBoundaryFraming

/-- Actual chart-prescribed section/basis and native topology from the literal
collar. No sigma, normal frame or zero obstruction is assumed. -/
theorem markedBoundaryFrameTarget_holds : markedBoundaryFrameTarget := by
  intro X _ _ _ _ cap hd c β a ha hcol hsource
  let hb : ∀ u : Circle, cap (u:ℂ)=c.toPartialEquiv ((u:ℂ),β) :=
    fun u => hcol (u:ℂ) (by simpa using ha)
  let b := markedQuotientBasis cap hd c β a ha hcol hsource
  have hbasis := markedQuotientBasis_actual cap hd c β a ha hcol hsource hb
  let sigma : ActualBoundarySection cap disk (Homeomorph.refl _) := {
    value := fun u => Submodule.Quotient.mk (markedColumn cap c β hb u 0)
    continuous_value := markedQuotientColumn_continuous cap c β hb hsource 0
    nonzero := by
      intro u
      rw [← hbasis u 0]
      exact (b u).ne_zero 0 }
  exact ⟨{
    boundary_eq := hb
    split := markedChartSplit cap c β hsource
    split_actual := markedChartSplit_actual cap c β hb hsource
    horizontal := markedChartSplit_horizontal cap hd c β a ha hcol hsource
    normal_basis := b
    normal_basis_actual := hbasis
    continuous_column := markedColumn_continuous cap c β hb hsource
    sigma := sigma
    sigma_value := fun _ => rfl }⟩

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget_holds
