import FixedSheetPreparationTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFinitePreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open FiniteNativePatchFamily ActualTripleMasterBall

/-- The common master ball is produced from the real finite fixed-sheet data.
In particular all OLD self coincidences remain transverse at all new maps in
the ball, not merely at the originally listed pairs. -/
theorem exists_fixed_sheet_master_ball
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {n : ℕ} (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (S U : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) (htrans : NativeSelfTransverse d S)
    (center : Fin n → MixedSpace) (data : ∀ i, FixedSheetCoverData d g U (center i)) :
    let e := fun i => (data i).chart
    let ρ := fun i => (data i).bump
    ∃ η : ℝ, 0<η ∧ ∃ ε : ℝ, 0<ε ∧
      (∀ k : Fin (n+1), ContMDiffOn (JointModel n) JFour ∞
        (uncurry (prefixFamily e ρ d k.val)) (ball 0 η ×ˢ univ)) ∧
      ∀ v : Parameters n, ‖v‖<η →
        (∀ z∈S, Injective (mfderiv IPlane JFour (masterFamily e ρ d v) z)) ∧
        (∀ z∈S, JFour.IsInteriorPoint (masterFamily e ρ d v z)) ∧
        NativeSelfTransverse (masterFamily e ρ d v) S ∧
        (∀ x∈S, ∀ y∈S, dist x y<ε → masterFamily e ρ d v x=masterFamily e ρ d v y → x=y) ∧
        ∀ k : Fin (n+1), ∀ j, MapsTo (prefixFamily e ρ d k.val v)
          (data j).sourceBuffer ((data j).chart).source := by
  apply tripleMasterBallTarget_holds X n d hd
    (fun i => (data i).chart) (fun i => (data i).bump)
    (fun i => (data i).smooth_bump.contDiff)
    (fun i => (data i).sourceBuffer) (fun i => (data i).compact_sourceBuffer)
    (fun i => (data i).support_subset_source) _ (fun i => (data i).chart_safe)
    S hS himm hint htrans
  intro i z
  rw [Real.norm_of_nonneg ((data i).bump_bounds z).1]
  exact ((data i).bump_bounds z).2

#print axioms exists_fixed_sheet_master_ball
end Poincare4D.ActualFixedSheetFinitePreparation
