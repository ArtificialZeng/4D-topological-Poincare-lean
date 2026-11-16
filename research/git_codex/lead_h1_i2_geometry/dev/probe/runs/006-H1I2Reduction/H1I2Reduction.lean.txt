import H1I2Statements
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A single controlled batch suffices for the frozen finite-sequence I2 target. -/
theorem i2GeometryW_of_leaves (R : OriginalRealization U)
    (hArc : ArcSiteLeaf U) (hNetwork : NetworkLeaf R)
    (hTransfer : ComponentTransferLeaf U) : i2GeometryW R := by
  classical
  obtain ⟨d, hd⟩ := hNetwork
  refine ⟨d, ?_⟩
  intro m n hn X N hX hInv hdeep h htail
  obtain ⟨b, hb, j, A, hdisj, hsupp, hgraph⟩ :=
    hd m n hn X N hX hInv hdeep h htail
  have hsites : ∀ i : Fin j, ∃ S : HandleSiteR2 X N .attach, Realizes (A i) S :=
    fun i => hArc X N (A i)
  choose S hS using hsites
  have hdisjS : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) := by
    intro i i' hne
    exact (hdisj hne).mono (hS i).2.2.1 (hS i').2.2.1
  have hopen : IsOpen (band R m b) :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  refine ⟨b, hb, 1, ?_⟩
  change ∃ mode, AfterBatchW mode (i2Allowed mode) (band R m b) X N
    (fun Y _ => InvUpTo 2 n Y)
  refine ⟨.attach, j, S, ?_, hdisjS, band R m b, hopen, ?_, Subset.rfl, ?_⟩
  · intro i
    exact (hS i).1
  · intro i
    exact ((hS i).2.2.1).trans (hsupp i)
  · intro Res
    exact hTransfer n X N hX j A S hdisj hS hgraph (band R m b) Res

/-- The resulting weak I2 program is non-vacuous under the accepted handle chain. -/
theorem i2GeometryR2_of_leaves (R : OriginalRealization U)
    (hArc : ArcSiteLeaf U) (hNetwork : NetworkLeaf R)
    (hTransfer : ComponentTransferLeaf U) : i2GeometryR2 R := by
  exact improvementGeometry_mono (seqR2_of_seqW (handleNeatTargetR2_holds .attach) _)
    (i2GeometryW_of_leaves R hArc hNetwork hTransfer)
end Poincare4D.H1.Handle.H1I2
