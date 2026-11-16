import H1I2LocalNeat
import H1I2FiniteComponents
import H1I2CompactFrontier
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The Inv1 clause supplies points outside every compact set in the same
connected component; local path connectivity turns this into an actual path. -/
theorem neat_component_escapes_compact {X : Set (W U)} (N : NeatFrontier U X)
    (hInv : Inv1 X) (a : X) (K : Set (W U)) (hK : IsCompact K) :
    ∃ b : X, b.val ∉ K ∧ Joined a b := by
  letI := neat_locallyPathConnected N
  have hclosed : IsClosed (connectedComponentIn X a.val) := by
    rw [connectedComponentIn_eq_image a.property]
    exact (neat_isClosed N).isClosedMap_subtype_val _ isClosed_connectedComponent
  have hnot : ¬ connectedComponentIn X a.val ⊆ K := by
    intro hsub
    have hc := hK.of_isClosed_subset hclosed hsub
    rw [connectedComponentIn_eq_image a.property] at hc
    exact hInv a (Subtype.isCompact_iff.mpr hc)
  obtain ⟨w, hw, hwK⟩ := not_subset.mp hnot
  rw [connectedComponentIn_eq_image a.property] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  refine ⟨b, hwK, ?_⟩
  rw [← pathComponent_eq_connectedComponent a] at hb
  exact hb

/-- Every component of a neat tail is both open and closed in that tail. -/
theorem neat_component_clopen {X : Set (W U)} (N : NeatFrontier U X) (a : X) :
    IsClopen (connectedComponent a) := by
  letI := neat_locallyPathConnected N
  rw [← pathComponent_eq_connectedComponent a]
  exact IsClopen.pathComponent a

/-- Any compact part of any relatively open piece of a neat tail meets only
finitely many components of that piece. -/
theorem neat_open_piece_finite_components {X : Set (W U)} (N : NeatFrontier U X)
    (B : Set (W U)) (hB : IsOpen B) {K : Set (X ∩ B : Set (W U))} (hK : IsCompact K) :
    ∃ s : Finset (X ∩ B : Set (W U)), ∀ x ∈ K, ∃ y ∈ s,
      connectedComponent x = connectedComponent y := by
  letI := neat_locallyPathConnected N
  let e : (X ∩ B : Set (W U)) ≃ₜ {x : X | x.val ∈ B} := {
    toEquiv := {
      toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  letI : LocallyPathConnectedSpace {x : X | x.val ∈ B} :=
    (hB.preimage continuous_subtype_val).locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (X ∩ B : Set (W U)) := e.symm.isQuotientMap.locallyPathConnectedSpace
  exact finite_components_meeting_compact hK
end Poincare4D.H1.Handle.H1I2
