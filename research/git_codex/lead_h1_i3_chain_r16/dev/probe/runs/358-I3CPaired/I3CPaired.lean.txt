import I3CBatchConclusion
import I3AInv2Subtract
import I3AMarkedStripGerm
import I5XEndControl

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The accepted paired preparation on the actual controlled side homotopy. -/
theorem collaredDisk_of_controlled_side_homotopy {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X}
    (s : Side) {p q : W U} (γ δ : Path p q) (Δ : γ.Homotopy δ)
    (hγ : ∀ t, γ t ∈ X ∩ H1.band R m b)
    (hδ : ∀ t, δ t ∈ sideSet U s ∩ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) :
    Nonempty (I3A.CollaredDisk R m b X N s γ δ Δ) :=
  I3A.collaredDisk_unconditional s γ δ Δ hγ hδ hΔ

/-- Port the subtraction case of the paired invariant preservation to the
canonical band, using only the interior placement permitted by the route. -/
theorem interior_two_subtract_preserves_invUpTo_two_in_band
    (R : OriginalRealization U) (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract) (hk : S.k = 2) (hp : S.placement = .interior)
    (O : Set (W U)) (hO : O ⊆ H1.band R m b)
    (Res : HandleResultR2 X N .subtract (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) :
    InvUpTo 2 n Res.tail :=
  I3A.inv2_subtract_twoHandle (neat_isClosed N) S ⟨hk, Or.inl hp⟩ O
    ((I5X.isCompact_closure_band R m b).of_isClosed_subset isClosed_closure (closure_mono hO))
    Res hInv

end Poincare4D.H1.Handle.I3C
