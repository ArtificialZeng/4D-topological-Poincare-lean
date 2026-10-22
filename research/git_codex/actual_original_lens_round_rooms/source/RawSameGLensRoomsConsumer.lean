import SameGOriginalLensRooms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold unitInterval
namespace Poincare4D.ActualOriginalLensRoundRooms
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
  ActualWholeWhitneyBoundarySection ActualGlobalPlumbingCompatibility
  ActualDoublePointNormalForm ActualPlumbingCutPresentation
  ManifoldRelativeImmersion ActualImmersedNormalThickening
  CoreReembedding.WhitneyGeneralPosition ActualImmersionSelfPairs ActualImmersionNormalFrame
  ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling ActualDoublePointPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {P : IsolatedDoublePointPacket d complexLens}


/-- Exact expanded SAME-G consumer; all original center inputs are internally discharged. -/
theorem raw_same_G_original_lens_rooms (G : CompatiblePlumbingData d complexLens P)
    (n : ℕ) (ι : P.representatives ≃ Fin n) :
    let p : FiniteKinkPorts.Label n → ℂ := fun l => ActualPlumbingCutPresentation.center (ι.symm l.1,l.2)
    ∃ a : ℝ, 0 < a ∧ a < min G.delta GlobalSelfPlumbing.portRadius ∧
    ∃ _ha : ActualPlumbingCutPresentation.CutRadius G a,
    ∃ hroom : ∀ l, Metric.closedBall (p l) a ⊆ interior complexLens,
    ∃ h : complexLens ≃ₜ ↥(Metric.closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n)),
      Pairwise (fun i j => Disjoint (Metric.closedBall (p i) a) (Metric.closedBall (p j) a)) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val) ∧
      (∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
        (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val) ∧
      (∀ (l : FiniteKinkPorts.Label n) (u : ℂ) (hu : ‖u‖ ≤ a),
        (h ⟨p l + u,interior_subset (hroom l (by
          simpa [Metric.mem_closedBall,dist_eq_norm] using hu))⟩).val =
          FiniteKinkPorts.center l + (GlobalSelfPlumbing.portRadius / a) • star u) ∧
      ∀ (E : Lens ≃ₜ ClosedDisk), BoundaryComparison E →
        ∀ z : complexLens, z.val ∈ frontier complexLens →
          (h z).val = (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo E z).val := same_G_original_lens_rooms G n ι
end Poincare4D.ActualOriginalLensRoundRooms
