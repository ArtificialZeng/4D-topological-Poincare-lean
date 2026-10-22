import RawOriginalLensRoomsConsumer
import OriginalCutDefinitions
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

/-- The original packet supplies actual center injectivity and interiority. No desired
room map, reflected germ, cut-radius success or additional point certificate is an input. -/
theorem same_G_actual_center_inputs (G : CompatiblePlumbingData d complexLens P)
    (n : ℕ) (ι : P.representatives ≃ Fin n) :
    Injective (fun l : FiniteKinkPorts.Label n => ActualPlumbingCutPresentation.center (ι.symm l.1,l.2)) ∧
    (∀ l : FiniteKinkPorts.Label n,
      ActualPlumbingCutPresentation.center (ι.symm l.1,l.2) ∈ interior complexLens) := by
  have he : Injective (fun l : FiniteKinkPorts.Label n => (ι.symm l.1,l.2)) := by
    intro i j h
    have h₁ := congrArg (fun z : ActualPlumbingCutPresentation.Label P => z.1) h
    have h₂ := congrArg (fun z : ActualPlumbingCutPresentation.Label P => z.2) h
    exact Prod.ext (ι.symm.injective h₁) h₂
  constructor
  · intro i j hij
    change ActualPlumbingCutPresentation.center (ι.symm i.1,i.2) =
      ActualPlumbingCutPresentation.center (ι.symm j.1,j.2) at hij
    by_contra hn
    have hn' : (ι.symm i.1,i.2) ≠ (ι.symm j.1,j.2) := fun h => hn (he h)
    have hdis := actual_source_disjoint G hn'
    have hmem : ActualPlumbingCutPresentation.center (ι.symm i.1,i.2) ∈
        Metric.closedBall (ActualPlumbingCutPresentation.center (ι.symm i.1,i.2)) G.delta :=
      Metric.mem_closedBall_self G.delta_pos.le
    exact Set.disjoint_left.mp hdis hmem (by rw [← hij]; exact hmem)
  · intro l
    apply source_interior_radius G (a := G.delta/2)
      ⟨by linarith [G.delta_pos],by linarith [G.delta_pos]⟩ (ι.symm l.1,l.2)
    simp only [dist_self]
    linarith [G.delta_pos]

/-- SAME original normalized packet and centers, with an actual cut radius below its
delta and all original boundary parameters. This does not assert cut/trace assembly. -/
theorem same_G_original_lens_rooms (G : CompatiblePlumbingData d complexLens P)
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
          (h z).val = (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo E z).val := by
  obtain ⟨hp,hpint⟩ := same_G_actual_center_inputs G n ι
  obtain ⟨a,ha,haA,hroom,h,hdis,hl,hu,hmove,hfront⟩ :=
    actual_original_lens_rooms_with_frontier n _ hp hpint G.delta G.delta_pos
  exact ⟨a,ha,haA,⟨ha,haA.trans_le (min_le_left _ _)⟩,hroom,h,hdis,hl,hu,hmove,hfront⟩
end Poincare4D.ActualOriginalLensRoundRooms
