import OriginalCollaredNeatTubeFamily
import SourceSafeRetainedHalfspaceChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.BoundaryCompatibleNeatFamily
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily CollaredNeatTubeProducer OriginalCollaredNeatTubeFamily
  SourceSafeRetainedHalfspaceChart RetainedClosedComponents

variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The actual finite collared family AND the source-safe retained halfspaces
belong to exactly the SAME charts, not unrelated existential choices. -/
structure BoundaryCompatibleFamily {f : M → ℝ} {a : ℝ} {n : ℕ} {D S : Set M}
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} (C : RetainedTubeFamily B S)
    (g : X → ℝ) (ι : M → X) where
  charted : CollaredFiniteNeatTubeFamily C
  halfspaces : ∀ x, RetainedHalfspaceChart (charted.collars x) g ι
  same_chart : ∀ x, (halfspaces x).chart = charted.charts x

/-- Genuine per-family refinement. All original height/anchor/sign premises
are supplied by C, and the previous protected regions/disjointness are retained. -/
theorem exists_boundary_compatible_neat_family
    {f : M → ℝ} {a : ℝ} {n : ℕ} {D : Set M}
    (g : X → ℝ) (ι : M → X) (hι : Continuous ι)
    (hbaseline : ∀ x, g (ι x) = f x)
    (hD : IsOpen D) (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T}
    (C : RetainedTubeFamily B {x : M | ι x ∈ retained {y : X | a ≤ g y}})
    (Q : CollaredFiniteNeatTubeFamily C) :
    ∃ F : BoundaryCompatibleFamily C g ι,
      (∀ x, F.charted.family.regions x = Q.family.regions x) ∧
      ∀ x,
        (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
        (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
        range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
        range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map := by
  classical
  let I := Σ i : Fin n, Fin (C.pieces i).count
  have hex (x : I) := by
    have hfeet := (C.pieces x.1).piece_feet x.2
    have hsigns := (C.pieces x.1).piece_derivative_signs hf x.2
    exact exists_source_safe_retained_halfspace_chart g ι hι hbaseline (Q.collars x)
      hD hf hfeet.2.2.1 hfeet.2.2.2 hfeet.1 hfeet.2.1 hsigns.1 hsigns.2
  choose CQ hG hradius hwidth hrange hH using hex
  let H := fun x : I => (hH x).some
  have hbareRange (x : I) : range (CQ x).neat.map ⊆ range (Q.family.tubes x).map := by
    rw [← Q.same_neat x]
    exact hrange x
  have hregion (x : I) : range (CQ x).neat.map ⊆ Q.family.regions x :=
    (hbareRange x).trans (Q.family.ranges x)
  let bare : FiniteNeatTubeFamily C :=
    ⟨Q.family.regions, Q.family.open_regions, Q.family.old_ranges,
      Q.family.regions_subset, Q.family.regions_disjoint, fun x => (CQ x).neat,
      hregion, fun x y hxy => (Q.family.disjoint hxy).mono (hbareRange x) (hbareRange y)⟩
  let charted : CollaredFiniteNeatTubeFamily C :=
    ⟨bare, CQ, fun _ => rfl, hwidth, fun x => (H x).chart,
      fun x => (H x).whole_source, fun x => (H x).formula⟩
  let F : BoundaryCompatibleFamily C g ι := ⟨charted, H, fun _ => rfl⟩
  exact ⟨F, fun _ => rfl, fun x => ⟨hG x, hradius x, hrange x, hbareRange x⟩⟩

end Poincare4D.BoundaryCompatibleNeatFamily
