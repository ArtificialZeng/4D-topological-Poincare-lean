import ActualOriginalNeatTube
import ActualRetainedTubePieces
import FiniteCompactNeighborhoods

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.OriginalFiniteNeatTubeFamily
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  WholeNeatTubeCompactControl

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Reinterpret only the REGION of the SAME original full closed tube. -/
def retypeRegion {D : Set M} {p q : M} (T : RegularArcTube D p q)
    (V : Set M) (hTV : tubeRange T ⊆ V) : RegularArcTube V p q where
  center := T.center
  smooth := T.smooth
  initial := T.initial
  terminal := T.terminal
  center_mem := fun t ht => hTV (center_mem_tubeRange T ht)
  center_inj := T.center_inj
  center_regular := T.center_regular
  chart := T.chart
  radius := T.radius
  radius_pos := T.radius_pos
  axis := T.axis
  source := T.source
  embedding := T.embedding
  image_mem := fun z => hTV ⟨z, rfl⟩

/-- Forget the protected region AFTER constructing the actual neat tube there.
The actual correction, radius and map are definitionally unchanged. -/
def forgetRegion {D V : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (hTV : tubeRange T ⊆ V) (hVD : V ⊆ D)
    (N : NeatTube (retypeRegion T V hTV) f a S) : NeatTube T f a S where
  correction := N.correction
  smooth := N.smooth
  normal_labels := N.normal_labels
  axis := N.axis
  middle := N.middle
  radius := N.radius
  radius_pos := N.radius_pos
  radius_le := N.radius_le
  source := N.source
  image_mem := fun z => hVD (N.image_mem z)
  embedding := N.embedding
  interior_outside := N.interior_outside
  feet_level := N.feet_level
  time_derivative_pos := N.time_derivative_pos

@[simp] theorem forgetRegion_map {D V : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (hTV : tubeRange T ⊆ V) (hVD : V ⊆ D)
    (N : NeatTube (retypeRegion T V hTV) f a S) :
    (forgetRegion hTV hVD N).map = N.map := rfl

/-- The produced protected regions contain the WHOLE old compact tubes. The
WHOLE new tube ranges lie in these genuinely disjoint open regions. -/
structure FiniteNeatTubeFamily {f : M → ℝ} {a : ℝ} {n : ℕ} {D S : Set M}
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} (C : RetainedTubeFamily B S) where
  regions : (Σ i : Fin n, Fin (C.pieces i).count) → Set M
  open_regions : ∀ x, IsOpen (regions x)
  old_ranges : ∀ x, tubeRange ((C.pieces x.1).piece x.2) ⊆ regions x
  regions_subset : ∀ x, regions x ⊆ D
  regions_disjoint : Pairwise fun x y => Disjoint (regions x) (regions y)
  tubes : ∀ x : Σ i : Fin n, Fin (C.pieces i).count,
    NeatTube ((C.pieces x.1).piece x.2) f a S
  ranges : ∀ x, range (tubes x).map ⊆ regions x
  disjoint : Pairwise fun x y => Disjoint (range (tubes x).map) (range (tubes y).map)

/-- Genuine whole-family producer. The neighborhoods and all neat tubes are
constructed internally; only the actual retained interval/tube family is input. -/
theorem exists_finite_neat_tube_family
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    {a : ℝ} {n : ℕ} {D S : Set M} (hD : IsOpen D) (hS : IsClosed S)
    (hraw : S ⊆ {x : M | a ≤ f x})
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} (C : RetainedTubeFamily B S) :
    Nonempty (FiniteNeatTubeFamily C) := by
  classical
  let I := Σ i : Fin n, Fin (C.pieces i).count
  let old := fun x : I => (C.pieces x.1).piece x.2
  have hcompact (x : I) : IsCompact (tubeRange (old x)) :=
    isCompact_range (old x).embedding.continuous
  have hsub (x : I) : tubeRange (old x) ⊆ D := by
    rintro _ ⟨z, rfl⟩
    exact (old x).image_mem z
  obtain ⟨W, hW, hWdisj⟩ :=
    FiniteCompactNeighborhoods.exists_pairwise_disjoint_open_neighborhoods
      (fun x : I => tubeRange (old x)) hD hcompact hsub C.disjoint
  have hex (x : I) : Nonempty
      (NeatTube (retypeRegion (old x) (W x) (hW x).2.1) f a S) := by
    have hfeet := (C.pieces x.1).piece_feet x.2
    have hsigns := (C.pieces x.1).piece_derivative_signs hf x.2
    exact exists_neat_tube (retypeRegion (old x) (W x) (hW x).2.1)
      (hW x).1 hS hf a hraw
      (fun t ht => (C.pieces x.1).piece_core_outside x.2 ht)
      hfeet.2.2.1 hfeet.2.2.2 hsigns.1 hsigns.2
  let NW := fun x : I => (hex x).some
  let N := fun x : I => forgetRegion (hW x).2.1 (hW x).2.2 (NW x)
  have hrange (x : I) : range (N x).map ⊆ W x := by
    rintro _ ⟨z, rfl⟩
    exact (NW x).image_mem z
  exact ⟨⟨W, fun x => (hW x).1, fun x => (hW x).2.1,
    fun x => (hW x).2.2, hWdisj, N, hrange,
    fun x y hxy => (hWdisj hxy).mono (hrange x) (hrange y)⟩⟩

end Poincare4D.OriginalFiniteNeatTubeFamily
