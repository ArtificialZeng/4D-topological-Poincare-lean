import FiniteNeatTubeFamily
import CollaredNeatTubeProducer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.OriginalCollaredNeatTubeFamily
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily CollaredNeatTubeProducer

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Forget ONLY the protected region of a genuinely constructed collared
neat tube. Correction, width and the actual readout remain unchanged. -/
def forgetRegionCollared {D W : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (hTW : tubeRange T ⊆ W) (hWD : W ⊆ D)
    (C : CollaredNeatTube (retypeRegion T W hTW) f a S) : CollaredNeatTube T f a S where
  neat := forgetRegion hTW hWD C.neat
  width := C.width
  width_pos := C.width_pos
  width_small := C.width_small
  readout := C.readout

/-- ONE compatible finite family: each stored true collar belongs to exactly
its bare neat tube, and its actual ambient chart has the GLOBAL same-G formula. -/
structure CollaredFiniteNeatTubeFamily {f : M → ℝ} {a : ℝ} {n : ℕ} {D S : Set M}
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} (C : RetainedTubeFamily B S) where
  family : FiniteNeatTubeFamily C
  collars : ∀ x : Σ i : Fin n, Fin (C.pieces i).count,
    CollaredNeatTube ((C.pieces x.1).piece x.2) f a S
  same_neat : ∀ x, (collars x).neat = family.tubes x
  radius_width : ∀ x, (collars x).neat.radius < (collars x).width
  charts : (Σ i : Fin n, Fin (C.pieces i).count) →
    PartialDiffeomorph ArcModel 𝓘(ℝ, Euclidean4) ArcParameters M ∞
  whole_source : ∀ x, ∀ z : ClosedArcTubeDomain (collars x).neat.radius,
    ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ (charts x).source
  global_formula : ∀ x (z : ArcParameters),
    charts x z = ((C.pieces x.1).piece x.2).chart ((collars x).neat.correction z)

/-- Produce real new compatible choices INSIDE protected regions. No collar,
chart, radius, neighborhood or desired bare-family certificate is assumed. -/
theorem exists_collared_finite_neat_tube_family
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    {a : ℝ} {n : ℕ} {D S : Set M} (hD : IsOpen D) (hS : IsClosed S)
    (hraw : S ⊆ {x : M | a ≤ f x})
    {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} (C : RetainedTubeFamily B S) :
    Nonempty (CollaredFiniteNeatTubeFamily C) := by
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
  have hex (x : I) : ∃ CW : CollaredNeatTube (retypeRegion (old x) (W x) (hW x).2.1) f a S,
      CW.neat.radius < CW.width ∧
      ∃ A : PartialDiffeomorph ArcModel 𝓘(ℝ, Euclidean4) ArcParameters M ∞,
        (∀ z : ClosedArcTubeDomain CW.neat.radius,
          ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ A.source) ∧
        (∀ z : ArcParameters, A z = (old x).chart (CW.neat.correction z)) := by
    have hfeet := (C.pieces x.1).piece_feet x.2
    have hsigns := (C.pieces x.1).piece_derivative_signs hf x.2
    obtain ⟨CW⟩ := exists_collared_neat_tube (retypeRegion (old x) (W x) (hW x).2.1)
      (hW x).1 hS hf a hraw
      (fun t ht => (C.pieces x.1).piece_core_outside x.2 ht)
      hfeet.2.2.1 hfeet.2.2.2 hsigns.1 hsigns.2
    obtain ⟨CW', _, _, _, hwidth, _, A, hsource, hformula⟩ :=
      exists_charted_collared_neat_tube CW
    exact ⟨CW', hwidth, A, hsource, hformula⟩
  choose CW hwidth A hsource hformula using hex
  let collars := fun x : I => forgetRegionCollared (hW x).2.1 (hW x).2.2 (CW x)
  have hrange (x : I) : range (collars x).neat.map ⊆ W x := by
    rintro _ ⟨z, rfl⟩
    exact (CW x).neat.image_mem z
  let F : FiniteNeatTubeFamily C :=
    ⟨W, fun x => (hW x).1, fun x => (hW x).2.1,
      fun x => (hW x).2.2, hWdisj, fun x => (collars x).neat, hrange,
      fun x y hxy => (hWdisj hxy).mono (hrange x) (hrange y)⟩
  exact ⟨⟨F, collars, fun _ => rfl, hwidth, A, hsource, hformula⟩⟩

end Poincare4D.OriginalCollaredNeatTubeFamily
