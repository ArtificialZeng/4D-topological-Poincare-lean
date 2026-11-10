import IdealAmbientLocalizationTarget
import IdealStepTwo

set_option autoImplicit false
namespace Poincare4D.IdealWholeModel.Review
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking (NearHomeomorphismRel)
open Poincare4D.BingShrinking.Whitehead (Ambient stageT)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

variable {P : List Bool → Set (List Step)}
  {θ : List Bool → List Step → ℝ × ℝ → ℝ}

-- The canonical Quot really has the specified topology and equivalence closure.
theorem canonical_spec : IsAmbientMinusQuotient P θ (ambientMinusProjection P θ) := by
  refine ⟨isQuotientMap_quot_mk, fun x y => ⟨?_, ?_⟩⟩
  · exact Quot.eqvGen_exact
  · exact Quot.eqvGen_sound

-- A hair at the disk, its disk, and its closed hole become one class.
theorem hair_disk_hole_chain {x d b y : Ambient} {e : List Bool} {p : List Step}
    (hp : p ∈ P e) (hwh : ∀ n, SameStagePiece P n x d)
    (hd : d ∈ placedDisk p (θ e p)) (hb : b ∈ placedDisk p (θ e p))
    (hbh : b ∈ closedHole e p) (hy : y ∈ closedHole e p) :
    AmbientMinusRel P θ x y := by
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hwh))
    (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨e, p, hp, hd, hb⟩)))
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨e, p, hp, hbh, hy⟩))))

-- Closed holes include both end faces. An open-gap generator would fail this test.
theorem end_faces_in_hole (e : List Bool) (p : List Step) (a : Real.Angle) (z : ℂ)
    (hz : (a, z) ∈ pathMap p '' stageT) :
    (a, leftEndpoint e, z) ∈ closedHole e p ∧
      (a, rightEndpoint e, z) ∈ closedHole e p := by
  have h := (DS045CantorGapIntervals.leftEndpoint_lt_rightEndpoint e).le
  exact ⟨⟨hz, le_rfl, h⟩, ⟨hz, h, le_rfl⟩⟩

-- Local support test for each generator, not a proof of the frozen EqvGen target.
theorem generator_stays_inside
    {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
    (hn : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e)
    (hF : IsDiskFamily P ρ ε κ W θ) {x y : Ambient}
    (h : AmbientMinusGen P θ x y) : x ∈ coreU ∧ y ∈ coreU := by
  rcases h with hwh | hd | hh
  · obtain ⟨e, p, _, _, hx, hy⟩ := hwh 0
    exact ⟨piece4_subset_coreU e p hx, piece4_subset_coreU e p hy⟩
  · obtain ⟨e, p, hp, hx, hy⟩ := hd
    exact ⟨placedDisk_subset_coreU hn hρ hF hp hx, placedDisk_subset_coreU hn hρ hF hp hy⟩
  · obtain ⟨e, p, _, hx, hy⟩ := hh
    exact ⟨closedHole_subset_coreU e p hx, closedHole_subset_coreU e p hy⟩

-- Necessary condition for the fixed-exterior homeomorphism: no exterior collisions.
theorem fixed_exterior_injective {Y : Type} [TopologicalSpace Y] {q : Ambient → Y}
    (h : Ambient ≃ₜ Y) (hf : ∀ x, x ∉ coreU → h x = q x)
    {x y : Ambient} (hx : x ∉ coreU) (hy : y ∉ coreU) (heq : q x = q y) : x = y := by
  apply h.injective
  rw [hf x hx, hf y hy, heq]

-- The noncompact majorant quantifier retains every constant error test.
theorem majorant_implies_uniform {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {q : X → Y} {A : Set X} (hq : MajorantNearHomeomorphismRel q A) :
    NearHomeomorphismRel q A := by
  intro ε hε
  exact hq (fun _ => ε) continuous_const (fun _ => hε)

#print axioms canonical_spec
#print axioms hair_disk_hole_chain
#print axioms end_faces_in_hole
#print axioms generator_stays_inside
#print axioms fixed_exterior_injective
#print axioms majorant_implies_uniform
end Poincare4D.IdealWholeModel.Review
