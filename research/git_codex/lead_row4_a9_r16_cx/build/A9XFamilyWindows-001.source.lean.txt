import A9XFamilyPosition

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 Row4Design GPL.Global
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree}
  {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {E : Row3Geometry Q}
  (A : RoundedAtlas R E) (a : PortIndex Q 1)

theorem familyCore_preimage_compact (E : Row3Geometry Q)
    {L : Set (Complement Q)} (hL : IsCompact L) :
    IsCompact (familyMap E.core ⁻¹' L) := by
  have he : familyMap E.core ⁻¹' L = ⋃ b : PortIndex Q 1, Sigma.mk b '' (E.core b ⁻¹' L) := by
    ext p
    constructor
    · rcases p with ⟨b,x⟩
      intro hx
      exact mem_iUnion.mpr ⟨b,x,hx,rfl⟩
    · intro h
      obtain ⟨b,hb⟩ := mem_iUnion.mp h
      obtain ⟨x,hx,rfl⟩ := hb
      exact hx
  rw [he]
  exact isCompact_iUnion fun b =>
    ((E.core_proper b).isCompact_preimage hL).image continuous_sigmaMk

theorem familyCoreCompactWindow (E : Row3Geometry Q) (D : Geometry (coreAmbient E))
    (L : Set (Complement Q)) (hL : IsCompact L) :
    ∃ V : Window D (familyImmersion E.core E.core_immersion),
      V.window = familyMap E.core ⁻¹' L := by
  apply compactWindow_holds
  · exact familyCore_preimage_compact E hL
  · rintro ⟨b,x⟩ _
    change x ∈ (E.core_immersion b).source.regular
    rw [E.core_regular]
    trivial

/-- The remaining data for a simultaneous common-core move, with both compact
windows supplied by the finite-atlas and proper-core theorems. -/
structure FamilyPreparation where
  L : Set (Complement Q)
  compact : IsCompact L
  normal : Nonempty (NormalCrossings (familyImmersion E.core E.core_immersion))
  fixedSet : (Set (coreAmbient E).Space)
  closed_fixedSet : IsClosed fixedSet
  region : (Set (coreAmbient E).Space)
  open_region : IsOpen region
  region_regular : region ⊆ (coreAmbient E).charts.regular
  region_in_range : region ⊆ range (coreAmbient E).into
  movable : ∀ p, (coreAmbient E).into (foldRepaired R a p) ∈ fixedSet ∪ region
  buffer : ℝ
  buffer_pos : 0 < buffer
  separated : ∀ p q, familyMap E.core q ∉ L →
    buffer ≤ A.geometry.metric.dist ((coreAmbient E).into (foldRepaired R a p))
      ((coreAmbient E).into (familyMap E.core q))
  prepared : ∃ U : Set (coreAmbient E).Space, IsOpen U ∧ fixedSet ⊆ U ∧
    ∀ p q, (coreAmbient E).into (foldRepaired R a p) ∈ U →
      foldRepaired R a p = familyMap E.core q →
      TransverseAt (roundedImmersion R E A a) (familyImmersion E.core E.core_immersion) p q

theorem familyProblem_of_preparation (P : FamilyPreparation A a) :
    Nonempty (NativeFamilyProblem A a) := by
  obtain ⟨W,hW⟩ := roundedCompactWindow R E A a
  obtain ⟨V,hV⟩ := familyCoreCompactWindow E A.geometry P.L P.compact
  refine ⟨{
    problem := {
      first := W
      second := V
      normal := P.normal
      fixedSet := P.fixedSet
      closed_fixedSet := P.closed_fixedSet
      region := P.region
      open_region := P.open_region
      region_regular := P.region_regular
      region_in_range := P.region_in_range
      movable := P.movable
      buffer := P.buffer
      buffer_pos := P.buffer_pos
      separated := ?_
      prepared := P.prepared }
    ε := P.buffer
    positive := P.buffer_pos }⟩
  intro p q h
  rw [hW,hV] at h
  exact P.separated p q (h.resolve_left (fun hu => hu (mem_univ p)))

def familyPreparationTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (A : RoundedAtlas R E) (a : PortIndex Q 1), Nonempty (FamilyPreparation A a)

theorem nativeFamilyProblemTarget_of_preparation (h : familyPreparationTarget) :
    nativeFamilyProblemTarget := by
  intro Q R E A a
  obtain ⟨P⟩ := h Q R E A a
  exact familyProblem_of_preparation A a P

end Poincare4D.A9X
