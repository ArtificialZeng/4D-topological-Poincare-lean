import A9XFamilyPosition
import A9XWhitneyNormalization
import R3CAssembly

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 GPL.Global
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

abbrev InwardSphereSupply {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row34R3.Row3Geometry Q) : Prop :=
  ∀ a : PortIndex Q 1,
    ∃ (f : C(CylinderSphere,Complement Q)) (S : ImmersedSurface (Row34R3.coreAmbient E) f),
      S.source.regular = univ ∧ (R.compression a.1 a.2).sphere.Homotopic f

/-- The remaining coefficient problem uses the exact regular-sphere premise
of the frozen R3 Whitney pairing leaf. -/
def inwardFamilyCoefficientTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2))
    (E : Row34R3.Row3Geometry Q), InwardSphereSupply R E →
    Nonempty (Row34R3.Row3AlgebraicDualOutput R E)

theorem inwardFamilyCore_preimage_compact {Q : LevelTree} (E : Row34R3.Row3Geometry Q)
    {L : Set (Complement Q)} (hL : IsCompact L) : IsCompact (familyMap E.core ⁻¹' L) := by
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

theorem inwardFamilyCompactWindows {Q : LevelTree} (E : Row34R3.Row3Geometry Q)
    (D : Geometry (Row34R3.coreAmbient E)) {f : C(CylinderSphere,Complement Q)}
    (S : ImmersedSurface (Row34R3.coreAmbient E) f) (hS : S.source.regular = univ)
    (L : Set (Complement Q)) (hL : IsCompact L) :
    (∃ W : Window D S, W.window = univ) ∧
    ∃ V : Window D (familyImmersion E.core E.core_immersion), V.window = familyMap E.core ⁻¹' L := by
  refine ⟨compactWindow_holds S D univ isCompact_univ (by rw [hS]),?_⟩
  apply compactWindow_holds
  · exact inwardFamilyCore_preimage_compact E hL
  · rintro ⟨b,x⟩ _
    change x ∈ (E.core_immersion b).source.regular
    rw [E.core_regular]
    exact mem_univ _

/-- A prepared perturbation problem against the sigma family gives one
terminal sphere and finite intersections with every original core. -/
theorem inwardFamilyCommonMove {Q : LevelTree} (E : Row34R3.Row3Geometry Q)
    (D : Geometry (Row34R3.coreAmbient E)) {f : C(CylinderSphere,Complement Q)}
    (S : ImmersedSurface (Row34R3.coreAmbient E) f) (hS : S.source.regular = univ)
    (P : Problem D S (familyImmersion E.core E.core_immersion)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Result P ε, J.immersion.source.regular = univ ∧ f.Homotopic (moved (J.lift 1) f) ∧
      ∀ b, Nonempty (FiniteIntersections J.immersion (E.core_immersion b)) := by
  obtain ⟨J⟩ := globalDiskTransversality_holds (Complement Q) CylinderSphere
    (SheetFamily (PortIndex Q 1)) (Row34R3.coreAmbient E) D f (familyMap E.core)
    S (familyImmersion E.core E.core_immersion) P ε hε
  obtain ⟨hits⟩ := J.intersections
  exact ⟨J,J.same_source ▸ hS,⟨movedHomotopy J⟩,fun b => ⟨restrictFamilyIntersections hits b⟩⟩

def inwardWhitneyOfCoefficients {Q : LevelTree}
    {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {E : Row34R3.Row3Geometry Q}
    (F : Row34R3.Row3AlgebraicDualOutput R E) : Row34R3.Row3WhitneyDual R E := by
  classical
  have h (a b : PortIndex Q 1) :=
    whitney_of_pairing (F.intersections a b) (F.based a) (E.core_based b) (a = b) (F.pairing a b)
  exact {
    sphere := F.sphere
    from_compression := F.from_compression
    immersion := F.immersion
    regular := F.regular
    based := F.based
    intersections := F.intersections
    point := fun a b => Classical.choose (h a b)
    point_isSome := fun a b => (Classical.choose_spec (h a b)).1
    paired := fun a b => Classical.choice (Classical.choose_spec (h a b)).2 }

theorem parallelCapWhitneyPairing_iff_coefficients :
    Row34R3.ParallelCapWhitneyPairingTarget ↔ inwardFamilyCoefficientTarget := by
  constructor
  · intro H Q R E h
    obtain ⟨W⟩ := H Q R E h
    exact ⟨W.toOutput⟩
  · intro H Q R E h
    obtain ⟨F⟩ := H Q R E h
    exact ⟨inwardWhitneyOfCoefficients F⟩

end Poincare4D.A9X
