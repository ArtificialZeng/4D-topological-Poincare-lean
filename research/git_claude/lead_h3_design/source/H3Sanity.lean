import H3Assembly

/-!
# §10 H3 — sanity instances and rejected variants (LEAD-CL-H3-DESIGN)

Original theorem INCOMPLETE. No instance of `BlueprintR21` exists in the environment, so
no instance of a certificate that mentions a blueprint can be given. The instances here
are the blueprint-free ones: an empty sheet system with an empty tower family in an
ARBITRARY level, and the algebraic normal forms. Rejected variants are in `H3Assembly`
(`not_passNormalForm_two`, `TowerCoverage.not_single`) and below.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.Sanity
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- No towers, in any level. -/
def emptyTowers (S : Set (W U)) : TowerFamily S where
  count := 0
  tree := fun j => j.elim0
  tower := fun j => j.elim0
  disjoint := fun i => i.elim0

/-- No sheets. -/
def noSheets (S : Set (W U)) : Fin 0 → C(Sphere2,S) := fun k => k.elim0

/-- HONEST INSTANCE (empty handle families): the signed sheet system of no sheets. -/
def emptySigned (S : Set (W U)) : SignedSheets (noSheets S) (noSheets S) where
  finite := fun k => k.elim0
  sign := fun k => k.elim0
  sign_unit := fun k => k.elim0
  transverse := fun k => k.elim0

/-- HONEST INSTANCE: the empty tower family covers the empty sheet system. -/
def emptyCoverage (S : Set (W U)) : TowerCoverage (emptySigned S) (emptyTowers S) where
  pair := fun j => Fin.elim0 j
  coverage := (Equiv.equivOfIsEmpty (Fin 0 × Bool) (SheetEvent (noSheets S) (noSheets S)))
  coverage_eq := fun j => Fin.elim0 j

theorem emptyCoverage_nonempty (S : Set (W U)) :
    Nonempty (TowerCoverage (emptySigned S) (emptyTowers S)) := ⟨emptyCoverage S⟩

/-- The count lemma on the instance: no intersections. -/
theorem empty_events (S : Set (W U)) : Nat.card (SheetEvent (noSheets S) (noSheets S)) = 0 := by
  exact (emptyCoverage S).card_events

/-- HONEST INSTANCE: the identity matrix is in pass normal form (no pass needed). -/
theorem passNormalForm_id (n : ℕ) :
    PassNormalForm (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :=
  ⟨LinearEquiv.refl ℤ _, Equiv.refl _, fun _ _ => rfl⟩

/-- HONEST INSTANCE with a genuine pass: the slide matrix `(x,y) ↦ (x+y, y)`. -/
def slide : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v 0 + v 1, v 1]
  map_add' v w := by
    funext k
    fin_cases k <;> simp
    all_goals ring
  map_smul' c v := by
    funext k
    fin_cases k <;> simp
    all_goals ring

theorem slide_bijective : Bijective slide := by
  refine ⟨fun v w h => ?_, fun u => ⟨![u 0 - u 1, u 1], ?_⟩⟩
  · have h0 : v 0 + v 1 = w 0 + w 1 := by simpa [slide] using congrFun h 0
    have h1 : v 1 = w 1 := by simpa [slide] using congrFun h 1
    funext k
    fin_cases k
    · show v 0 = w 0
      omega
    · exact h1
  · funext k
    fin_cases k <;> simp [slide]

theorem passNormalForm_slide : PassNormalForm slide := (passNormalForm_iff slide).mpr slide_bijective

section Slot
variable {R : OriginalRealization U} {O : H1.H1Output R} (B : BlueprintR21 O)

/-- The empty provenance slot. -/
def falseSlot : Provenance B.core where
  middle := fun _ _ => False
  pass := fun _ _ _ => False

/-- REJECTED VARIANT: with the empty slot H3a is false, although H3b, H3c, H3d hold
vacuously. The four sub-targets are meaningful only for one common slot. -/
theorem not_h3aTarget_falseSlot : ¬ H3aTarget B (falseSlot B) := fun ⟨_, _, h⟩ => h

theorem h3bTarget_falseSlot : H3bTarget B (falseSlot B) := fun _ _ h => h.elim
theorem h3cTarget_falseSlot : H3cTarget B (falseSlot B) := fun _ _ h => h.elim
theorem h3dTarget_falseSlot : H3dTarget B (falseSlot B) := fun _ _ _ _ h => h.elim

/-- Every package has nonsingular coefficients in the skeleton's sense and its pass
fields are in normal form: the two readings of H3b/H3c agree on a package. -/
theorem package_consistent (p : Package B) (i : ℕ) :
    PassNormalForm (p.T.unverifiedCoefficients i).intersectionMap ∧
      (p.T.unverifiedCoefficients i).Nonsingular :=
  ⟨⟨p.N.basis i, p.N.matching i, p.N.delta i⟩, augmentedNonsingular_of_pass p.N i⟩

end Slot
end Poincare4D.H3.Sanity
