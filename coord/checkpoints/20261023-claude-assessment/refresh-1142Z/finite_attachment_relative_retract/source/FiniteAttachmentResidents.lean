import FiniteAttachmentRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteAttachmentRelativeRetract
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
open DifferentialGeometry.Topology.Manifold.Attachment

/-- The empty family still leaves a genuine parent and uses its given retract. -/
theorem empty_family_resident (X : Type*) [TopologicalSpace X] [T2Space X]
    (P : Set X) (D : StrongDeformationRetract P) :
    Nonempty (StrongDeformationRetract
      (familySpine (A := fun _ : Empty => PUnit) (B := fun _ : Empty => PUnit)
        (fun j => nomatch j) (fun j => nomatch j) (fun j => nomatch j) P)) := by
  apply finiteAttachmentRelativeRetractTarget_holds Empty
    (fun _ => PUnit) (fun _ => PUnit) X (fun j => nomatch j) (fun j => nomatch j)
    (fun j => nomatch j) (fun j => nomatch j) (fun j => nomatch j)
    (fun j => nomatch j) (fun j => nomatch j) P (fun j => nomatch j) D
  intro j
  exact j.elim

/-- An actual contracting interval child, not a reflexive all-space retract. -/
def intervalZeroRetract : StrongDeformationRetract ({0} : Set I) where
  retraction := ContinuousMap.const I ⟨0,mem_singleton 0⟩
  homotopy := {
    toHomotopy := {
      toContinuousMap := ⟨fun p => unitInterval.symm p.1 * p.2, by fun_prop⟩
      map_zero_left := by intro b; simp
      map_one_left := by intro b; simp }
    prop' := by
      intro t b hb
      have h : b = 0 := mem_singleton_iff.mp hb
      subst b
      simp }

section TwoIntervals
local instance : TopologicalSpace (Fin 2) := ⊥
local instance : DiscreteTopology (Fin 2) := ⟨rfl⟩

def twoIntervalInclusion (_j : Fin 2) : C(PUnit,I) := ContinuousMap.const PUnit 0
def twoIntervalAttaching (j : Fin 2) : C(PUnit,Fin 2) := ContinuousMap.const PUnit j

theorem twoIntervalInclusion_injective (j : Fin 2) : Injective (twoIntervalInclusion j) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem twoIntervalAttaching_injective : Injective (totalAttaching twoIntervalAttaching) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ h
  change j = k at h
  subst k
  exact congrArg (Sigma.mk j) (Subsingleton.elim a b)

theorem two_interval_resident : Nonempty (StrongDeformationRetract
    (familySpine twoIntervalInclusion twoIntervalAttaching (fun _ => {0}) univ)) := by
  let Dchild : ∀ j, StrongDeformationRetract
      (({0} : Set I) ∪ range (twoIntervalInclusion j)) := by
    intro j
    apply intervalZeroRetract.congr
    ext b
    simp [twoIntervalInclusion]
  exact exists_family_relative_retract_of_total_injective
    twoIntervalInclusion twoIntervalAttaching twoIntervalInclusion_injective
    twoIntervalAttaching_injective (fun _ => {0}) (fun _ => isClosed_singleton)
    univ Dchild (StrongDeformationRetract.refl (Fin 2)) (fun _ _ _ => trivial)

/-- The resident really retracts away non-core interval points. -/
theorem two_interval_spine_proper :
    familyCell twoIntervalInclusion twoIntervalAttaching 0 (1:I) ∉
      familySpine twoIntervalInclusion twoIntervalAttaching (fun _ => {0}) univ := by
  intro h
  rcases h with ⟨j,_,hj⟩ | hc
  · have hcross := (adjunctionCell_eq_lower_iff
      (totalInclusion twoIntervalInclusion) (totalAttaching twoIntervalAttaching)
      (totalInclusion_injective twoIntervalInclusion twoIntervalInclusion_injective)
      ⟨0,(1:I)⟩ j).mp hj.symm
    obtain ⟨⟨k,a⟩,ha,_⟩ := hcross
    have h01 : (0:I) = 1 := congrArg (fun b : Σ _ : Fin 2, I => b.2) ha
    exact zero_ne_one h01
  · obtain ⟨j,b,hb,hq⟩ := mem_iUnion.mp hc
    have hb0 : b = 0 := mem_singleton_iff.mp hb
    subst b
    have he := adjunctionCell_injective
      (totalInclusion twoIntervalInclusion) (totalAttaching twoIntervalAttaching)
      twoIntervalAttaching_injective hq
    have h01 : (0:I) = 1 := congrArg (fun b : Σ _ : Fin 2, I => b.2) he
    exact zero_ne_one h01

end TwoIntervals
end Poincare4D.FiniteAttachmentRelativeRetract
