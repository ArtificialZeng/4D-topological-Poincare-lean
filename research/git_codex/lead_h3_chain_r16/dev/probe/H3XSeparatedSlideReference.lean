import H3XBandTopology
import H3XSlideIncidence

/-! The clean countertest is a genuine disconnected four-dimensional level.
Both old descending marks meet their prescribed ascending marks in one point. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H3X

open Section10Skeleton Matrix

local instance : TopologicalSpace (Fin 2) := ⊥
local instance : DiscreteTopology (Fin 2) := ⟨rfl⟩

abbrev DisconnectedMiddle := Fin 2 × (Sphere2 × Sphere2)

private def refPoint : Sphere2 :=
  let x := (unitSphere_pathConnected (n := 3) (by decide)).nonempty
  ⟨x.choose, x.choose_spec⟩

def referenceD (k : Fin 2) : C(Sphere2,DisconnectedMiddle) where
  toFun x := (k,refPoint,x)
  continuous_toFun := by fun_prop

def referenceA (α : Fin 2) : C(Sphere2,DisconnectedMiddle) where
  toFun x := (α,x,refPoint)
  continuous_toFun := by fun_prop

theorem reference_crossing_iff (k α : Fin 2) (x y : Sphere2) :
    referenceD k x = referenceA α y ↔ k = α ∧ x = refPoint ∧ y = refPoint := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,
      congrArg (fun p : DisconnectedMiddle => p.2.2) h,
      (congrArg (fun p : DisconnectedMiddle => p.2.1) h).symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

theorem reference_two_populated_rows :
    (∃! z : Sphere2 × Sphere2, referenceD 0 z.1 = referenceA 0 z.2) ∧
    (∃! z : Sphere2 × Sphere2, referenceD 1 z.1 = referenceA 1 z.2) := by
  suffices h : ∀ k : Fin 2, ∃! z : Sphere2 × Sphere2, referenceD k z.1 = referenceA k z.2 from
    ⟨h 0,h 1⟩
  intro k
  refine ⟨(refPoint,refPoint), rfl, ?_⟩
  intro z hz
  have he := (reference_crossing_iff k k z.1 z.2).mp hz
  exact Prod.ext he.2.1 he.2.2

def separatedUnitSlide : TransvectionStruct (Fin 2) ℤ :=
  ⟨0,1,by decide,1⟩

theorem separated_slide_requires_both_components (v : Fin 2 → ℤ)
    (h : v = Pi.single (1 : Fin 2) 1) :
    separatedUnitSlide.toMatrix.mulVec v 0 = 1 ∧
    separatedUnitSlide.toMatrix.mulVec v 1 = 1 := by
  subst v
  rw [transvection_mulVec_eq]
  norm_num [separatedUnitSlide, Pi.single_apply, Pi.smul_apply, Pi.add_apply]

/-- Any candidate new moving belt meeting both ascenders would have image
in two components. This fails before trying to construct an ambient band. -/
theorem no_moving_sphere_hits_both (d : C(Sphere2,DisconnectedMiddle)) :
    ¬ ((∃ x y, d x = referenceA 0 y) ∧ (∃ x y, d x = referenceA 1 y)) := by
  rintro ⟨⟨x,y,h₀⟩,⟨z,w,h₁⟩⟩
  letI : PathConnectedSpace Sphere2 :=
    isPathConnected_iff_pathConnectedSpace.mp (unitSphere_pathConnected (n := 3) (by decide))
  have hc : Continuous (fun x : Sphere2 => (d x).1) :=
    continuous_fst.comp d.continuous
  have he := (isPreconnected_univ : IsPreconnected (Set.univ : Set Sphere2)).constant
    hc.continuousOn (mem_univ x) (mem_univ z)
  change (d x).1 = (d z).1 at he
  rw [h₀,h₁] at he
  change (0 : Fin 2) = 1 at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

private def referenceHit (k α : Fin 2) : Type := if k = α then Unit else Empty

private def referenceHit_finite (k α : Fin 2) : Fintype (referenceHit k α) := by
  unfold referenceHit
  split <;> infer_instance

def initialReferenceTable : SignedHitTable (Fin 2) (Fin 2) where
  hit := referenceHit
  finite := referenceHit_finite
  sign _ _ _ := 1
  sign_unit _ _ _ := Or.inl rfl

private def changedReferenceHit (k α : Fin 2) : Type :=
  if k = 1 then referenceHit 1 α ⊕ referenceHit 0 α else referenceHit k α

def changedReferenceTable : SignedHitTable (Fin 2) (Fin 2) where
  hit := changedReferenceHit
  finite k α := by
    unfold changedReferenceHit
    split
    · letI := referenceHit_finite 1 α
      letI := referenceHit_finite 0 α
      infer_instance
    · exact referenceHit_finite k α
  sign _ _ _ := 1
  sign_unit _ _ _ := Or.inl rfl

private def referenceMoved (α : Fin 2) :
    changedReferenceTable.hit 1 α ≃
      initialReferenceTable.hit 1 α ⊕ initialReferenceTable.hit 0 α :=
  Equiv.cast (show changedReferenceHit 1 α = (referenceHit 1 α ⊕ referenceHit 0 α) from
    if_pos (rfl : (1 : Fin 2) = 1))

def referenceSignedSplit :
    SignedSlideSplit initialReferenceTable changedReferenceTable separatedUnitSlide where
  other k hk α := Equiv.cast (if_neg hk)
  other_sign _ _ _ _ := rfl
  moved := referenceMoved
  moved_sign α p := by
    change (1 : ℤ) = Sum.elim (fun _ => 1) (fun _ => 1 * 1) (referenceMoved α p)
    cases referenceMoved α p <;> rfl

theorem signed_slide_reference_nonvacuous :
    Nonempty (SignedSlideSplit initialReferenceTable changedReferenceTable separatedUnitSlide) ∧
      separatedUnitSlide.toMatrix.mulVec (Pi.single 1 1) ≠ Pi.single 1 1 :=
  ⟨⟨referenceSignedSplit⟩, transvection_not_identity_on_column separatedUnitSlide (by decide)⟩

#print axioms reference_two_populated_rows
#print axioms separated_slide_requires_both_components
#print axioms no_moving_sphere_hits_both
#print axioms signed_slide_reference_nonvacuous
end Poincare4D.H3X
