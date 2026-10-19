import Poincare4D.KinkCoreCircle

/-!
The actual two-core adjunction strongly deforms onto its actual child copy.
On the old copy the actual strong circle retraction is used; the child copy
is fixed. The boundary is fixed throughout, so these maps descend through the
actual attaching quotient. This asserts a homotopy type of core spaces, not
a four-manifold or a kinky-handle regular-neighborhood theorem.
-/

noncomputable section

namespace Poincare4D.NextCoreRetraction

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualKinkLoop

variable (d : CoreData)

private def circleRetraction : C(d.Image, loopCircle) :=
  (KinkCoreCircle.exists_circle_strong_retraction d).choose

private theorem circleRetraction_right (z : loopCircle) :
    circleRetraction d (d.circleLoop z) = z :=
  (KinkCoreCircle.exists_circle_strong_retraction d).choose_spec.1 z

private def circleHomotopy : (ContinuousMap.id d.Image).Homotopy
    (d.circleLoop.comp (circleRetraction d)) :=
  (KinkCoreCircle.exists_circle_strong_retraction d).choose_spec.2.choose

private theorem circleHomotopy_fixed (t : I) (s : CellBoundary 2) :
    circleHomotopy d (t, d.boundaryLoop s) = d.boundaryLoop s :=
  (KinkCoreCircle.exists_circle_strong_retraction d).choose_spec.2.choose_spec
    t (boundaryCircle s)

private def boundaryCoordinate : C(d.Image, CellBoundary 2) :=
  (⟨boundaryCircle.symm, boundaryCircle.symm.continuous⟩ : C(loopCircle, CellBoundary 2)).comp
    (circleRetraction d)

private theorem boundaryCoordinate_loop (s : CellBoundary 2) :
    boundaryCoordinate d (d.boundaryLoop s) = s := by
  change boundaryCircle.symm (circleRetraction d (d.circleLoop (boundaryCircle s))) = s
  rw [circleRetraction_right, Homeomorph.symm_apply_apply]

def childInclusion : C(d.Image, d.Next) :=
  ⟨adjunctionCell d.childBoundary d.boundaryLoop,
    continuous_adjunctionCell d.childBoundary d.boundaryLoop⟩

private def retractionRep : d.Image ⊕ d.Image → d.Image :=
  Sum.elim id (fun x => d.childBoundary (boundaryCoordinate d x))

private theorem retractionRep_rel (x y : d.Image ⊕ d.Image)
    (h : adjunctionRel d.childBoundary d.boundaryLoop x y) :
    retractionRep d x = retractionRep d y := by
  rcases h with ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · change d.childBoundary s = d.childBoundary (boundaryCoordinate d (d.boundaryLoop s))
    rw [boundaryCoordinate_loop]
  · change d.childBoundary (boundaryCoordinate d (d.boundaryLoop s)) = d.childBoundary s
    rw [boundaryCoordinate_loop]

/-- The actual quotient retraction onto the child singular disk image. -/
def retraction : C(d.Next, d.Image) :=
  ⟨Quot.lift (retractionRep d) (retractionRep_rel d),
    continuous_adjunction_lift d.childBoundary d.boundaryLoop (retractionRep_rel d)
      (Continuous.sumElim continuous_id
        (d.childBoundary.continuous.comp (boundaryCoordinate d).continuous))⟩

@[simp] theorem retraction_child (x : d.Image) :
    retraction d (childInclusion d x) = x := rfl

@[simp] theorem retraction_old (x : d.Image) :
    retraction d (d.oldInclusion x) = d.childBoundary (boundaryCoordinate d x) := rfl

private def homotopyRep (t : I) : d.Image ⊕ d.Image → d.Next :=
  Sum.elim (childInclusion d) (fun x => d.oldInclusion (circleHomotopy d (t, x)))

private theorem homotopyRep_rel (t : I) (x y : d.Image ⊕ d.Image)
    (h : adjunctionRel d.childBoundary d.boundaryLoop x y) :
    homotopyRep d t x = homotopyRep d t y := by
  rcases h with ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · change childInclusion d (d.childBoundary s) =
      d.oldInclusion (circleHomotopy d (t, d.boundaryLoop s))
    rw [circleHomotopy_fixed]
    exact adjunction_coherence d.childBoundary d.boundaryLoop s
  · change d.oldInclusion (circleHomotopy d (t, d.boundaryLoop s)) =
      childInclusion d (d.childBoundary s)
    rw [circleHomotopy_fixed]
    exact (adjunction_coherence d.childBoundary d.boundaryLoop s).symm

private def homotopyFun (p : I × d.Next) : d.Next :=
  Quot.lift (homotopyRep d p.1) (homotopyRep_rel d p.1) p.2

private theorem homotopyFun_continuous : Continuous (homotopyFun d) := by
  apply (isQuotientMap_adjunctionMk d.childBoundary d.boundaryLoop).continuous_lift_prod_right
  have hchild : Continuous (fun p : I × d.Image => childInclusion d p.2) :=
    (childInclusion d).continuous.comp continuous_snd
  have hold : Continuous (fun p : I × d.Image =>
      d.oldInclusion (circleHomotopy d p)) :=
    d.oldInclusion.continuous.comp (circleHomotopy d).continuous
  have heq : (fun p : I × (d.Image ⊕ d.Image) => homotopyFun d
      (p.1, adjunctionMk d.childBoundary d.boundaryLoop p.2)) =
      (Sum.elim (fun p : I × d.Image => childInclusion d p.2)
        (fun p : I × d.Image => d.oldInclusion (circleHomotopy d p))) ∘
        (Homeomorph.prodSumDistrib (X := I) (Y := d.Image) (Z := d.Image)) := by
    funext p
    rcases p with ⟨t, x | x⟩ <;> rfl
  rw [heq]
  exact (Continuous.sumElim hchild hold).comp Homeomorph.prodSumDistrib.continuous

/-- The actual quotient homotopy fixes the whole child copy at every time. -/
def homotopy : (ContinuousMap.id d.Next).Homotopy
    ((childInclusion d).comp (retraction d)) where
  toFun := homotopyFun d
  continuous_toFun := homotopyFun_continuous d
  map_zero_left := by
    apply Quot.ind
    intro x
    cases x with
    | inl x => rfl
    | inr x =>
      change d.oldInclusion (circleHomotopy d (0, x)) = d.oldInclusion x
      rw [(circleHomotopy d).apply_zero]
      rfl
  map_one_left := by
    apply Quot.ind
    intro x
    cases x with
    | inl x => rfl
    | inr x =>
      change d.oldInclusion (circleHomotopy d (1, x)) =
        childInclusion d (d.childBoundary (boundaryCoordinate d x))
      rw [(circleHomotopy d).apply_one]
      have h := adjunction_coherence d.childBoundary d.boundaryLoop (boundaryCoordinate d x)
      have heq : d.boundaryLoop (boundaryCoordinate d x) =
          d.circleLoop (circleRetraction d x) := by
        change d.circleLoop (boundaryCircle (boundaryCircle.symm (circleRetraction d x))) = _
        rw [Homeomorph.apply_symm_apply]
      rw [heq] at h
      exact h.symm

@[simp] theorem homotopy_child (t : I) (x : d.Image) :
    homotopy d (t, childInclusion d x) = childInclusion d x := rfl

/-- The actual strong deformation retract onto the range of the embedded
child, packaged in the reference API with no assumed retraction field. -/
def strongDeformationRetractChild :
    DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
      (Set.range (childInclusion d)) where
  retraction :=
    ⟨fun x => ⟨childInclusion d (retraction d x), ⟨retraction d x, rfl⟩⟩,
      ((childInclusion d).continuous.comp (retraction d).continuous).subtype_mk _⟩
  homotopy := {
    toHomotopy := homotopy d
    prop' := by
      intro t x hx
      obtain ⟨y, rfl⟩ := hx
      exact homotopy_child d t y
  }

def homotopyEquivChild : d.Next ≃ₕ d.Image where
  toFun := retraction d
  invFun := childInclusion d
  left_inv := ⟨(homotopy d).symm⟩
  right_inv := by
    have heq : (retraction d).comp (childInclusion d) = ContinuousMap.id d.Image :=
      ContinuousMap.ext (retraction_child d)
    rw [heq]

/-- The actual next core again has circle homotopy type through the actual
child retraction and the actual child's marked-circle equivalence. -/
def homotopyEquivCircle : d.Next ≃ₕ loopCircle :=
  (homotopyEquivChild d).trans (KinkCoreCircle.homotopyEquivCircle d)

@[simp] theorem homotopyEquivCircle_invFun :
    (homotopyEquivCircle d).invFun = (childInclusion d).comp d.circleLoop := rfl

end Poincare4D.NextCoreRetraction
