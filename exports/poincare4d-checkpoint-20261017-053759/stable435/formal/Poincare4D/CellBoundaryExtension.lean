import DifferentialGeometry.Topology.Homeomorph.SphereExtension

/-!
# Extending prescribed boundary maps between parameterized closed cells

The boundaries used here are actual unit-sphere images under the supplied
closed-ball parameterizations.  The extension is the radial Alexander cone
homeomorphism already constructed in the reference library, conjugated by those
parameterizations.  No recognition of arbitrary tame sets as cells is assumed.
-/

noncomputable section

namespace Poincare4D.CellBoundaryExtension

open Set Metric Topology
open DifferentialGeometry.Topology

universe u v w z

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {C : Type w} [TopologicalSpace C]
variable {D : Type z} [TopologicalSpace D]

/-- The boundary of a parameterized unit closed cell is the subspace whose
inverse coordinates have norm one. -/
def coordinateBoundary (e : closedBall (0 : E) 1 ≃ₜ C) : Set C :=
  {x | ‖(e.symm x : E)‖ = 1}

/-- The coordinate boundary is genuinely parameterized by the standard sphere. -/
def boundaryCoordinates (e : closedBall (0 : E) 1 ≃ₜ C) :
    sphere (0 : E) 1 ≃ₜ coordinateBoundary e where
  toFun x := ⟨e ⟨x, sphere_subset_closedBall x.property⟩, by
    simp only [coordinateBoundary, mem_ofPred_eq, e.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.mp x.property⟩
  invFun x := ⟨e.symm x, mem_sphere_zero_iff_norm.mpr x.property⟩
  left_inv x := by
    apply Subtype.ext
    simp only [e.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    exact e.apply_symm_apply x
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.continuous.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)

omit [NormedSpace ℝ E] in
@[simp] theorem boundaryCoordinates_coe
    (e : closedBall (0 : E) 1 ≃ₜ C) (x : sphere (0 : E) 1) :
    (boundaryCoordinates e x : C) = e ⟨x, sphere_subset_closedBall x.property⟩ := rfl

/-- Convert a prescribed actual boundary map to its standard-sphere coordinates. -/
def boundaryMapInCoordinates
    (eC : closedBall (0 : E) 1 ≃ₜ C) (eD : closedBall (0 : F) 1 ≃ₜ D)
    (g : coordinateBoundary eC ≃ₜ coordinateBoundary eD) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
  ((boundaryCoordinates eC).trans g).trans (boundaryCoordinates eD).symm

/-- The radial Alexander extension of a prescribed boundary homeomorphism,
conjugated to the two given closed cells. -/
def extendBoundaryHomeomorph
    (eC : closedBall (0 : E) 1 ≃ₜ C) (eD : closedBall (0 : F) 1 ≃ₜ D)
    (g : coordinateBoundary eC ≃ₜ coordinateBoundary eD) : C ≃ₜ D :=
  (eC.symm.trans (closedBallHomeomorphExtension
    (boundaryMapInCoordinates eC eD g))).trans eD

/-- The extension agrees point by point with the prescribed map on the actual
coordinate boundary of the source cell. -/
theorem extendBoundaryHomeomorph_apply_boundary
    (eC : closedBall (0 : E) 1 ≃ₜ C) (eD : closedBall (0 : F) 1 ≃ₜ D)
    (g : coordinateBoundary eC ≃ₜ coordinateBoundary eD)
    (x : coordinateBoundary eC) :
    extendBoundaryHomeomorph eC eD g x = (g x : D) := by
  obtain ⟨v, rfl⟩ := (boundaryCoordinates eC).surjective x
  change eD (closedBallHomeomorphExtension (boundaryMapInCoordinates eC eD g)
    (eC.symm (eC ⟨v, sphere_subset_closedBall v.property⟩))) = _
  rw [eC.symm_apply_apply, closedBallHomeomorphExtension_apply_sphere]
  change (boundaryCoordinates eD (boundaryMapInCoordinates eC eD g v) : D) = _
  simp only [boundaryMapInCoordinates, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]

/-- Inverse boundary values are equally prescribed; this is the direction used
by the boundary identity in the local-replacement construction. -/
theorem extendBoundaryHomeomorph_symm_apply_boundary
    (eC : closedBall (0 : E) 1 ≃ₜ C) (eD : closedBall (0 : F) 1 ≃ₜ D)
    (g : coordinateBoundary eC ≃ₜ coordinateBoundary eD)
    (y : coordinateBoundary eD) :
    (extendBoundaryHomeomorph eC eD g).symm y = (g.symm y : C) := by
  apply (extendBoundaryHomeomorph eC eD g).injective
  rw [Homeomorph.apply_symm_apply, extendBoundaryHomeomorph_apply_boundary,
    g.apply_symm_apply]

/-- The closed-cell extension exists with both boundary formulas, and no
extension or shrinking property has been added as a hypothesis. -/
theorem exists_cell_homeomorph_extending_boundary
    (eC : closedBall (0 : E) 1 ≃ₜ C) (eD : closedBall (0 : F) 1 ≃ₜ D)
    (g : coordinateBoundary eC ≃ₜ coordinateBoundary eD) :
    ∃ J : C ≃ₜ D,
      (∀ x : coordinateBoundary eC, J x = (g x : D)) ∧
      (∀ y : coordinateBoundary eD, J.symm y = (g.symm y : C)) :=
  ⟨extendBoundaryHomeomorph eC eD g,
    extendBoundaryHomeomorph_apply_boundary eC eD g,
    extendBoundaryHomeomorph_symm_apply_boundary eC eD g⟩

/-- Assemble the precise inverse boundary identity required by
`LocalReplacement.localReplacementBase_eq_outside`.  The actual cell maps and
boundary map are supplied, while the interior extension is constructed here.
The target-edge condition identifies its actual exterior edge with its
parameterized sphere; it is not a claim of tame-cell recognition. -/
theorem exists_localReplacement_cell_homeomorph
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (r : X → Z) (s : Y → Z) (B B' : Set Z) (i : Z → Z)
    (eC : closedBall (0 : E) 1 ≃ₜ {x : X // r x ∈ B'})
    (eD : closedBall (0 : F) 1 ≃ₜ {y : Y // s y ∈ B})
    (g : coordinateBoundary eC ≃ₜ coordinateBoundary eD)
    (hedge : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      y ∈ coordinateBoundary eD)
    (hbase : ∀ y : coordinateBoundary eD,
      r (g.symm y).1.1 = i (s y.1.1)) :
    ∃ J : {x : X // r x ∈ B'} ≃ₜ {y : Y // s y ∈ B},
      (∀ x : coordinateBoundary eC, J x = (g x : {y : Y // s y ∈ B})) ∧
      (∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
        r (J.symm y).1 = i (s y.1)) := by
  refine ⟨extendBoundaryHomeomorph eC eD g,
    extendBoundaryHomeomorph_apply_boundary eC eD g, ?_⟩
  intro y hy
  let yb : coordinateBoundary eD := ⟨y, hedge y hy⟩
  have heq := extendBoundaryHomeomorph_symm_apply_boundary eC eD g yb
  change (extendBoundaryHomeomorph eC eD g).symm y =
    (g.symm yb : {x : X // r x ∈ B'}) at heq
  rw [heq]
  exact hbase yb

end Poincare4D.CellBoundaryExtension
