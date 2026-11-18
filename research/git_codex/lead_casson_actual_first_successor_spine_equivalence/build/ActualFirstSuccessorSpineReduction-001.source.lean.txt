import ActualFirstSuccessorTracks

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)

variable (T : LevelTree) (v : Vertex T 6)

def firstSpineTargetEquiv : Branch T v 1 ≃ₕ FirstFilledGraphAdjunction T v :=
  ((firstNormalizedEquiv T v).trans (firstNormalizedRegroupHomeomorph T v).toHomotopyEquiv).trans
    (firstFilledGraphEquiv T v)

def firstMarkedGraphComparison : C(FirstGraphAdjunction T v,FirstFilledGraphAdjunction T v) :=
  (((firstSpineTargetEquiv T v).toFun).comp (firstSuccessorComplexMap T v)).comp
    ((firstGraphRegroupHomeomorph T v).symm : C(_, _))

theorem firstMarkedGraphComparison_child (z : FirstGraphFamily T v) :
    firstMarkedGraphComparison T v (firstGraphAdjunctionGraph T v z) = firstFilledGraphChild T v z := by
  have hx : (firstGraphRegroupHomeomorph T v).symm (firstGraphAdjunctionGraph T v z) =
      firstSuccessorGraphCell T v z := by
    rw [← firstGraphRegroup_graph T v z,Homeomorph.symm_apply_apply]
  change firstFilledGraphProjection T v
    (firstNormalizedRegroupHomeomorph T v
      (firstEmbeddedNormalizedMap T v ((firstGraphRegroupHomeomorph T v).symm
        (firstGraphAdjunctionGraph T v z)))) = _
  rw [hx,firstEmbeddedNormalizedMap_graph,firstNormalizedRegroup_child]
  exact firstFilledGraphProjection_child T v z

theorem firstMarkedGraphComparison_parent (p : FirstParentTree T v) :
    firstMarkedGraphComparison T v
      (firstGraphRegroupHomeomorph T v (firstSuccessorParentCell T v p)) =
        firstFilledGraphCore T v (firstProjectedParentTree T v p) := by
  change firstFilledGraphProjection T v
    (firstNormalizedRegroupHomeomorph T v
      (firstEmbeddedNormalizedMap T v ((firstGraphRegroupHomeomorph T v).symm
        (firstGraphRegroupHomeomorph T v (firstSuccessorParentCell T v p))))) = _
  rw [Homeomorph.symm_apply_apply,firstEmbeddedNormalizedMap_parent_factors,
    firstNormalizedRegroup_core,firstFilledGraphProjection_core]

theorem firstMarkedGraphComparison_collar (w : BranchVertex T v 1) (t : I) :
    (∃ p : FirstFilledParent T v,
      firstMarkedGraphComparison T v
        (firstGraphRegroupHomeomorph T v (firstSuccessorCollarCell T v w t)) =
          firstFilledGraphCore T v p) ∨
    (∃ z : FiniteKinkCoreGraph.PinchedInterval (FirstCount T v w),
      firstMarkedGraphComparison T v
        (firstGraphRegroupHomeomorph T v (firstSuccessorCollarCell T v w t)) =
          firstFilledGraphChild T v ⟨w,z⟩) := by
  rcases firstEmbeddedNormalizedMap_collar_tracks T v w t with ⟨p,hp⟩ | ⟨u,hu⟩
  · left
    refine ⟨p,?_⟩
    change firstFilledGraphProjection T v (firstNormalizedRegroupHomeomorph T v
      (firstEmbeddedNormalizedMap T v ((firstGraphRegroupHomeomorph T v).symm
        (firstGraphRegroupHomeomorph T v (firstSuccessorCollarCell T v w t))))) = _
    rw [Homeomorph.symm_apply_apply,← hp,firstNormalizedRegroup_core,firstFilledGraphProjection_core]
  · right
    obtain ⟨z,hz⟩ := firstChildAxisTrack_graph T v w u
    refine ⟨z,?_⟩
    change firstFilledGraphProjection T v (firstNormalizedRegroupHomeomorph T v
      (firstEmbeddedNormalizedMap T v ((firstGraphRegroupHomeomorph T v).symm
        (firstGraphRegroupHomeomorph T v (firstSuccessorCollarCell T v w t))))) = _
    rw [Homeomorph.symm_apply_apply,← hu,hz,firstEmbeddedNormalizedMap_graph,firstNormalizedRegroup_child]
    exact firstFilledGraphProjection_child T v ⟨w,z⟩

/-- The exact reduced comparison. Both connecting cores have been proved
contractible, and the comparison on each original child graph is the literal
inclusion. The distinct axis and center markings are retained. -/
theorem firstSuccessorSpineEquivalence_iff :
    (∃ e : FirstSuccessorComplex T v ≃ₕ Branch T v 1,
      e.toFun = firstSuccessorComplexMap T v) ↔
    (∃ e : FirstGraphAdjunction T v ≃ₕ FirstFilledGraphAdjunction T v,
      e.toFun = firstMarkedGraphComparison T v) := by
  constructor
  · rintro ⟨e,he⟩
    let a := (firstGraphRegroupHomeomorph T v).symm.toHomotopyEquiv
    let b := firstSpineTargetEquiv T v
    refine ⟨(a.trans e).trans b,?_⟩
    apply ContinuousMap.ext
    intro x
    change b (e.toFun (a x)) = b (firstSuccessorComplexMap T v (a x))
    rw [he]
  · rintro ⟨e,he⟩
    let a := (firstGraphRegroupHomeomorph T v).toHomotopyEquiv
    let b := firstSpineTargetEquiv T v
    let c := (a.trans e).trans b.symm
    have hh : c.toFun.Homotopic (firstSuccessorComplexMap T v) := by
      have hx : c.toFun = (b.invFun.comp b.toFun).comp (firstSuccessorComplexMap T v) := by
        apply ContinuousMap.ext
        intro x
        change b.invFun (e.toFun (a x)) = b.invFun (b (firstSuccessorComplexMap T v x))
        rw [he]
        change b.invFun (b (firstSuccessorComplexMap T v
          ((firstGraphRegroupHomeomorph T v).symm (firstGraphRegroupHomeomorph T v x)))) = _
        rw [Homeomorph.symm_apply_apply]
      rw [hx]
      exact Homotopic.comp b.left_inv (Homotopic.refl (firstSuccessorComplexMap T v))
    let d : FirstSuccessorComplex T v ≃ₕ Branch T v 1 :=
      { toFun := firstSuccessorComplexMap T v
        invFun := c.invFun
        left_inv := (Homotopic.comp (Homotopic.refl c.invFun) hh.symm).trans c.left_inv
        right_inv := (Homotopic.comp hh.symm (Homotopic.refl c.invFun)).trans c.right_inv }
    exact ⟨d,rfl⟩

/-- A sufficient finite HEP and marking comparison after the explicit
collapse maps. In particular an unrelated equivalence between the two
unmarked wedges cannot supply the third conjunct. -/
def FirstSuccessorWedgeLeaf : Prop :=
  (∃ e : FirstGraphAdjunction T v ≃ₕ FirstAxisWedge T v, e.toFun = firstAxisCoreCollapse T v) ∧
  (∃ e : FirstFilledGraphAdjunction T v ≃ₕ FirstCenterWedge T v, e.toFun = firstCenterCoreCollapse T v) ∧
  ∃ e : FirstAxisWedge T v ≃ₕ FirstCenterWedge T v,
    ((firstCenterCoreCollapse T v).comp (firstMarkedGraphComparison T v)).Homotopic
      (e.toFun.comp (firstAxisCoreCollapse T v))

theorem firstSuccessorSpineEquivalence_of_wedge (h : FirstSuccessorWedgeLeaf T v) :
    ∃ e : FirstSuccessorComplex T v ≃ₕ Branch T v 1,
      e.toFun = firstSuccessorComplexMap T v := by
  apply (firstSuccessorSpineEquivalence_iff T v).mpr
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,e,hcmp⟩ := h
  let c := (a.trans e).trans b.symm
  have hh : (firstMarkedGraphComparison T v).Homotopic c.toFun := by
    have H := (Homotopic.comp b.left_inv (Homotopic.refl (firstMarkedGraphComparison T v))).symm
    have H' := Homotopic.comp (Homotopic.refl b.invFun) hcmp
    rw [hb] at H
    have eq₁ : (b.invFun.comp (firstCenterCoreCollapse T v)).comp (firstMarkedGraphComparison T v) =
        b.invFun.comp ((firstCenterCoreCollapse T v).comp (firstMarkedGraphComparison T v)) := rfl
    rw [eq₁] at H
    rw [← ha] at H'
    exact H.trans H'
  refine ⟨⟨firstMarkedGraphComparison T v,c.invFun,?_,?_⟩,rfl⟩
  · exact (Homotopic.comp (Homotopic.refl c.invFun) hh).trans c.left_inv
  · exact (Homotopic.comp hh (Homotopic.refl c.invFun)).trans c.right_inv

end Poincare4D.ActualMitosis
