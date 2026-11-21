import A9XCoreBlockSeparation6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open DifferentialGeometry.Topology
open FiniteKinkPorts (outerRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private def cylinderMarkAway {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A,X)) : MappingCylinder f → Option A := by
  classical
  let read : (A × unitInterval) ⊕ X → Option A :=
    Sum.elim (fun p => if p.2 = 0 then none else some p.1) (fun _ => none)
  refine Quot.lift read ?_
  rintro a b ⟨p,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> simp [read]

private theorem cylinderMarkAway_product {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A,X)) (p : A × unitInterval) (hp : p.2 ≠ 0) :
    cylinderMarkAway f (mappingCylinderProduct f p) = some p.1 := by
  classical
  change (if p.2 = 0 then none else some p.1) = _
  exact ite_eq_right hp

private theorem actualEdge_injective {Q : LevelTree} (a : PortIndex Q 1) :
    Function.Injective ((SpinesR3Assembly.finiteSpines Q 2).edge (1 : Fin 2) a) := by
  intro x y h
  let D := SpinesR3Assembly.finiteSpines Q 2
  have he : generatorCircle Q 1 a x = generatorCircle Q 1 a y :=
    (D.edge_eq (1 : Fin 2) a x).symm.trans ((congrArg Subtype.val h).trans (D.edge_eq (1 : Fin 2) a y))
  let count := fun k => childCount Q 1 ⟨a.1,k⟩
  change CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 a.1) count a.2
      (x,GlobalPlumbingCore.normalZero) =
    CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 a.1) count a.2
      (y,GlobalPlumbingCore.normalZero) at he
  exact congrArg Prod.fst
    ((CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (Q.sign 1 a.1) count a.2).injective he)

theorem actualExtendedCore_closedExterior_injective {Q : LevelTree} (a : PortIndex Q 1) :
    InjOn (actualExtendedCore Q a) (coreExterior (outerRadius (childCount Q 1 a))) := by
  intro x hx y hy he
  let r := outerRadius (childCount Q 1 a)
  let hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  let X : coreExterior r := ⟨x,hx⟩
  let Y : coreExterior r := ⟨y,hy⟩
  let p := coreExteriorCoordinates hr X
  let q := coreExteriorCoordinates hr Y
  let D := SpinesR3Assembly.finiteSpines Q 2
  let B := D.block ⟨1,by decide⟩ a.1
  let E := D.edge (1 : Fin 2) a
  have hC (v : coreExterior r) :
      (actualExtendedCore Q a v.val).val = extendedCoreCylinderStage Q a (coreExteriorCoordinates hr v) :=
    corePlaneMapStage_cylinder hr (extendedCoreDiskStage Q a) (extendedCoreCylinderStage Q a)
      (extendedCore_boundary_agrees Q a) v
  have hc := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1
    ((hC X).symm.trans ((congrArg Subtype.val he).trans (hC Y)))
  have hM : mappingCylinderProduct B.collapse (E p.1,p.2) =
      mappingCylinderProduct B.collapse (E q.1,q.2) := B.cylinder.toEquiv.injective hc
  have ht : p.2 = q.2 := congrArg (mappingCylinderHeight B.collapse) hM
  have hp₀ : p.2 ≠ 0 := fun h => (coreExteriorCoordinates_pos hr X).ne' (congrArg Subtype.val h)
  have hq₀ : q.2 ≠ 0 := fun h => (coreExteriorCoordinates_pos hr Y).ne' (congrArg Subtype.val h)
  have hm := congrArg (cylinderMarkAway B.collapse) hM
  rw [cylinderMarkAway_product B.collapse (E p.1,p.2) hp₀,
    cylinderMarkAway_product B.collapse (E q.1,q.2) hq₀] at hm
  have hangle := actualEdge_injective a (Option.some.inj hm)
  exact congrArg Subtype.val (coreExteriorCoordinates_injective hr (Prod.ext hangle ht))

/-- Any remaining distinct-parameter coincidence involving the strict
exterior has two closed-exterior parameters and meets the taper. -/
theorem joinedCore_exterior_coincidence_meets_taper {Q : LevelTree} (a : PortIndex Q 1)
    (x y : Plane) (hne : x ≠ y)
    (hE : outerRadius (childCount Q 1 a) < ‖x‖ ∨ outerRadius (childCount Q 1 a) < ‖y‖)
    (hxy : joinedCore a x = joinedCore a y) :
    x ∈ joinTaperSupport a ∨ y ∈ joinTaperSupport a := by
  have hx : outerRadius (childCount Q 1 a) ≤ ‖x‖ := by
    rcases hE with h | h
    · exact h.le
    · exact le_of_not_gt (fun hx => joinedCore_diskInterior_ne_exterior a x y hx h.le hxy)
  have hy : outerRadius (childCount Q 1 a) ≤ ‖y‖ := by
    rcases hE with h | h
    · exact le_of_not_gt (fun hy => joinedCore_diskInterior_ne_exterior a y x hy h.le hxy.symm)
    · exact h.le
  by_contra h
  push Not at h
  exact hne (actualExtendedCore_closedExterior_injective a hx hy
    ((joinTrack_fixed_off_taper a 1 x h.1).symm.trans
      (hxy.trans (joinTrack_fixed_off_taper a 1 y h.2))))

end Poincare4D.A9X
