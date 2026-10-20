import HighCellFundamentalGroup

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContinuousMap

universe u
namespace Poincare4D.HighIndexCellPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.CellAttachment

/-- Path connectedness comes from the ACTUAL outer/inner union and a real
shell resident. It is not assumed for the new adjunction space. -/
theorem pathConnected_cellAdjunction {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (k : ℕ) (hk : 3≤k)
    (φ : CellBoundary k→X) (hφ : Continuous φ) :
    PathConnectedSpace (CellAdjunctionSpace k φ) := by
  let _ : PathConnectedSpace (outer k φ) := pathConnectedSpace_outer k φ hφ
  let _ : ContractibleSpace (inner k φ) := contractibleSpace_inner k φ
  have hO : IsPathConnected (outer k φ) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hI : IsPathConnected (inner k φ) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hboth : (outer k φ ∩ inner k φ).Nonempty :=
    ⟨(highOverlapBasepoint k hk φ).val,(highOverlapBasepoint k hk φ).property⟩
  apply pathConnectedSpace_iff_univ.mpr
  rw [←outer_union_inner k φ]
  exact hO.union hI hboth

/-- A based pi1 criterion with the actual modern End.of/asHom wrappers. -/
theorem simplyConnected_iff_based_pi1_trivial {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    SimplyConnectedSpace X ↔ ∀g : FundamentalGroup X x,g=1 := by
  constructor
  · intro h
    let _ := h
    exact fun g=>Subsingleton.elim g 1
  · intro h
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨inferInstance,?_⟩
    intro y p
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
    have hp : (CategoryTheory.End.of (Path.Homotopic.Quotient.mk p) : FundamentalGroup X y)=1 := by
      apply e.injective
      rw [map_one]
      exact h _
    exact Path.Homotopic.Quotient.exact (congrArg CategoryTheory.End.asHom hp)

/-- Attaching a real k-cell, k>=3, preserves AND reflects simple connectivity. -/
theorem highCellAdjunction_simplyConnected_iff {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (k : ℕ) (hk : 3≤k)
    (φ : CellBoundary k→X) (hφ : Continuous φ) :
    SimplyConnectedSpace X ↔ SimplyConnectedSpace (CellAdjunctionSpace k φ) := by
  let _ := pathConnected_cellAdjunction k hk φ hφ
  let x : X := Classical.choice inferInstance
  let e := highCellAdjunctionLowerEquiv k hk φ hφ x
  rw [simplyConnected_iff_based_pi1_trivial x,
    simplyConnected_iff_based_pi1_trivial (adjunctionLower φ x)]
  constructor
  · intro hx g
    obtain ⟨q,rfl⟩ := e.surjective g
    exact (congrArg e (hx q)).trans (map_one e)
  · intro hy q
    apply e.injective
    exact (hy (e q)).trans (map_one e).symm

end Poincare4D.HighIndexCellPi1
