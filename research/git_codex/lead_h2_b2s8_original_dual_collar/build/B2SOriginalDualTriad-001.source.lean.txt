import B2SStatements

noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Read the old collar at its upper endpoint to identify the new marked edge. -/
def upperEdgeHomeomorph (Z : RelTriad U) : Z.edge ≃ₜ (Z.side ∩ Z.upper : Set (W U)) where
  toFun a := by
    let x := Z.side_chart.symm (a, 1)
    exact ⟨x.val, x.property, (Z.side_upper x).mpr (by simp [x])⟩
  invFun a := (Z.side_chart ⟨a.val, a.property.1⟩).1
  left_inv a := by
    change (Z.side_chart (Z.side_chart.symm (a, 1))).1 = a
    rw [Z.side_chart.apply_symm_apply]
  right_inv a := by
    let x : Z.side := ⟨a.val, a.property.1⟩
    have ht : (Z.side_chart x).2 = 1 := (Z.side_upper x).mp a.property.2
    have hpair : ((Z.side_chart x).1, 1) = Z.side_chart x :=
      Prod.ext rfl ht.symm
    apply Subtype.ext
    change (Z.side_chart.symm ((Z.side_chart x).1, 1)).val = x.val
    rw [hpair, Z.side_chart.symm_apply_apply]
  continuous_toFun :=
    (continuous_subtype_val.comp
      (Z.side_chart.symm.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    continuous_fst.comp (Z.side_chart.continuous.comp (continuous_subtype_val.subtype_mk _))

/-- The literal old collar followed by transport of its edge and reversal of time. -/
def reversedSideChart (Z : RelTriad U) :
    Z.side ≃ₜ (Z.side ∩ Z.upper : Set (W U)) × unitInterval :=
  Z.side_chart.trans ((upperEdgeHomeomorph Z).prodCongr unitInterval.symmHomeomorph)

/-- Reverse the two marked faces in the same compact carrier and the same W. -/
def reversedTriad (Z : RelTriad U) : RelTriad U where
  carrier := Z.carrier
  lower := Z.upper
  upper := Z.lower
  side := Z.side
  edge := Z.side ∩ Z.upper
  boundary := Z.boundary
  compact := Z.compact
  lower_compact := Z.upper_compact
  upper_compact := Z.lower_compact
  side_compact := Z.side_compact
  lower_in := Z.upper_in
  upper_in := Z.lower_in
  side_in := Z.side_in
  boundary_eq := by
    rw [Z.boundary_eq]
    ext x
    simp only [mem_union]
    tauto
  edge_eq := rfl
  side_chart := reversedSideChart Z
  side_lower x := by
    change x.val ∈ Z.upper ↔ unitInterval.symm (Z.side_chart x).2 = 0
    rw [unitInterval.symm_eq_zero]
    exact Z.side_upper x
  side_upper x := by
    change x.val ∈ Z.lower ↔ unitInterval.symm (Z.side_chart x).2 = 1
    rw [unitInterval.symm_eq_one]
    exact Z.side_lower x

/-- The same continuous inclusions and the same carrier paths transpose. -/
theorem pi1Data_reversedTriad {Z : RelTriad U} (h : Pi1Data Z) : Pi1Data (reversedTriad Z) :=
  ⟨h.upper, h.lower, h.upper_meets, h.lower_meets⟩

theorem pi1Data_reversedTriad_iff (Z : RelTriad U) :
    Pi1Data (reversedTriad Z) ↔ Pi1Data Z :=
  ⟨fun h => ⟨h.upper, h.lower, h.upper_meets, h.lower_meets⟩, pi1Data_reversedTriad⟩

end Poincare4D.B2S
