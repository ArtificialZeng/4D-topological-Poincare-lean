import HoleRoundGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleRound
open Set Topology

abbrev Base := {x : Space // radius x = 1}
abbrev OffDisk := {x : Space // 0 < radius x}
abbrev Positive := Set.Ioi (0 : ℝ)

theorem compact_base : IsCompact {x : Space | radius x = 1} := by
  refine (isCompact_closedBall (0 : Space) 2).of_isClosed_subset
    (isClosed_eq continuous_radius continuous_const) ?_
  intro x hx
  have hu : outward x.1 ≤ 1 := (le_max_left _ _).trans_eq hx
  have hv : ‖x.2‖ ≤ 1 := (le_max_right _ _).trans_eq hx
  have hn : ‖x.1‖ - 1 ≤ 1 := (le_max_left _ _).trans hu
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  exact ⟨by linarith, by linarith⟩

instance : CompactSpace Base := isCompact_iff_compactSpace.mp compact_base

def toCoordinates (x : OffDisk) : Base × Positive :=
  (⟨flow ((radius x.val)⁻¹) x.val, by
      rw [radius_flow (inv_nonneg.mpr (radius_nonneg x.val)), inv_mul_cancel₀ x.property.ne']⟩,
    ⟨radius x.val, x.property⟩)

def fromCoordinates (p : Base × Positive) : OffDisk :=
  ⟨flow p.2.val p.1.val, by
    rw [radius_flow p.2.property.le, p.1.property, mul_one]
    exact p.2.property⟩

theorem from_toCoordinates (x : OffDisk) : fromCoordinates (toCoordinates x) = x := by
  apply Subtype.ext
  change flow (radius x.val) (flow (radius x.val)⁻¹ x.val) = x.val
  rw [flow_flow x.property.le (inv_nonneg.mpr x.property.le), mul_inv_cancel₀ x.property.ne', flow_one]

theorem to_fromCoordinates (p : Base × Positive) : toCoordinates (fromCoordinates p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    change flow (radius (flow p.2.val p.1.val))⁻¹ (flow p.2.val p.1.val) = p.1.val
    rw [radius_flow p.2.property.le, p.1.property, mul_one,
      flow_flow (inv_nonneg.mpr p.2.property.le) p.2.property.le,
      inv_mul_cancel₀ p.2.property.ne', flow_one]
  · apply Subtype.ext
    change radius (flow p.2.val p.1.val) = p.2.val
    rw [radius_flow p.2.property.le, p.1.property, mul_one]

theorem continuous_toCoordinates : Continuous toCoordinates := by
  have hr : Continuous (fun x : OffDisk => radius x.val) := continuous_radius.comp continuous_subtype_val
  have hi : Continuous (fun x : OffDisk => (radius x.val)⁻¹) := hr.inv₀ (fun x => x.property.ne')
  have hm : Continuous (fun x : OffDisk => flow (radius x.val)⁻¹ x.val) :=
    continuous_flow.comp (hi.prodMk continuous_subtype_val)
  have hf : Continuous (fun x : OffDisk => (toCoordinates x).1) := by
    apply Continuous.subtype_mk
    exact hm
  have hs : Continuous (fun x : OffDisk => (toCoordinates x).2) := by
    apply Continuous.subtype_mk
    exact hr
  exact hf.prodMk hs

theorem continuous_fromCoordinates : Continuous fromCoordinates := by
  have ht : Continuous (fun p : Base × Positive => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hs : Continuous (fun p : Base × Positive => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hc := continuous_flow.comp (ht.prodMk hs)
  apply Continuous.subtype_mk
  exact hc

/-- Exact cone coordinates off the standard planar unit disk, over a compact base.
The radial flow consists of straight outward rays at the boundary and straight
normal rays over the interior. This is a round-model M3 ingredient only. -/
def roundConeHomeomorph : OffDisk ≃ₜ (Base × Positive) where
  toFun := toCoordinates
  invFun := fromCoordinates
  left_inv := from_toCoordinates
  right_inv := to_fromCoordinates
  continuous_toFun := continuous_toCoordinates
  continuous_invFun := continuous_fromCoordinates

end Poincare4D.IdealDesign.HoleRound
