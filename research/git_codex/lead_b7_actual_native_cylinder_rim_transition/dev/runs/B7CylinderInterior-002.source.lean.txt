import B7CylinderSupport
import B7CylinderCompare

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open InteriorHalfSpace (E4)
open GlobalSelfPlumbing (Ambient)
open ThreeStageSmoothAtlas (blockSrc blockInterior blockFamily blockMap)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower physicalBoundary)
open PlacementContract (negativeFace positiveFace)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open BlockSpineConstruction (positive_eq_model localCoordinates localRun outsideRun negative_outside)
open SSRimCharts (rimChart polar)
open DifferentialGeometry.Topology

variable {Q : LevelTree}

/-- Even at a tie, a point with time strictly below the free end and
base away from the negative mark is in the actual original block interior. -/
theorem pinned_cylinder_interior (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (hn : p.val ∉ negativeFace (RootSign Q))
    (t : unitInterval) (ht : t.val < 1) :
    cylinderPoint G p t ∈ blockInterior (RootSign Q) := by
  have hp : p.val ∈ positiveFace (RootSign Q) := p.property
  rw [positive_eq_model] at hp
  rcases hp with ⟨u,hu,he⟩ | ⟨o,ho,he⟩
  · have hf := local_flow G pin p t u he.symm
    rw [hf]
    let v := localRun (RootSign Q) t u
    have hh := pinned_height G pin p t
    rw [hf,local_height_read] at hh
    change min ‖(localCoordinates (RootSign Q v.1) v.2 : Ambient).1‖
      ‖(localCoordinates (RootSign Q v.1) v.2 : Ambient).2‖ / N = t.val at hh
    have hmin := (div_lt_iff₀ N_pos).mp (hh.trans_lt ht)
    apply (ThreeStageSmoothAtlas.localInclusion_interior_iff (RootSign Q) v.1 v.2).mpr
    change ‖(localCoordinates (RootSign Q v.1) v.2 : Ambient).1‖ < N ∨
      ‖(localCoordinates (RootSign Q v.1) v.2 : Ambient).2‖ < N
    rw [one_mul] at hmin
    exact min_lt_iff.mp hmin
  · rw [outside_flow G pin p t o he.symm]
    apply (ThreeStageSmoothAtlas.outsideInclusion_interior_iff (RootSign Q) (outsideRun t o)).mpr
    constructor
    · have hb := mem_closedBall_zero_iff.mp o.1.property.1
      have hne : ‖(o.1 : ℂ)‖ ≠ FiniteKinkPorts.outerRadius (Kinks Q) :=
        fun h => hn (he ▸ (negative_outside (RootSign Q) o).mpr h)
      exact lt_of_le_of_ne hb hne
    · change ‖t.val • (o.2 : ℂ)‖ < N
      change ‖(o.2 : ℂ)‖ = N at ho
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,ho]
      exact mul_lt_of_lt_one_left N_pos ht

theorem exists_actual_carrier (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : RootPositive Q) (hn : p.val ∉ negativeFace (RootSign Q))
    (t : unitInterval) (ht : t.val < 1) :
    ∃ (i : CarrierLabel Q) (q : blockSrc i), rootIn Q (cylinderPoint G p t) = carrierPoint i q := by
  obtain ⟨i,q,hq⟩ := (blockFamily (RootSign Q)).cover
    ⟨cylinderPoint G p t,pinned_cylinder_interior G pin p hn t ht⟩
  exact ⟨i,q,(congrArg (fun z : blockInterior (RootSign Q) => rootIn Q z.val) hq).symm⟩

variable {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q}
  {E : Extension Q k} (A : Band W k E)

/-- Every strictly interior-time point of the actual patch and its
constant-scale image has genuine original carrier membership. -/
theorem actual_patch_carriers (G : GeometricTower Q 3) (pin : BlockPin G)
    (τ : ℝ) (b : baseWindow A τ) (t : unitInterval) (ht : t.val < 1)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    (∃ i : CarrierLabel Q, nativePoint A G τ (b,t) ∈ (rootCarrierChart i).source) ∧
    (∃ i : CarrierLabel Q, rootMap A hc hc' G (cylinderPoint G (pointOf A τ b) t) ∈
      (rootCarrierChart i).source) := by
  let p := pointOf A τ b
  have hneg : p.val ∉ negativeFace (RootSign Q) :=
    avoids_negative E.rooms k (point_mem E.rooms k _)
  have ht' : (constTime c hc.le hc'.le t).val < 1 := by
    change c*t.val < 1
    exact (mul_le_of_le_one_right hc.le t.property.2).trans_lt hc'
  obtain ⟨i,q,hi⟩ := exists_actual_carrier G pin p hneg t ht
  obtain ⟨j,r,hj⟩ := exists_actual_carrier G pin p hneg _ ht'
  refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
  · change rootIn Q (cylinderPoint G p t) ∈ _
    rw [hi]
    exact carrier_chart_source i q
  · rw [native_formula]
    change rootIn Q (cylinderPoint G p (constTime c hc.le hc'.le t)) ∈ _
    rw [hj]
    exact carrier_chart_source j r

theorem actual_patch_rim_heights_pos (G : GeometricTower Q 3) (pin : BlockPin G)
    (τ : ℝ) (b : baseWindow A τ) (t : unitInterval) (ht : t.val < 1)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source)
    (hy : nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source) :
    0 < ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,t))).val 0 ∧
    0 < ((rimChart (collar Q k) τ 0) (nativePoint A G τ (b,constTime c hc.le hc'.le t))).val 0 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := actual_patch_carriers A G pin τ b t ht hc hc'
  rw [native_formula] at hj
  exact ⟨rim_pos_of_carrier hi hx,rim_pos_of_carrier hj hy⟩

end Poincare4D.B7CylinderRim
