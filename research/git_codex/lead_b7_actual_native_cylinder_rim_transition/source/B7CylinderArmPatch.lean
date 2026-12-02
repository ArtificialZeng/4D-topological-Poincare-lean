import B7CylinderArms
import B7CylinderPatch

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.B7CylinderRim

open GlobalSelfPlumbing (Ambient)
open ThreeStageSmoothAtlas (blockSrc)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead B7Thinning B7RetainedScale B7IdentityScale
open B7AngularRepair (Rooms)
open B7OuterCollar (CylinderCoords OuterRooms cylinderPoint)
open BlockSpineConstruction (localCoordinates localRun localRim)
open SSRimCharts (rimChart polar)
open DifferentialGeometry.Topology

variable {Q : LevelTree}

def armBase (u : FiniteKinkPlumbing.LocalPatches (RootSign Q)) (s : Bool) : Ambient :=
  armOrient s (localCoordinates (RootSign Q u.1) u.2 : Ambient)

theorem strict_arm_literal (u : FiniteKinkPlumbing.LocalPatches (RootSign Q))
    (s : Bool) (α : ℝ) (t : unitInterval)
    (hu : (localCoordinates (RootSign Q u.1) u.2 : Ambient) ∈ localRim)
    (ha : (armBase u s).2 = polar N α) (hw : N < ‖(armBase u s).1‖) :
    (localCoordinates (RootSign Q u.1) (localRun (RootSign Q) t u).2 : Ambient) =
      armOrient s (armForward ((α,(armBase u s).1),t.val)) := by
  cases s
  · exact local_flow_coordinates t u α hu ha hw
  · exact congrArg Prod.swap (local_flow_coordinates_swap t u α hu ha hw)

theorem strict_arm_room {v : CylinderCoords} {α₀ : ℝ}
    (ha : |v.1.1-α₀| < Real.pi) (ht : 0 < v.2) (ht' : v.2 < 1)
    (hw : N < ‖v.1.2‖) :
    v ∈ armRoom α₀ := by
  have hnorm : 0 < ‖v.1.2‖ := N_pos.trans hw
  have hf : 0 ≤ (1-v.2)*(2*(‖v.1.2‖-N)/‖v.1.2‖) :=
    mul_nonneg (sub_nonneg.mpr ht'.le)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hw.le)) hnorm.le)
  exact ⟨⟨ha,ht⟩,hnorm,ht'.trans (by norm_num),add_pos_of_pos_of_nonneg ht hf⟩

variable {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E)

/-- On an actual strict local branch, the old point and its patched
image both use the original signed disk chart and the same base point. -/
theorem paired_strict_arm_reads (G : GeometricTower Q 3) (pin : BlockPin G)
    (τ α₀ α : ℝ) (b : baseWindow A τ) (t : unitInterval) (ht : 0 < t.val) (ht' : t.val < 1)
    (u : FiniteKinkPlumbing.LocalPatches (RootSign Q)) (s : Bool)
    (hu : (pointOf A τ b).val = FiniteKinkPlumbing.localsInclusion (RootSign Q) u)
    (hr : (localCoordinates (RootSign Q u.1) u.2 : Ambient) ∈ localRim)
    (ha : (armBase u s).2 = polar N α) (hw : N < ‖(armBase u s).1‖) (hangle : |α-α₀| < Real.pi)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : nativePoint A G τ (b,t) ∈ (rimChart (collar Q k) τ 0).source)
    (hy : nativePoint A G τ (b,constTime c hc.le hc'.le t) ∈ (rimChart (collar Q k) τ 0).source) :
    let x := cylinderPoint G (pointOf A τ b) t
    let v : CylinderCoords := ((α,(armBase u s).1),t.val)
    let f := toRim (some (u.1,s)) k τ 0 (armCarrierForward (u.1,s))
    let g := fromRim (some (u.1,s)) k τ 0 (armCarrierInverse (u.1,s) α₀)
    f v = ((rimChart (collar Q k) τ 0) (rootIn Q x)).val ∧
    f (rescale c v) = ((rimChart (collar Q k) τ 0) (rootMap A hc hc' G x)).val ∧
    LocalRead f g v ∧ LocalRead f g (rescale c v) := by
  let v : CylinderCoords := ((α,(armBase u s).1),t.val)
  let t' := constTime c hc.le hc'.le t
  have hct : t'.val < 1 := (mul_le_of_le_one_right hc.le t.property.2).trans_lt hc'
  obtain ⟨hs,e⟩ := strict_arm_stage_read G pin (pointOf A τ b) t ht' u s hu α
    (strict_arm_literal u s α t hr ha hw)
  obtain ⟨hs',e'⟩ := strict_arm_stage_read G pin (pointOf A τ b) t' hct u s hu α
    (strict_arm_literal u s α t' hr ha hw)
  change nativePoint A G τ (b,t) = carrierPoint (some (u.1,s))
    ⟨armCarrierForward (u.1,s) v,hs⟩ at e
  change nativePoint A G τ (b,t') = carrierPoint (some (u.1,s))
    ⟨armCarrierForward (u.1,s) (rescale c v),hs'⟩ at e'
  refine ⟨?_,?_,?_,?_⟩
  · exact (toRim_read (some (u.1,s)) k τ 0 _ v hs).trans
      (congrArg (fun z => ((rimChart (collar Q k) τ 0) z).val) e.symm)
  · rw [native_formula,e']
    exact toRim_read (some (u.1,s)) k τ 0 _ (rescale c v) hs'
  · exact arm_transition (u.1,s) k τ 0 α₀ v
      (strict_arm_room hangle ht ht' hw) hs (e ▸ hx)
  · exact arm_transition (u.1,s) k τ 0 α₀ (rescale c v)
      (strict_arm_room hangle (mul_pos hc ht) hct hw) hs' (e' ▸ hy)

end Poincare4D.B7CylinderRim
