import B7AnnularRooms
import B7AnnularRootPaths
import B7SharedAnnularLongitude
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Roof (positiveFace)
open B7WholeExterior (positiveExterior positiveExterior_eq negativeCorner)
open B7RestrictedRoof (radii coverInput outside)
open B7AnnularAccess (openTube closedTube cornerFree)
open B7RoofCover (seam seam_delta_pos patchStageCoordinates patchStageCoordinates_eq)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (a : PortIndex Q 0)
local notation "D" => radii h41 G pin
local notation "δ" => (seam Q a).val.delta

abbrev portTube : Set (Stage Q 3) := openTube G pin a δ
abbrev exteriorTube : Set (Stage Q 3) := positiveExterior Q ∩ portTube G pin a

abbrev PortDisk := ball (0 : ℂ) δ
abbrev PortAnnulus := {z : ℂ | δ / 2 < ‖z‖ ∧ ‖z‖ < δ}

include h41 in
theorem portTube_safe : portTube G pin a ⊆ cornerFree Q :=
  (B7AnnularAccess.openTube_subset_closed G pin a δ).trans
    (B7AnnularAccess.closedTube_safe_corner h41 G pin a le_rfl)

theorem portTube_relOpen :
    IsOpen (Subtype.val ⁻¹' portTube G pin a : Set ↥(positiveFace Q)) := by
  obtain ⟨V,hV,he⟩ := B7AnnularAccess.openTube_trace G pin a (r := δ) le_rfl
  have e : (Subtype.val ⁻¹' portTube G pin a : Set ↥(positiveFace Q)) = Subtype.val ⁻¹' V := by
    ext x
    exact ⟨fun h => ((Set.ext_iff.mp he x.val).1 ⟨h,x.property⟩).1,
      fun h => ((Set.ext_iff.mp he x.val).2 ⟨h,x.property⟩).1⟩
  rw [e]
  exact hV.preimage continuous_subtype_val

include h41 in
theorem portTube_pairwise :
    Pairwise (fun a b : PortIndex Q 0 => Disjoint (portTube G pin a) (portTube G pin b)) := by
  intro a b hab
  exact (B7AnnularAccess.closedTube_disjoint h41 G pin (fun z => (seam Q z).val.delta)
    (fun _ => le_rfl) hab).mono (B7AnnularAccess.openTube_subset_closed G pin a _)
    (B7AnnularAccess.openTube_subset_closed G pin b _)

private def tubePos : C(loopCircle × ↥(PortDisk a), B7RoofCover.PatchSpace D a) :=
  ⟨fun p => patchStageCoordinates D a (p.1,
    ⟨p.2.val,mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp p.2.property).le.trans ((D).delta_lt a).le)⟩),
   (patchStageCoordinates D a).continuous.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩

private theorem tubePos_coords (r : ℝ) (z : PortDisk a) :
    (tubePos h41 G pin a ((r : loopCircle),z)).val =
      B7Parent.zeroRead ((coverInput G pin).collar a) (r,z.val) :=
  patchStageCoordinates_eq D a r _

private theorem tubePos_mem (p : loopCircle × ↥(PortDisk a)) :
    (tubePos h41 G pin a p).val ∈ portTube G pin a := by
  obtain ⟨θ,z⟩ := p
  have hs : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨r,rfl⟩ := hs θ
  rw [tubePos_coords]
  exact ⟨(r,z.val),mem_ball_zero_iff.mp z.property,rfl⟩

def tubeChart : loopCircle × ↥(PortDisk a) ≃ₜ ↥(portTube G pin a) := by
  let f : C(loopCircle × ↥(PortDisk a),↥(portTube G pin a)) :=
    ⟨fun p => ⟨(tubePos h41 G pin a p).val,tubePos_mem h41 G pin a p⟩,
      (continuous_subtype_val.comp (tubePos h41 G pin a).continuous).subtype_mk _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : tubePos h41 G pin a x = tubePos h41 G pin a y :=
        Subtype.ext (congrArg (fun q : ↥(portTube G pin a) => q.val) h)
      have he := (patchStageCoordinates D a).injective e
      exact Prod.ext (congrArg (fun z : B7RoofCover.PatchParams D a => z.1) he)
        (Subtype.ext (congrArg (fun z : B7RoofCover.PatchParams D a => z.2.val) he))
    · rintro ⟨w,⟨⟨r,z⟩,hz,rfl⟩⟩
      exact ⟨((r : loopCircle),⟨z,mem_ball_zero_iff.mpr hz⟩),Subtype.ext (tubePos_coords h41 G pin a r _)⟩
  refine { Equiv.ofBijective f hf with continuous_toFun := f.continuous, continuous_invFun := ?_ }
  let g : C(↥(portTube G pin a), B7RoofCover.PatchSpace D a) := ContinuousMap.inclusion
    ((B7AnnularAccess.openTube_subset_closed G pin a δ).trans
      (B7AnnularAccess.closedTube_mono G pin a ((D).delta_lt a).le))
  let F := Equiv.ofBijective f hf
  let d := (patchStageCoordinates D a).symm
  have he (x : ↥(portTube G pin a)) :
      ((F.symm x).1,(F.symm x).2.val) = ((d (g x)).1,(d (g x)).2.val) := by
    obtain ⟨u,rfl⟩ := F.surjective x
    rw [Equiv.symm_apply_apply]
    have h : g (F u) = tubePos h41 G pin a u := Subtype.ext rfl
    rw [h]
    change _ = (((patchStageCoordinates D a).symm (patchStageCoordinates D a _)).1,
      ((patchStageCoordinates D a).symm (patchStageCoordinates D a _)).2.val)
    rw [Homeomorph.symm_apply_apply]
  apply Continuous.prodMk
  · change Continuous (fun x => (F.symm x).1)
    have h₁ : (fun x => (F.symm x).1) = fun x => (d (g x)).1 := funext (fun x => congrArg Prod.fst (he x))
    rw [h₁]
    exact continuous_fst.comp (d.continuous.comp g.continuous)
  · change Continuous (fun x => (F.symm x).2)
    apply Continuous.subtype_mk
    have h₂ : (fun x => (F.symm x).2.val) = fun x => (d (g x)).2.val := funext (fun x => congrArg Prod.snd (he x))
    rw [h₂]
    exact continuous_subtype_val.comp (continuous_snd.comp (d.continuous.comp g.continuous))

theorem tubeChart_coords (r : ℝ) (z : PortDisk a) :
    (tubeChart h41 G pin a ((r : loopCircle),z)).val =
      B7Parent.zeroRead ((coverInput G pin).collar a) (r,z.val) :=
  tubePos_coords h41 G pin a r z

theorem tubeChart_exterior (u : loopCircle × ↥(PortDisk a)) :
    (tubeChart h41 G pin a u).val ∈ positiveExterior Q ↔ δ / 2 < ‖u.2.val‖ := by
  obtain ⟨θ,z⟩ := u
  have hs : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨r,rfl⟩ := hs θ
  have hf := (portTube_safe h41 G pin a (tubeChart h41 G pin a ((r : loopCircle),z)).property).1
  rw [positiveExterior_eq h41 G pin]
  refine (and_iff_right hf).trans ?_
  rw [tubeChart_coords]
  change B7Parent.zeroRead ((coverInput G pin).collar a) (r,z.val) ∈ outside h41 G pin ↔ _
  rw [show δ / 2 = (1 / 2 : ℝ) * δ by ring]
  exact B7RestrictedRoof.zero_torus_outside_iff h41 G pin a r (mem_ball_zero_iff.mp z.property).le

/-- The actual overlap with the surviving face, in phase and literal normal coordinates. -/
def exteriorTubeChart : loopCircle × ↥(PortAnnulus a) ≃ₜ ↥(exteriorTube G pin a) := by
  let f : loopCircle × ↥(PortAnnulus a) ≃ₜ
      {u : loopCircle × ↥(PortDisk a) | δ / 2 < ‖u.2.val‖} :=
    { toFun := fun u => ⟨(u.1,⟨u.2.val,mem_ball_zero_iff.mpr u.2.property.2⟩),u.2.property.1⟩
      invFun := fun u => (u.val.1,⟨u.val.2.val, u.property,mem_ball_zero_iff.mp u.val.2.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }
  let g : {u : loopCircle × ↥(PortDisk a) | δ / 2 < ‖u.2.val‖} ≃ₜ
      {q : ↥(portTube G pin a) | q.val ∈ positiveExterior Q} :=
    (tubeChart h41 G pin a).subtype (fun u => (tubeChart_exterior h41 G pin a u).symm)
  let k : {q : ↥(portTube G pin a) | q.val ∈ positiveExterior Q} ≃ₜ ↥(exteriorTube G pin a) :=
    { toFun := fun q => ⟨q.val.val,q.property,q.val.property⟩
      invFun := fun q => ⟨⟨q.val,q.property.2⟩,q.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact (f.trans g).trans k

theorem exteriorTubeChart_coords (r : ℝ) (z : PortAnnulus a) :
    (exteriorTubeChart h41 G pin a ((r : loopCircle),z)).val =
      B7Parent.zeroRead ((coverInput G pin).collar a) (r,z.val) :=
  tubeChart_coords h41 G pin a r ⟨z.val,mem_ball_zero_iff.mpr z.property.2⟩

end Poincare4D.B7InitialPrincipal
