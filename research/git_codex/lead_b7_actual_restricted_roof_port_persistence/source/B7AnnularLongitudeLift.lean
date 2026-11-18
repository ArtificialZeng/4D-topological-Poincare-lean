import B7RestrictedPortMarked
import B7OldOverlapLongitude

/-! The exact phase lift into the surviving annulus and its radial comparison in the old overlap. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open DifferentialGeometry.Topology (loopCircle)
open B7RestrictedRoof
open B7RoofCover (seam seam_delta_pos patchStageCoordinates patchStageCoordinates_eq
  torus includeTorusInStepOverlap stepLongitudeSection stepLongitudeSection_zero)
open B7Parent (NormalDisk zeroRead)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
local notation "D" => radii h41 G pin
local notation "Cₐ" => (coverInput G pin).collar a
local notation "δ" => (seam Q a).val.delta
local notation "zₐ" => (((3 / 4 : ℝ) * δ : ℝ) : ℂ)
local notation "c" => overlapAnchor h41 G pin F a
local notation "c₀" => oldOverlapAnchor h41 G pin F a

include G pin in
private theorem annularRadius :
    (1 / 2 : ℝ) * δ < ‖zₐ‖ ∧ ‖zₐ‖ ≤ δ := by
  have hδ : 0 < δ := seam_delta_pos (coverInput G pin) a
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  constructor <;> linarith

private def annularDisk : NormalDisk ((D).R a) :=
  ⟨zₐ, mem_closedBall_zero_iff.mpr ((annularRadius G pin a).2.trans ((D).delta_lt a).le)⟩

private theorem annularSection_mem (θ : loopCircle) :
    (patchStageCoordinates D a (θ, annularDisk h41 G pin a)).val ∈ annulus h41 G pin a := by
  have hsurj : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨r, rfl⟩ := hsurj θ
  rw [patchStageCoordinates_eq, annulus_coords]
  exact ⟨(r,zₐ), annularRadius G pin a, rfl⟩

def annularLongitudeSection : C(loopCircle, ↥(annulus h41 G pin a)) :=
  ⟨fun θ => ⟨(patchStageCoordinates D a (θ, annularDisk h41 G pin a)).val,
      annularSection_mem h41 G pin a θ⟩,
    (continuous_subtype_val.comp ((patchStageCoordinates D a).continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩

theorem annularLongitudeSection_coords (r : ℝ) :
    (annularLongitudeSection h41 G pin a (r : loopCircle)).val = zeroRead Cₐ (r,zₐ) :=
  patchStageCoordinates_eq D a r (annularDisk h41 G pin a)

theorem annularLongitudeSection_zero :
    annularLongitudeSection h41 G pin a 0 = annularAnchor h41 G pin a :=
  Subtype.ext (annularLongitudeSection_coords h41 G pin a 0)

def overlapLongitudeSection :
    C(loopCircle, ↥(stepLeft h41 G pin F a ∩ stepRight h41 G pin F a)) :=
  (markedIntoOverlap h41 G pin F a).comp (annularLongitudeSection h41 G pin a)

theorem overlapLongitudeSection_zero :
    overlapLongitudeSection h41 G pin F a 0 = c := by
  change markedIntoOverlap h41 G pin F a (annularLongitudeSection h41 G pin a 0) = c
  rw [annularLongitudeSection_zero]
  rfl

private def oldLongitudeTrack :
    C(I × loopCircle, ↥(B7Roof.roof Q)) :=
  (B7AnnularAccess.oldRadialTrack G pin h41 a).comp
    ⟨fun p => (p.1,annularLongitudeSection h41 G pin a p.2),
      continuous_fst.prodMk ((annularLongitudeSection h41 G pin a).continuous.comp continuous_snd)⟩

private theorem oldLongitudeTrack_coords (u : I) (r : ℝ) :
    (oldLongitudeTrack h41 G pin a (u,(r : loopCircle))).val =
      zeroRead Cₐ (r,(1-u.val) • zₐ) :=
  B7AnnularAccess.oldRadialTrack_coords G pin h41 a u r
    (annularDisk h41 G pin a) (annularSection_mem h41 G pin a (r : loopCircle))

private theorem oldLongitudeTrack_mem (p : I × loopCircle) :
    (oldLongitudeTrack h41 G pin a p).val ∈ torus Q a := by
  obtain ⟨u, θ⟩ := p
  have hsurj : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨r, rfl⟩ := hsurj θ
  rw [oldLongitudeTrack_coords]
  change _ ∈ SmoothStageLead.closedSeam Q 3 (seam Q a).val
  rw [← B7Parent.closedImage_delta Cₐ]
  refine ⟨(r,(1-u.val) • zₐ), ?_, rfl⟩
  change ‖(1-u.val) • zₐ‖ ≤ δ
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr u.property.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ u.property.1)).trans
    (annularRadius G pin a).2

private theorem zeroRead_longitude (r : ℝ) :
    zeroRead Cₐ (r,0) = (B7RoofCover.longitudeTorusSection a (r : loopCircle)).val := by
  have hδ : 0 < δ := seam_delta_pos (coverInput G pin) a
  have hq := B7Parent.zeroCoord_mem_model Cₐ (t := r) (z := (0 : ℂ))
    (by rw [norm_zero]; exact _root_.add_pos hδ (Cₐ).ε_pos)
  obtain ⟨p,hphase,hnormal,he⟩ := (Cₐ).seam ((r : ℂ),0) hq (Complex.ofReal_im r)
    (by simpa only [norm_zero] using hδ.le)
  have hp : p = B7RoofCover.parentLongitudeParameter a (r : loopCircle) := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simpa [B7RoofCover.parentLongitudeParameter] using hphase
    · simpa [B7RoofCover.parentLongitudeParameter, GlobalPlumbingCore.normalZero] using hnormal
  change zeroRead Cₐ (r,0) = (seam Q a).val.childMark
    (B7RoofCover.parentLongitudeParameter a (r : loopCircle))
  exact he.trans (congrArg (seam Q a).val.childMark hp)

/-- The old radial slide is the basepoint track of the phase-preserving homotopy. -/
def overlapLongitudeHomotopy :
    ((toOldOverlap h41 G pin F a).comp (overlapLongitudeSection h41 G pin F a)).Homotopy
      (stepLongitudeSection D F a) where
  toFun p := includeTorusInStepOverlap D F a
    ⟨(oldLongitudeTrack h41 G pin a p).val, oldLongitudeTrack_mem h41 G pin a p⟩
  continuous_toFun := (includeTorusInStepOverlap D F a).continuous.comp
    ((continuous_subtype_val.comp (oldLongitudeTrack h41 G pin a).continuous).subtype_mk _)
  map_zero_left θ := by
    apply Subtype.ext
    apply Subtype.ext
    exact B7AnnularAccess.oldRadialTrack_zero G pin h41 a (annularLongitudeSection h41 G pin a θ)
  map_one_left θ := by
    have hsurj : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
    obtain ⟨r, rfl⟩ := hsurj θ
    apply Subtype.ext
    apply Subtype.ext
    change (oldLongitudeTrack h41 G pin a (1,(r : loopCircle))).val =
      (B7RoofCover.longitudeTorusSection a (r : loopCircle)).val
    rw [oldLongitudeTrack_coords]
    simpa using zeroRead_longitude G pin a r

theorem overlapLongitudeHomotopy_base (u : I) :
    overlapLongitudeHomotopy h41 G pin F a (u,0) = overlapSlide h41 G pin F a u := by
  apply Subtype.ext
  apply Subtype.ext
  change (B7AnnularAccess.oldRadialTrack G pin h41 a
    (u,annularLongitudeSection h41 G pin a 0)).val =
    (B7AnnularAccess.oldRadialTrack G pin h41 a (u,annularAnchor h41 G pin a)).val
  rw [annularLongitudeSection_zero]

private theorem map_homotopy_along_track {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) {x : X} {y z : Y}
    (hf : f x = y) (hg : g x = z) (p : Path y z) (hp : ∀ t, p t = H (t,x))
    (v : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.mapOfEq f hf v) =
      FundamentalGroup.mapOfEq g hg v := by
  subst y
  subst z
  rw [mapOfEq_same, mapOfEq_same]
  have he : p = H.evalAt x := Path.ext (funext hp)
  subst p
  let j : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk (g x) :=
    (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk (H.evalAt x))
  have hn := (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality v.asHom
  change (FundamentalGroupoid.map f).map v.asHom ≫ j.hom =
    j.hom ≫ (FundamentalGroupoid.map g).map v.asHom at hn
  apply End.ext
  change j.inv ≫ (FundamentalGroupoid.map f).map v.asHom ≫ j.hom =
    (FundamentalGroupoid.map g).map v.asHom
  rw [hn]
  simp

/-- The lifted longitude compares to the actual old longitude at its old joint. -/
theorem compareOverlap_longitude (v : FundamentalGroup loopCircle 0) :
    compareOverlap h41 G pin F a
      (FundamentalGroup.mapOfEq (overlapLongitudeSection h41 G pin F a)
        (overlapLongitudeSection_zero h41 G pin F a) v) =
    FundamentalGroup.mapOfEq (stepLongitudeSection D F a)
      (stepLongitudeSection_zero D F a) v := by
  have hf := overlapLongitudeSection_zero h41 G pin F a
  have H := map_homotopy_along_track (overlapLongitudeHomotopy h41 G pin F a)
    ((congrArg (toOldOverlap h41 G pin F a) hf).trans rfl) (stepLongitudeSection_zero D F a)
    (overlapSlide h41 G pin F a) (fun t => (overlapLongitudeHomotopy_base h41 G pin F a t).symm) v
  rw [B7RoofCover.fundamentalGroup_mapOfEq_comp (overlapLongitudeSection h41 G pin F a)
    (toOldOverlap h41 G pin F a) hf rfl, MonoidHom.comp_apply, mapOfEq_same] at H
  exact H

theorem compareOverlap_surjective (ha : a ∉ F) :
    Function.Surjective (compareOverlap h41 G pin F a) := by
  intro y
  obtain ⟨v, hv⟩ := B7RoofCover.oldOverlap_longitude_surjective D F a ha y
  exact ⟨FundamentalGroup.mapOfEq (overlapLongitudeSection h41 G pin F a)
    (overlapLongitudeSection_zero h41 G pin F a) v,
    (compareOverlap_longitude h41 G pin F a v).trans hv⟩

end Poincare4D.B7RestrictedPort
