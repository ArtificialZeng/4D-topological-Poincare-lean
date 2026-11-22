import B7WholeExteriorRay
import B7WholeExteriorOverlap
import B7ExteriorVanKampen

/-! Restrict the original root-spine roof deformation to the exact whole exterior. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped ContinuousMap
namespace Poincare4D.B7WholeExterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower Stage lowerSpine)
open Thm51Rows34 (upperPart)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Theorem42Actual B7Exterior
open B7Thinning (RootPositive)
open ActualPlumbingMappingCylinder (PositiveTime)
open ActualLowSpinePi1Proof (rayHomeo oneTime rayHomeo_one pushTime blockPush_ray)

variable {Q : LevelTree}

/-- A positive ray at height strictly below one misses every old child block. -/
theorem ray_misses_upper (p : RootPositive Q) (t : PositiveTime) (ht : (t : ℝ) < 1) :
    B7Roof.rootBlock Q (rayHomeo (B7Roof.sign Q) (p,t)).val ∉ upperPart Q 3 := by
  intro hu
  let q := rayHomeo (B7Roof.sign Q) (p,t)
  let b : RootPositive Q := ⟨q.val, B7Roof.root_overlap_positive q.val hu⟩
  have hq : q = rayHomeo (B7Roof.sign Q) (b,oneTime) :=
    Subtype.ext (rayHomeo_one (B7Roof.sign Q) b).symm
  have he : (t : ℝ) = 1 :=
    congrArg (fun v : RootPositive Q × PositiveTime => v.2.val)
      ((rayHomeo (B7Roof.sign Q)).injective hq)
  exact ht.ne he

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

local notation "D" => B7Roof.actualDeformation G pin

/-- Agreement at zero gives the actual ambient inclusion of the whole exterior. -/
theorem lowerSpine_subset : lowerSpine G.spines 0 ⊆ range (actualPlacement h41 G pin).I.into := by
  have h := (actualPlacement h41 G pin).agreement 0 (by decide)
  change (actualPlacement h41 G pin).I.into '' lowerSpine (B7GraftSource.theorem42Tower h41 G pin).spines 0 =
    lowerSpine G.spines 0 at h
  rw [← h]
  exact image_subset_range _ _

/-- At every time the literal roof push stays in the complement of the accepted placement. -/
theorem motion_avoids (u : unitInterval) (x : (actualPlacement h41 G pin).I.Outside) :
    ((D).motion (u, (actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin) x)).val ∈
      (range (actualPlacement h41 G pin).I.into)ᶜ := by
  let y : B7Roof.X G := (actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin) x
  let K := certifiedCollars Q
  change ((D).motion (u,y)).val ∉ range (actualPlacement h41 G pin).I.into
  by_cases hU : y.val ∈ upperPart Q 3
  · rw [(D).fixed u y (Or.inr hU)]
    exact x.property
  have hR : y.val ∈ range (B7Roof.rootBlock Q) :=
    (B7Roof.root_cover y.val).resolve_right hU
  let q := B7Roof.rootPre G pin y hR
  let v := (rayHomeo (B7Roof.sign Q)).symm q
  have hv : rayHomeo (B7Roof.sign Q) v = q := (rayHomeo (B7Roof.sign Q)).apply_symm_apply q
  have hy : y.val = B7Roof.rootBlock Q (rayHomeo (B7Roof.sign Q) (v.1,v.2)).val :=
    (B7Roof.rootPre_spec G pin y hR).symm.trans
      (congrArg (fun q' => B7Roof.rootBlock Q q'.val) hv.symm)
  have hstay : (thinningScale Q).scale v.1 < (v.2 : ℝ) := by
    apply lt_of_not_ge
    intro ht
    have h := (rootMap_rayHomeo_iff G pin K v.1 v.2).2 ht
    have h' : y.val ∈ range (rootMap G K) := hy.symm ▸ h
    exact x.property ((Set.ext_iff.mp (actualPlacement h41 G pin).whole_image y.val).2 (Or.inl h'))
  have hmono : (v.2 : ℝ) ≤ (pushTime u v.2 : ℝ) := by
    change (v.2 : ℝ) ≤ (v.2 : ℝ) + (u : ℝ) * (1 - (v.2 : ℝ))
    exact le_add_of_nonneg_right (mul_nonneg u.property.1 (sub_nonneg.mpr v.2.property.2))
  rw [(D).root_step u _ y hy, blockPush_ray]
  let z := B7Roof.rootBlock Q (rayHomeo (B7Roof.sign Q) (v.1,pushTime u v.2)).val
  change z ∉ range (actualPlacement h41 G pin).I.into
  have hz : z ∉ range (rootMap G K) :=
    fun h => (not_le_of_gt (hstay.trans_le hmono)) ((rootMap_rayHomeo_iff G pin K _ _).1 h)
  rw [(actualPlacement h41 G pin).whole_image]
  rintro (h | h)
  · exact hz h
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h
    exact hz (oldRoot_child_mem_rootMap h41 G pin K (mem_range_self _) ha)

/-- The actual roof with the entire accepted placement removed. -/
def restrictedRoof : Set (Stage Q 3) := B7Roof.roof Q ∩ (range (actualPlacement h41 G pin).I.into)ᶜ

/-- The original deformation, with its source and image restricted to the exact exterior. -/
def actualRestrictedDeformation :
    RetractionTrack (range (actualPlacement h41 G pin).I.into)ᶜ (restrictedRoof h41 G pin) where
  included := inter_subset_right
  track := ⟨fun z => ⟨((D).motion
      (z.1, (actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin) z.2)).val,
      motion_avoids h41 G pin z.1 z.2⟩,
    (continuous_subtype_val.comp ((D).motion.continuous.comp
      (continuous_fst.prodMk (((actualPlacement h41 G pin).I.outsideInclusion G.spines
        (lowerSpine_subset h41 G pin)).continuous.comp continuous_snd)))).subtype_mk _⟩
  start x := Subtype.ext (congrArg (fun y : B7Roof.X G => y.val)
    ((D).zero ((actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin) x)))
  finish x := ⟨(D).one_mem _, motion_avoids h41 G pin 1 x⟩
  fixed x hx u := Subtype.ext (congrArg (fun y : B7Roof.X G => y.val)
    ((D).fixed u ((actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin) x) hx.1))

/-- The inclusion of the restricted roof into the original roof. -/
def roofInclusion : C(↥(restrictedRoof h41 G pin), ↥(B7Roof.roof Q)) :=
  ⟨Set.inclusion inter_subset_left, continuous_subtype_val.subtype_mk _⟩

/-- The two homotopies commute pointwise with the original exterior inclusion. -/
theorem track_comparison (u : unitInterval) (x : (actualPlacement h41 G pin).I.Outside) :
    (actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin)
        ((actualRestrictedDeformation h41 G pin).track (u,x)) =
      (D).motion (u, (actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin) x) :=
  Subtype.ext rfl

/-- The inclusion square uses the original ambient and roof inclusions. -/
theorem inclusion_comparison :
    ((actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin)).comp
        (ContinuousMap.inclusion (actualRestrictedDeformation h41 G pin).included) =
      (D).inclusion.comp (roofInclusion h41 G pin) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- The retractions commute with the actual inclusion on the left and the roof inclusion on the right. -/
theorem retraction_comparison :
    (roofInclusion h41 G pin).comp (actualRestrictedDeformation h41 G pin).retraction =
      (D).retract.comp ((actualPlacement h41 G pin).I.outsideInclusion G.spines (lowerSpine_subset h41 G pin)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

end Poincare4D.B7WholeExterior
