import B7RestrictedRoofCover

/-! The original phase-preserving motions preserve the smaller exterior domains. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open B7RoofCover (seam torus depthMotion depthMotion_coords depthMotion_strict depthMotion_one
  radialMotion radialMotion_coords radialMotion_open radialMotion_one
  clampNormal clampScale clampNormal_fixed seam_delta_pos stripCoordinates stripCoordinates_eq
  patchStageCoordinates patchStageCoordinates_eq StripSpace PatchSpace)
open B7Parent (zeroRead closedImage)
open SmoothStageLead.SeamCompression (strip scale)
open Row4Design (theorem41Strong)
open B7Theorem42Actual (half half_lt_one)
open DifferentialGeometry.Topology (loopCircle)

private theorem threshold_mono {h lam δ : ℝ} (hh : 0 < h) (hl : lam ≤ 1) (hδ : 0 ≤ δ)
    {u v : ℝ} (huv : u ≤ v) : scale h lam u * δ ≤ scale h lam v * δ := by
  apply mul_le_mul_of_nonneg_right _ hδ
  unfold scale
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr hl)) hh.le)

private theorem radial_norm_ge {δ : ℝ} (hδ : 0 < δ) (u : I) {z : ℂ} (hz : δ ≤ ‖z‖) :
    δ ≤ ‖clampNormal δ u z‖ := by
  have hr : 0 < ‖z‖ := hδ.trans_le hz
  have hp : 0 ≤ 1 - u.val + u.val * (δ / ‖z‖) :=
    add_nonneg (sub_nonneg.mpr u.property.2) (mul_nonneg u.property.1 (div_nonneg hδ.le hr.le))
  rw [clampNormal, norm_smul, clampScale, max_eq_right hz, Real.norm_of_nonneg hp,
    add_mul, mul_assoc u.val, div_mul_cancel₀ _ hr.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr hz)]

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "E" => outside h41 G pin

/-- The literal depth motion decreases the canonical normal threshold while keeping the normal fixed. -/
theorem depth_preserves_shell (a : PortIndex Q 0) (u : I) (x : StripSpace D a)
    (hx : x.val ∈ shellStrip h41 G pin a) :
    depthMotion D a (u,x) ∈ shellStrip h41 G pin a := by
  refine ⟨depthMotion_strict D a u x hx.1,?_⟩
  obtain ⟨⟨θ,v,z⟩,rfl⟩ := (stripCoordinates D a).surjective x
  obtain ⟨r,hr⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
    (s := AddSubgroup.zmultiples (1 : ℝ))) θ
  change (r : loopCircle) = θ at hr
  subst θ
  let d := (1-u.val)*v.val
  have h₀ : 0 ≤ d := mul_nonneg (sub_nonneg.mpr u.property.2) v.property.1
  have hd : d ≤ v.val :=
    mul_le_of_le_one_left v.property.1 (by linarith [u.property.1])
  have hn := mem_closedBall_zero_iff.mp z.property
  have hv : (⟨r,v.val⟩,z.val) ∈ strip (seam Q a).val.delta ((D).h a) :=
    ⟨v.property.1,v.property.2,hn⟩
  have hw : (⟨r,d⟩,z.val) ∈ strip (seam Q a).val.delta ((D).h a) :=
    ⟨h₀,hd.trans v.property.2,hn⟩
  have hc := hx.2
  rw [stripCoordinates_eq] at hc
  have ht := lt_of_not_ge (fun ht => hc ((canonical_gamma_iff h41 G pin a hv).2 ht))
  rw [depthMotion_coords]
  intro he
  have he' := (canonical_gamma_iff h41 G pin a hw).1 he
  exact (not_le_of_gt (lt_of_le_of_lt (threshold_mono ((D).h_pos a) (half_lt_one Q a).le
    (seam_delta_pos (coverInput G pin) a).le hd) ht)) he'

/-- At the old time-one endpoint a strip point lies in the exterior exactly above the half-radius.
This also gives the obstruction to extending the depth motion to a larger strip domain. -/
theorem depth_endpoint_outside_iff (a : PortIndex Q 0) (r : ℝ)
    (v : B7RoofCover.Height ((D).h a)) (z : B7Parent.NormalDisk (seam Q a).val.delta) :
    depthMotion D a (1,stripCoordinates D a ((r : loopCircle),v,z)) ∈ E ↔
      (1 / 2 : ℝ) * (seam Q a).val.delta < ‖z.val‖ := by
  rw [depthMotion_coords]
  have he : (⟨r,(1 - (1 : I).val)*v.val⟩ : ℂ) = (r : ℂ) := by
    apply Complex.ext
    · simp
    · simp
  rw [he]
  exact zero_torus_outside_iff h41 G pin a r (mem_closedBall_zero_iff.mp z.property)

theorem depth_preserves_exterior (a : PortIndex Q 0) (u : I) (x : StripSpace D a)
    (hx : x.val ∈ shellStrip h41 G pin a) :
    depthMotion D a (u,x) ∈ E :=
  (shellStrip_subset_principal h41 G pin a (depth_preserves_shell h41 G pin a u x hx)).1.2

/-- The radial motion keeps the old torus pointwise fixed and moves the outer patch only as far as
the old rim. No new image point or negative-corner point is encountered. -/
theorem radial_preserves_exterior (a : PortIndex Q 0) (u : I) (x : PatchSpace D a)
    (hx : x.val ∈ E) :
    radialMotion D a (u,x) ∈ E := by
  obtain ⟨⟨θ,z⟩,rfl⟩ := (patchStageCoordinates D a).surjective x
  obtain ⟨r,hr⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
    (s := AddSubgroup.zmultiples (1 : ℝ))) θ
  change (r : loopCircle) = θ at hr
  subst θ
  have hz := mem_closedBall_zero_iff.mp z.property
  have hδ := seam_delta_pos (coverInput G pin) a
  rw [patchStageCoordinates_eq] at hx
  have hn := (zero_patch_outside_iff h41 G pin a r hz).1 hx
  rw [radialMotion_coords]
  apply (zero_patch_outside_iff h41 G pin a r
    ((B7RoofCover.clampNormal_norm_le hδ u _).trans hz)).2
  by_cases ht : ‖z.val‖ ≤ (seam Q a).val.delta
  · rwa [clampNormal_fixed hδ u ht]
  · exact (by linarith : (1 / 2 : ℝ) * (seam Q a).val.delta < (seam Q a).val.delta).trans_le
      (radial_norm_ge hδ u (le_of_not_ge ht))

theorem radial_preserves_patch (a : PortIndex Q 0) (u : I) (x : PatchSpace D a)
    (hx : x.val ∈ patchOpen h41 G pin a) :
    radialMotion D a (u,x) ∈ patchOpen h41 G pin a :=
  ⟨radialMotion_open D a u x hx.1,radial_preserves_exterior h41 G pin a u x hx.2⟩

theorem depth_reaches_annulus (a : PortIndex Q 0) (x : StripSpace D a)
    (hx : x.val ∈ shellStrip h41 G pin a) :
    depthMotion D a (1,x) ∈ annulus h41 G pin a :=
  ⟨depthMotion_one D a x,depth_preserves_exterior h41 G pin a 1 x hx⟩

theorem radial_reaches_annulus (a : PortIndex Q 0) (x : PatchSpace D a) (hx : x.val ∈ E) :
    radialMotion D a (1,x) ∈ annulus h41 G pin a :=
  ⟨radialMotion_one D a x,radial_preserves_exterior h41 G pin a 1 x hx⟩

end Poincare4D.B7RestrictedRoof
