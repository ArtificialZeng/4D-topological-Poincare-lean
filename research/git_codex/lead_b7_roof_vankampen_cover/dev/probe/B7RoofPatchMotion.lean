import B7RoofCoverGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage)
open SmoothStageLead
open B7Parent
open DifferentialGeometry.Topology (loopCircle)

def clampScale (δ : ℝ) (u : I) (z : ℂ) : ℝ :=
  1-u.val + u.val*(δ / max δ ‖z‖)

def clampNormal (δ : ℝ) (u : I) (z : ℂ) : ℂ := clampScale δ u z • z

theorem clampNormal_zero (δ : ℝ) (z : ℂ) : clampNormal δ 0 z = z := by
  simp [clampNormal, clampScale]

theorem clampNormal_fixed {δ : ℝ} (hδ : 0 < δ) (u : I) {z : ℂ} (hz : ‖z‖ ≤ δ) :
    clampNormal δ u z = z := by
  have he : clampScale δ u z = 1 := by
    simp only [clampScale, max_eq_left hz, div_self hδ.ne', mul_one, sub_add_cancel]
  simp [clampNormal,he]

theorem clampNormal_norm_le {δ : ℝ} (hδ : 0 < δ) (u : I) (z : ℂ) :
    ‖clampNormal δ u z‖ ≤ ‖z‖ := by
  have hm : 0 < max δ ‖z‖ := hδ.trans_le (le_max_left _ _)
  have h0 : 0 ≤ δ / max δ ‖z‖ := div_nonneg hδ.le hm.le
  have h1 : δ / max δ ‖z‖ ≤ 1 := (div_le_one hm).2 (le_max_left _ _)
  have hc₀ : 0 ≤ clampScale δ u z :=
    add_nonneg (sub_nonneg.mpr u.property.2) (mul_nonneg u.property.1 h0)
  have hc₁ : clampScale δ u z ≤ 1 := by
    unfold clampScale
    linarith [mul_le_of_le_one_right u.property.1 h1]
  rw [clampNormal, norm_smul, Real.norm_of_nonneg hc₀]
  exact mul_le_of_le_one_left (norm_nonneg z) hc₁

theorem clampNormal_one_norm {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖clampNormal δ 1 z‖ ≤ δ := by
  have hm : 0 < max δ ‖z‖ := hδ.trans_le (le_max_left _ _)
  have hc : clampScale δ 1 z = δ / max δ ‖z‖ := by simp [clampScale]
  rw [clampNormal, norm_smul, hc, Real.norm_of_nonneg (div_nonneg hδ.le hm.le)]
  calc
    _ ≤ (δ / max δ ‖z‖) * max δ ‖z‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hδ.le hm.le)
    _ = δ := div_mul_cancel₀ _ hm.ne'

theorem continuous_clampNormal (δ : ℝ) (hδ : 0 < δ) :
    Continuous (fun x : I × ℂ => clampNormal δ x.1 x.2) := by
  have hd : Continuous (fun x : I × ℂ => δ / max δ ‖x.2‖) :=
    continuous_const.div (continuous_const.max continuous_snd.norm)
      (fun x => ne_of_gt (hδ.trans_le (le_max_left δ ‖x.2‖)))
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).mul hd)).smul continuous_snd)

theorem seam_delta_pos {Q : LevelTree} (J : Input Q) (a : PortIndex Q 0) :
    0 < (seam Q a).val.delta := (J.collar a).ε_pos.trans (J.collar a).ε_lt

section Patch
variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

abbrev PatchSpace := ↥(closedImage (J.collar a) (D.R a))
abbrev PatchParams := loopCircle × NormalDisk (D.R a)

private def patchIn (x : closedPatch (J.collar a) (D.R a)) : Stage Q 3 :=
  boundaryIn (seam Q a).val x.val

private theorem patchIn_range : range (patchIn D a) = closedImage (J.collar a) (D.R a) := by
  rw [← image_closedPatch (J.collar a) (D.R_lt a)]
  ext x
  exact ⟨fun ⟨b,h⟩ => ⟨b.val,b.property,h⟩, fun ⟨b,h,hx⟩ => ⟨⟨b,h⟩,hx⟩⟩

def patchStageCoordinates : PatchParams D a ≃ₜ PatchSpace D a := by
  let e : closedPatch (J.collar a) (D.R a) ≃ₜ range (patchIn D a) :=
    ((isEmbedding_boundaryIn (seam Q a).val).comp IsEmbedding.subtypeVal).toHomeomorph
  exact (patchCoordinates (J.collar a) (D.R_lt a)).trans
    (e.trans (Homeomorph.setCongr (patchIn_range D a)))

theorem patchStageCoordinates_eq (t : ℝ) (z : NormalDisk (D.R a)) :
    (patchStageCoordinates D a ((t : loopCircle),z)).val = zeroRead (J.collar a) (t,z.val) :=
  boundaryIn_patchCoordinates (J.collar a) (D.R_lt a) t z

theorem patchStageCoordinates_mem_open (p : PatchParams D a) :
    (patchStageCoordinates D a p).val ∈ patch D a ↔ ‖p.2.val‖ < D.R a :=
  patchCoordinates_mem_open (J.collar a) (D.R_lt a) p

theorem patchStageCoordinates_mem_torus (p : PatchParams D a) :
    (patchStageCoordinates D a p).val ∈ torus Q a ↔ ‖p.2.val‖ ≤ (seam Q a).val.delta := by
  obtain ⟨t,ht⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
    (s := AddSubgroup.zmultiples (1 : ℝ))) p.1
  rcases p with ⟨θ,z⟩
  change (t : loopCircle) = θ at ht
  subst θ
  rw [patchStageCoordinates_eq]
  change _ ∈ closedSeam Q 3 (seam Q a).val ↔ _
  rw [← closedImage_delta (J.collar a)]
  constructor
  · rintro ⟨⟨s,w⟩,hw,he⟩
    have hm := zeroCoord_mem_model (J.collar a) (t := s)
      ((show ‖w‖ ≤ (seam Q a).val.delta from hw).trans_lt
        (lt_add_of_pos_right _ (J.collar a).ε_pos))
    have hn := zeroCoord_mem_model (J.collar a) (t := t)
      ((mem_closedBall_zero_iff.mp z.property).trans_lt (D.R_lt a))
    have he' := (J.collar a).inj _ hm _ hn he
    have hn' : z.val = w := he'.1
    rw [hn']
    exact hw
  · intro h
    exact ⟨(t,z.val),h,rfl⟩

private def clampDisk (x : I × NormalDisk (D.R a)) : NormalDisk (D.R a) :=
  ⟨clampNormal (seam Q a).val.delta x.1 x.2.val, mem_closedBall_zero_iff.mpr
    ((clampNormal_norm_le (seam_delta_pos J a) x.1 x.2.val).trans
      (mem_closedBall_zero_iff.mp x.2.property))⟩

private theorem continuous_clampDisk : Continuous (clampDisk D a) :=
  (((continuous_clampNormal _ (seam_delta_pos J a)).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

private def patchParam (x : I × PatchSpace D a) : PatchParams D a :=
  let p := (patchStageCoordinates D a).symm x.2
  (p.1,clampDisk D a (x.1,p.2))

private theorem continuous_patchParam : Continuous (patchParam D a) := by
  let f : I × PatchSpace D a → PatchParams D a := fun x => (patchStageCoordinates D a).symm x.2
  have hf : Continuous f := (patchStageCoordinates D a).symm.continuous.comp continuous_snd
  exact (continuous_fst.comp hf).prodMk
    ((continuous_clampDisk D a).comp (continuous_fst.prodMk (continuous_snd.comp hf)))

def radialMotion : C(I × PatchSpace D a, Stage Q 3) :=
  ⟨fun x => (patchStageCoordinates D a (patchParam D a x)).val,
    continuous_subtype_val.comp ((patchStageCoordinates D a).continuous.comp (continuous_patchParam D a))⟩

theorem radialMotion_coords (u : I) (t : ℝ) (z : NormalDisk (D.R a)) :
    radialMotion D a (u,patchStageCoordinates D a ((t : loopCircle),z)) =
      zeroRead (J.collar a) (t,clampNormal (seam Q a).val.delta u z.val) := by
  change (patchStageCoordinates D a (patchParam D a (u, patchStageCoordinates D a _))).val = _
  simp only [patchParam, Homeomorph.symm_apply_apply]
  exact patchStageCoordinates_eq D a t _

theorem radialMotion_zero (x : PatchSpace D a) : radialMotion D a (0,x) = x.val := by
  obtain ⟨p,rfl⟩ := (patchStageCoordinates D a).surjective x
  rcases p with ⟨θ,z⟩
  have he : clampDisk D a (0,z) = z := Subtype.ext (clampNormal_zero _ _)
  simp only [radialMotion, ContinuousMap.coe_mk, patchParam, Homeomorph.symm_apply_apply, he]

theorem radialMotion_one (x : PatchSpace D a) : radialMotion D a (1,x) ∈ torus Q a :=
  (patchStageCoordinates_mem_torus D a _).2 (clampNormal_one_norm (seam_delta_pos J a) _)

theorem radialMotion_fixed (u : I) (x : PatchSpace D a) (hx : x.val ∈ torus Q a) :
    radialMotion D a (u,x) = x.val := by
  obtain ⟨p,rfl⟩ := (patchStageCoordinates D a).surjective x
  rcases p with ⟨θ,z⟩
  have hz := (patchStageCoordinates_mem_torus D a (θ,z)).1 hx
  have he : clampDisk D a (u,z) = z := Subtype.ext (clampNormal_fixed (seam_delta_pos J a) u hz)
  simp only [radialMotion, ContinuousMap.coe_mk, patchParam, Homeomorph.symm_apply_apply, he]

theorem radialMotion_open (u : I) (x : PatchSpace D a) (hx : x.val ∈ patch D a) :
    radialMotion D a (u,x) ∈ patch D a := by
  have hz := (patchStageCoordinates_mem_open D a ((patchStageCoordinates D a).symm x)).1
    (by rwa [Homeomorph.apply_symm_apply])
  exact (patchStageCoordinates_mem_open D a _).2 ((clampNormal_norm_le (seam_delta_pos J a) u _).trans_lt hz)

end Patch
end Poincare4D.B7RoofCover
