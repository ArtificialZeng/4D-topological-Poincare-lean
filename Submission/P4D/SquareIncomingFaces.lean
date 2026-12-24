import Submission.P4D.Port436
import Submission.P4D.LashofHandleContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A concrete square self-homeomorphism taking the bottom edge to the
bottom-and-left edges. Its radial extension is constructed explicitly. -/

noncomputable section
set_option autoImplicit false
open Set Topology Function

namespace LashofCubicalIncoming

private abbrev Plane := ℝ × ℝ

private def bendPlane : Plane ≃ₜ Plane where
  toFun p := (p.2 + |p.1| + p.1, p.2 + |p.1| - p.1)
  invFun p := ((p.1-p.2)/2, (p.1+p.2-|p.1-p.2|)/2)
  left_inv p := by
    have h : p.2 + |p.1| + p.1 - (p.2 + |p.1| - p.1) = 2*p.1 := by ring
    apply Prod.ext
    · dsimp; ring
    · dsimp; rw [h, abs_mul]; norm_num; ring
  right_inv p := by
    have h : |(p.1-p.2)/2| = |p.1-p.2|/2 := by rw [abs_div]; norm_num
    apply Prod.ext <;> dsimp <;> rw [h] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem bendPlane_zero : bendPlane 0 = 0 := by ext <;> norm_num [bendPlane]

private theorem bendPlane_smul (a : ℝ) (ha : 0 ≤ a) (p : Plane) :
    bendPlane (a • p) = a • bendPlane p := by
  change (a*p.2+|a*p.1|+a*p.1,a*p.2+|a*p.1|-a*p.1) =
    (a*(p.2+|p.1|+p.1),a*(p.2+|p.1|-p.1))
  rw [abs_mul,abs_of_nonneg ha]
  apply Prod.ext <;> dsimp <;> ring

private def radial (e : Plane ≃ₜ Plane) (p : Plane) : Plane :=
  (‖p‖/‖e p‖) • e p

private theorem radial_norm (e : Plane ≃ₜ Plane) (he : e 0 = 0) (p : Plane) :
    ‖radial e p‖ = ‖p‖ := by
  by_cases hp : p = 0
  · subst p; simp [radial,he]
  · have hn : ‖e p‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hp (e.injective (h.trans he.symm)))
    rw [radial,norm_smul,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact div_mul_cancel₀ _ hn

private theorem continuous_radial (e : Plane ≃ₜ Plane) (he : e 0 = 0) :
    Continuous (radial e) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p = 0
  · subst p
    have hz : radial e 0 = 0 := by simp [radial,he]
    rw [ContinuousAt,hz]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [radial_norm e he,norm_zero] using (continuous_norm.tendsto (0 : Plane))
  · change ContinuousAt (fun q => (‖q‖/‖e q‖) • e q) p
    have hc : ContinuousAt (fun q : Plane => ‖q‖/‖e q‖) p :=
      continuous_norm.continuousAt.div (e.continuous.norm.continuousAt)
        (norm_ne_zero_iff.mpr (fun h => hp (e.injective (h.trans he.symm))))
    exact hc.smul e.continuous.continuousAt

private theorem symm_smul (e : Plane ≃ₜ Plane)
    (hs : ∀ a : ℝ, 0 ≤ a → ∀ p : Plane, e (a • p) = a • e p)
    (a : ℝ) (ha : 0 ≤ a) (p : Plane) : e.symm (a • p) = a • e.symm p := by
  apply e.injective
  rw [e.apply_symm_apply,hs a ha,e.apply_symm_apply]

private theorem radial_left_inv (e : Plane ≃ₜ Plane) (he : e 0 = 0)
    (hs : ∀ a : ℝ, 0 ≤ a → ∀ p : Plane, e (a • p) = a • e p) (p : Plane) :
    radial e.symm (radial e p) = p := by
  by_cases hp : p = 0
  · subst p
    have hi : e.symm 0 = 0 := by simpa only [he] using e.symm_apply_apply 0
    simp [radial,he,hi]
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    have hm : ‖e p‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hp (e.injective (h.trans he.symm)))
    have hr : 0 ≤ ‖p‖/‖e p‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hh : e.symm (radial e p) = (‖p‖/‖e p‖) • p := by
      rw [radial,symm_smul e hs _ hr,e.symm_apply_apply]
    rw [radial,radial_norm e he,hh,norm_smul,Real.norm_of_nonneg hr,smul_smul]
    have hcoef : ‖p‖ / (‖p‖ / ‖e p‖ * ‖p‖) * (‖p‖ / ‖e p‖) = 1 := by
      field_simp
    rw [hcoef,one_smul]

private def radialHomeomorph : Plane ≃ₜ Plane where
  toFun := radial bendPlane
  invFun := radial bendPlane.symm
  left_inv := radial_left_inv bendPlane bendPlane_zero bendPlane_smul
  right_inv := radial_left_inv bendPlane.symm (by simpa only [bendPlane_zero] using bendPlane.symm_apply_apply 0)
    (symm_smul bendPlane bendPlane_smul)
  continuous_toFun := continuous_radial bendPlane bendPlane_zero
  continuous_invFun := continuous_radial bendPlane.symm
    (by simpa only [bendPlane_zero] using bendPlane.symm_apply_apply 0)

private def center : unitInterval × unitInterval ≃ₜ Metric.closedBall (0 : Plane) 1 where
  toFun p := ⟨(2*(p.1:ℝ)-1,2*(p.2:ℝ)-1),by
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
    constructor <;> rw [Real.norm_eq_abs,abs_le] <;>
      constructor <;> linarith [p.1.property.1,p.1.property.2,p.2.property.1,p.2.property.2]⟩
  invFun p :=
    (⟨(p.val.1+1)/2,by
      have hb := max_le_iff.mp (show max |p.val.1| |p.val.2| ≤ 1 from by
        simpa only [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs] using p.property)
      constructor <;> linarith [(abs_le.mp hb.1).1,(abs_le.mp hb.1).2]⟩,
     ⟨(p.val.2+1)/2,by
      have hb := max_le_iff.mp (show max |p.val.1| |p.val.2| ≤ 1 from by
        simpa only [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs] using p.property)
      constructor <;> linarith [(abs_le.mp hb.2).1,(abs_le.mp hb.2).2]⟩)
  left_inv p := by apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
  right_inv p := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop

/-- The actual square homeomorphism, obtained by coning an explicit boundary bend. -/
def squareBend : (unitInterval × unitInterval) ≃ₜ (unitInterval × unitInterval) :=
  center.trans ((radialHomeomorph.subtype (fun p => by
    simp only [mem_closedBall_zero_iff]
    change ‖p‖ ≤ 1 ↔ ‖radial bendPlane p‖ ≤ 1
    rw [radial_norm bendPlane bendPlane_zero])).trans center.symm)

private theorem bend_bottom_norm (u : unitInterval) :
    ‖bendPlane (2*(u:ℝ)-1,-1)‖ = 1 := by
  have h0 := u.property.1
  have h1 := u.property.2
  change max |-1+|2*(u:ℝ)-1|+(2*(u:ℝ)-1)|
    |-1+|2*(u:ℝ)-1|-(2*(u:ℝ)-1)| = 1
  by_cases h : 0 ≤ 2*(u:ℝ)-1
  · rw [abs_of_nonneg h]
    have he : (-1 + (2*(u:ℝ)-1) - (2*(u:ℝ)-1)) = -1 := by ring
    rw [he]
    norm_num
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonpos (le_of_not_ge h)]
    have he : (-1 + -(2*(u:ℝ)-1) + (2*(u:ℝ)-1)) = -1 := by ring
    rw [he]
    norm_num
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Exact whole-edge coordinates, including the corner where the two edges meet. -/
theorem squareBend_bottom (u : unitInterval) :
    ((squareBend (u,0)).1 : ℝ) = max (2*(u:ℝ)-1) 0 ∧
    ((squareBend (u,0)).2 : ℝ) = max (1-2*(u:ℝ)) 0 := by
  have hc : ‖((2*(u:ℝ)-1,-1) : Plane)‖ = 1 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    norm_num
    exact abs_le.mpr ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
  have hr : radial bendPlane (2*(u:ℝ)-1,-1) = bendPlane (2*(u:ℝ)-1,-1) := by
    rw [radial,hc,bend_bottom_norm]; simp
  change (((radial bendPlane (2*(u:ℝ)-1,2*(0:ℝ)-1)).1+1)/2 = _ ∧
    ((radial bendPlane (2*(u:ℝ)-1,2*(0:ℝ)-1)).2+1)/2 = _)
  rw [show 2*(0:ℝ)-1 = -1 by ring,hr]
  change ((-1+|2*(u:ℝ)-1|+(2*(u:ℝ)-1)+1)/2 = _ ∧
    (-1+|2*(u:ℝ)-1|-(2*(u:ℝ)-1)+1)/2 = _)
  by_cases h : 0 ≤ 2*(u:ℝ)-1
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (by linarith)]
    constructor <;> ring
  · rw [abs_of_nonpos (le_of_not_ge h),max_eq_right (le_of_not_ge h),max_eq_left (by linarith)]
    constructor <;> ring

/-- The entire bottom edge is carried onto the entire bottom-and-left union. -/
theorem squareBend_image_bottom :
    squareBend '' {p : unitInterval × unitInterval | p.2 = 0} =
      {p : unitInterval × unitInterval | p.1 = 0 ∨ p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨⟨u,t⟩,ht,rfl⟩
    change t = 0 at ht
    subst t
    obtain ⟨hf,hs⟩ := squareBend_bottom u
    by_cases h : 0 ≤ 2*(u:ℝ)-1
    · right
      apply Subtype.ext
      change ((squareBend (u,0)).2:ℝ) = 0
      rw [hs,max_eq_right (by linarith)]
    · left
      apply Subtype.ext
      change ((squareBend (u,0)).1:ℝ) = 0
      rw [hf,max_eq_right (le_of_not_ge h)]
  · rcases p with ⟨x,y⟩
    rintro (hx|hy)
    · change x = 0 at hx
      subst x
      let u : unitInterval := ⟨(1-(y:ℝ))/2,by
        constructor <;> linarith [y.property.1,y.property.2]⟩
      refine ⟨(u,0),rfl,?_⟩
      obtain ⟨hf,hs⟩ := squareBend_bottom u
      apply Prod.ext <;> apply Subtype.ext
      · change ((squareBend (u,0)).1:ℝ) = 0
        rw [hf,max_eq_right (by dsimp [u]; linarith [y.property.1])]
      · change ((squareBend (u,0)).2:ℝ) = (y:ℝ)
        rw [hs,max_eq_left (by dsimp [u]; linarith [y.property.1])]
        dsimp [u]; ring
    · change y = 0 at hy
      subst y
      let u : unitInterval := ⟨((x:ℝ)+1)/2,by
        constructor <;> linarith [x.property.1,x.property.2]⟩
      refine ⟨(u,0),rfl,?_⟩
      obtain ⟨hf,hs⟩ := squareBend_bottom u
      apply Prod.ext <;> apply Subtype.ext
      · change ((squareBend (u,0)).1:ℝ) = (x:ℝ)
        rw [hf,max_eq_left (by dsimp [u]; linarith [x.property.1])]
        dsimp [u]; ring
      · change ((squareBend (u,0)).2:ℝ) = 0
        rw [hs,max_eq_right (by dsimp [u]; linarith [x.property.1])]

/-- The inverse formulation is useful for successive coordinate bends. -/
theorem squareBend_symm_bottom_iff (p : unitInterval × unitInterval) :
    (squareBend.symm p).2 = 0 ↔ p.1 = 0 ∨ p.2 = 0 := by
  constructor
  · intro h
    have hm : p ∈ squareBend '' {q : unitInterval × unitInterval | q.2 = 0} :=
      ⟨squareBend.symm p,h,squareBend.apply_symm_apply p⟩
    rwa [squareBend_image_bottom] at hm
  · intro h
    have hm : p ∈ squareBend '' {q : unitInterval × unitInterval | q.2 = 0} := by
      rw [squareBend_image_bottom]; exact h
    obtain ⟨q,hq,rfl⟩ := hm
    change q.2 = 0 at hq
    simpa only [squareBend.symm_apply_apply] using hq

end LashofCubicalIncoming
