import SBA5R3ChartTools
import SBaseBlockChartsRimFaces
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R3
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead (H4 argNear)
open InteriorHalfSpace (E4)
open SBase (rimDepths rimDomain rimF rimG rimDepths_inverse outsideCoords)
open FiniteKinkPorts (outerRadius)
variable {n : ℕ}

theorem rim_radii {η : ℝ} (hη : η < normalRadius) (u : rimDomain η) :
    0 < outerRadius n-(rimDepths u).1 ∧ 0 < normalRadius-(rimDepths u).2 := by
  constructor
  · have h := u.property.1.trans hη
    norm_num [normalRadius] at h
    linarith [SBase.radius_ge_four n]
  · exact sub_pos.mpr (u.property.2.1.trans hη)

theorem rim_norms {η : ℝ} (hη : η < normalRadius) (α β : ℝ) (u : rimDomain η) :
    ‖(rimF n α β u.val.val).1‖ = outerRadius n-(rimDepths u).1 ∧
    ‖(rimF n α β u.val.val).2‖ = normalRadius-(rimDepths u).2 := by
  have hr := rim_radii (n := n) hη u
  constructor
  · rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    exact Real.norm_of_nonneg hr.1.le
  · rw [rimF,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one]
    exact Real.norm_of_nonneg hr.2.le

theorem rimG_F_general (η α β : ℝ) (hη : η < normalRadius) (u : rimDomain η) :
    rimG n α β (rimF n α β u.val.val) = u.val.val := by
  have hr := rim_radii (n := n) hη u
  have hn := rim_norms (n := n) hη α β u
  have ha : argNear α (rimF n α β u.val.val).1 = α+u.val.val 2 :=
    ThreeStageSmoothAtlas.argAt_polar hr.1 (by simpa using u.property.2.2.1)
  have hb : argNear β (rimF n α β u.val.val).2 = β+u.val.val 3 :=
    ThreeStageSmoothAtlas.argAt_polar hr.2 (by simpa using u.property.2.2.2)
  ext i
  fin_cases i
  · change 2*(outerRadius n-‖(rimF n α β u.val.val).1‖)*(normalRadius-‖(rimF n α β u.val.val).2‖) = u.val.val 0
    rw [hn.1,hn.2,sub_sub_cancel,sub_sub_cancel]
    exact (rimDepths_inverse u).1
  · change (outerRadius n-‖(rimF n α β u.val.val).1‖)^2-(normalRadius-‖(rimF n α β u.val.val).2‖)^2 = u.val.val 1
    rw [hn.1,hn.2,sub_sub_cancel,sub_sub_cancel]
    exact (rimDepths_inverse u).2
  · change argNear α (rimF n α β u.val.val).1-α = u.val.val 2
    rw [ha];ring
  · change argNear β (rimF n α β u.val.val).2-β = u.val.val 3
    rw [hb];ring

theorem rim_formula_inverse (sign : Fin n → Bool) (η α β : ℝ) (e : SBase.Chart sign)
    (he : SBase.Formula sign (rimDomain η) (SBase.rimCoord n α β) (SBase.OutsideRep sign) e) :
    ∀ u∈e.target, SBase.OutsideRep sign (rimF n α β u.val) (e.symm u) :=
  fun u hu => he.2.1 u (he.1 ▸ hu)

theorem rim_formula_forward (sign : Fin n → Bool) (η α β : ℝ) (hη : η < normalRadius)
    (e : SBase.Chart sign)
    (he : SBase.Formula sign (rimDomain η) (SBase.rimCoord n α β) (SBase.OutsideRep sign) e)
    (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source) :
    (e (FiniteKinkPlumbing.outsideInclusion sign o)).val = rimG n α β (outsideCoords o) := by
  rw [SBase.outside_inverse_info sign e _ (rim_formula_inverse sign η α β e he) o ho]
  exact (rimG_F_general η α β hη ⟨_,he.1 ▸ e.map_source ho⟩).symm

theorem rim_formula_forward_smooth (sign : Fin n → Bool) (η α β : ℝ) (hη : η < normalRadius)
    (e : SBase.Chart sign)
    (he : SBase.Formula sign (rimDomain η) (SBase.rimCoord n α β) (SBase.OutsideRep sign) e)
    (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ e.source) :
    ContDiffAt ℝ ∞ (rimG n α β) (outsideCoords o) := by
  let u : rimDomain η := ⟨e (FiniteKinkPlumbing.outsideInclusion sign o),he.1 ▸ e.map_source ho⟩
  have hc : outsideCoords o = rimF n α β u.val.val :=
    SBase.outside_inverse_info sign e _ (rim_formula_inverse sign η α β e he) o ho
  have hr := rim_radii (n := n) hη u
  have hz1 : (outsideCoords o).1 ≠ 0 := by rw [hc]; exact smul_ne_zero hr.1.ne' (Circle.coe_ne_zero _)
  have hz2 : (outsideCoords o).2 ≠ 0 := by rw [hc]; exact smul_ne_zero hr.2.ne' (Circle.coe_ne_zero _)
  have hs1 : (outsideCoords o).1*(Circle.exp (-α):ℂ) ∈ Complex.slitPlane := by
    rw [hc]; exact SBase.polar_slit hr.1 (by simpa using u.property.2.2.1)
  have hs2 : (outsideCoords o).2*(Circle.exp (-β):ℂ) ∈ Complex.slitPlane := by
    rw [hc]; exact SBase.polar_slit hr.2 (by simpa using u.property.2.2.2)
  have hn1 : ContDiffAt ℝ ∞ (fun z : Ambient => outerRadius n-‖z.1‖) (outsideCoords o) :=
    contDiffAt_const.sub ((contDiffAt_norm ℝ hz1).comp _ contDiffAt_fst)
  have hn2 : ContDiffAt ℝ ∞ (fun z : Ambient => normalRadius-‖z.2‖) (outsideCoords o) :=
    contDiffAt_const.sub ((contDiffAt_norm ℝ hz2).comp _ contDiffAt_snd)
  have ha : ContDiffAt ℝ ∞ (fun z : Ambient => argNear α z.1) (outsideCoords o) :=
    (ThreeStageSmoothAtlas.cda_argAt α hs1).comp _ contDiffAt_fst
  have hb : ContDiffAt ℝ ∞ (fun z : Ambient => argNear β z.2) (outsideCoords o) :=
    (ThreeStageSmoothAtlas.cda_argAt β hs2).comp _ contDiffAt_snd
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact (contDiffAt_const.mul hn1).mul hn2
  · exact (hn1.pow 2).sub (hn2.pow 2)
  · exact ha.sub contDiffAt_const
  · exact hb.sub contDiffAt_const
end Poincare4D.SBA5.R3
