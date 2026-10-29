import AttachingCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalAttachingCollar
open Set Function Filter Metric Topology
open ActualOriginalFootCell

lemma collar_radial_norm (c : ℂ) (r t : ℝ) (h : 0<r+t) (u : Circle) :
    ‖c+(r+t)*(u:ℂ)-c‖=r+t := by
  simpa only [Complex.ofReal_add] using mem_sphere_iff_norm.mp (footCircle_sphere c h u)

lemma collar_radial_distance (c : ℂ) (r t : ℝ) (u : Circle) :
    dist (c+(r+t)*(u:ℂ)) (c+r*(u:ℂ))=|t| := by
  rw [dist_eq_norm]
  have heq : c+(r+t)*(u:ℂ)-(c+r*(u:ℂ))=(t:ℂ)*(u:ℂ) := by ring
  rw [heq,norm_mul,Circle.norm_coe,mul_one]
  simp

lemma collarSource_continuous (c : ℂ) (r eps eta : ℝ) : Continuous (collarSource c r eps eta) := by
  unfold collarSource
  fun_prop

lemma collarSource_injective (c : ℂ) (r eps eta : ℝ)
    (hpos : ∀ t∈Icc (-eps) eps,0<r+t) : Injective (collarSource c r eps eta) := by
  intro p q heq
  have hfirst := congrArg Prod.fst heq
  have hnorm := congrArg (fun z : ℂ => ‖z-c‖) hfirst
  change ‖c+(r+(p.2.1:ℝ))*(p.1:ℂ)-c‖=‖c+(r+(q.2.1:ℝ))*(q.1:ℂ)-c‖ at hnorm
  rw [collar_radial_norm c r _ (hpos _ p.2.1.property),
    collar_radial_norm c r _ (hpos _ q.2.1.property)] at hnorm
  have ht : (p.2.1:ℝ)=(q.2.1:ℝ) := by linarith
  change c+(r+(p.2.1:ℝ))*(p.1:ℂ)=c+(r+(q.2.1:ℝ))*(q.1:ℂ) at hfirst
  rw [←ht] at hfirst
  have hu : p.1=q.1 := footCircle_injective c (hpos _ p.2.1.property)
    (by simpa only [Complex.ofReal_add] using hfirst)
  exact Prod.ext hu (Prod.ext (Subtype.ext ht) (Subtype.ext (congrArg Prod.snd heq)))

end Poincare4D.ActualOriginalAttachingCollar
