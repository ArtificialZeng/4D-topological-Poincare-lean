import R10FFirstSiblingMark
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! A closed solid-torus homeomorphism preserves the open normal disk.
A free positive radial coordinate reduces the proof to Euclidean invariance
of domain on an open subset of the complex bidisk. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Metric Topology Function

namespace Poincare4D.R10F.R42

abbrev SolidTorus (r k : ℝ) := sphere (0 : ℂ) r × closedBall (0 : ℂ) k

private def polarDomain (k : ℝ) : Set (ℂ × ℂ) :=
  {z | z.1 ≠ 0 ∧ ‖z.2‖ < k}

private theorem polarDomain_open (k : ℝ) : IsOpen (polarDomain k) :=
  ((isClosed_eq continuous_fst continuous_const).isOpen_compl).inter
    (isOpen_lt continuous_snd.norm continuous_const)

private def polarMark (r : ℝ) (hr : 0 < r) {k : ℝ} (z : polarDomain k) : SolidTorus r k :=
  (⟨((r / ‖z.val.1‖ : ℝ) : ℂ) * z.val.1, by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (norm_pos_iff.mpr z.2.1))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr z.2.1)⟩,
    ⟨z.val.2, mem_closedBall_zero_iff.mpr z.2.2.le⟩)

private theorem polarMark_continuous (r : ℝ) (hr : 0 < r) (k : ℝ) :
    Continuous (polarMark r hr (k := k)) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_subtype_val.fst.norm)
        (fun z => norm_ne_zero_iff.mpr z.2.1))).mul continuous_subtype_val.fst
  · exact continuous_subtype_val.snd.subtype_mk _

private def polarLift {r r' k : ℝ} (hr : 0 < r) (e : SolidTorus r k ≃ₜ SolidTorus r' k)
    (z : polarDomain k) : ℂ × ℂ :=
  (((‖z.val.1‖ / r' : ℝ) : ℂ) * (e (polarMark r hr z)).1.val, (e (polarMark r hr z)).2.val)

private theorem polarLift_continuous {r r' k : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : SolidTorus r k ≃ₜ SolidTorus r' k) : Continuous (polarLift hr e) := by
  let h := e.continuous.comp (polarMark_continuous r hr k)
  apply Continuous.prodMk
  · exact (Complex.continuous_ofReal.comp (continuous_subtype_val.fst.norm.div_const r')).mul
      (continuous_subtype_val.comp h.fst)
  · exact continuous_subtype_val.comp h.snd

private theorem polarLift_norm {r r' k : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : SolidTorus r k ≃ₜ SolidTorus r' k) (z : polarDomain k) :
    ‖(polarLift hr e z).1‖ = ‖z.val.1‖ := by
  change ‖((‖z.val.1‖ / r' : ℝ) : ℂ) * (e (polarMark r hr z)).1.val‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (norm_pos_iff.mpr z.2.1) hr'),
    mem_sphere_zero_iff_norm.mp (e (polarMark r hr z)).1.property]
  exact div_mul_cancel₀ _ hr'.ne'

private theorem polarLift_injective {r r' k : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : SolidTorus r k ≃ₜ SolidTorus r' k) : Injective (polarLift hr e) := by
  intro z w h
  have hn : ‖z.val.1‖ = ‖w.val.1‖ :=
    (polarLift_norm hr hr' e z).symm.trans ((congrArg (fun u : ℂ × ℂ => ‖u.1‖) h).trans
      (polarLift_norm hr hr' e w))
  have hm : e (polarMark r hr z) = e (polarMark r hr w) := by
    apply Prod.ext
    · have he := congrArg Prod.fst h
      change ((‖z.val.1‖ / r' : ℝ) : ℂ) * _ = ((‖w.val.1‖ / r' : ℝ) : ℂ) * _ at he
      rw [← hn] at he
      exact Subtype.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.mpr (div_pos (norm_pos_iff.mpr z.2.1) hr').ne') he)
    · exact Subtype.ext (congrArg Prod.snd h)
  have hp := e.injective hm
  apply Subtype.ext
  apply Prod.ext
  · have he := congrArg (fun u : SolidTorus r k => u.1.val) hp
    change ((r / ‖z.val.1‖ : ℝ) : ℂ) * z.val.1 = ((r / ‖w.val.1‖ : ℝ) : ℂ) * w.val.1 at he
    rw [← hn] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (div_pos hr (norm_pos_iff.mpr z.2.1)).ne') he
  · exact congrArg (fun u : SolidTorus r k => u.2.val) hp

theorem solidTorus_open_disk {r r' k : ℝ} (hr : 0 < r) (hr' : 0 < r') (hk : 0 < k)
    (e : SolidTorus r k ≃ₜ SolidTorus r' k) (a : SolidTorus r k)
    (ha : ‖a.2.val‖ < k) : ‖(e a).2.val‖ < k := by
  classical
  let f : ℂ × ℂ → ℂ × ℂ := fun z => if h : z ∈ polarDomain k then polarLift hr e ⟨z,h⟩ else z
  have hreads (z : polarDomain k) : f z.val = polarLift hr e z := dif_pos z.2
  have hc : ContinuousOn f (polarDomain k) := continuousOn_iff_continuous_domRestrict.mpr
    ((polarLift_continuous hr hr' e).congr (fun z => (hreads z).symm))
  have hi : InjOn f (polarDomain k) := by
    intro z hz w hw hh
    exact congrArg Subtype.val (polarLift_injective hr hr' e ((hreads ⟨z,hz⟩).symm.trans
      (hh.trans (hreads ⟨w,hw⟩))))
  have hopen := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
    rfl (polarDomain_open k) hc hi
  have hproj : IsOpen (Prod.snd '' (f '' polarDomain k)) := isOpenMap_snd _ hopen
  have hsub : Prod.snd '' (f '' polarDomain k) ⊆ closedBall (0 : ℂ) k := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [hreads ⟨z,hz⟩]
    exact (e (polarMark r hr ⟨z,hz⟩)).2.property
  have hmem := interior_maximal hsub hproj
  rw [interior_closedBall _ hk.ne'] at hmem
  have han : ‖a.1.val‖ = r := mem_sphere_zero_iff_norm.mp a.1.property
  let x : polarDomain k := ⟨(a.1.val,a.2.val), fun he => by
    have := norm_eq_zero.mpr he
    change ‖a.1.val‖ = 0 at this
    exact hr.ne' (han.symm.trans this), ha⟩
  have hm : polarMark r hr x = a := by
    apply Prod.ext
    · apply Subtype.ext
      change ((r / ‖a.1.val‖ : ℝ) : ℂ) * a.1.val = _
      rw [han, div_self hr.ne', Complex.ofReal_one, one_mul]
    · rfl
  apply mem_ball_zero_iff.mp (hmem ?_)
  refine ⟨f x.val, ⟨x.val,x.2,rfl⟩, ?_⟩
  rw [hreads x]
  exact congrArg (fun b : SolidTorus r k => (e b).2.val) hm

theorem solidTorus_open_disk_iff {r r' k : ℝ} (hr : 0 < r) (hr' : 0 < r') (hk : 0 < k)
    (e : SolidTorus r k ≃ₜ SolidTorus r' k) (a : SolidTorus r k) :
    ‖(e a).2.val‖ < k ↔ ‖a.2.val‖ < k := by
  constructor
  · intro h
    simpa only [Homeomorph.symm_apply_apply] using solidTorus_open_disk hr' hr hk e.symm (e a) h
  · exact solidTorus_open_disk hr hr' hk e a

end Poincare4D.R10F.R42
