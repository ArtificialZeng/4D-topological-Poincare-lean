import R11FFramingModel

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace ReferenceWhitneyIsotopy
open scoped ContinuousMap

private def twistAngle (z : ℂ) : ℂ := z / ((‖z‖ : ℝ) : ℂ)
private def puncturedProduct : Set (ℂ × ℂ) := {p | p.1 ≠ 0}

private theorem normCast_ne {z : ℂ} (hz : z ≠ 0) : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast norm_ne_zero_iff.mpr hz

private theorem twistAngle_ne {z : ℂ} (hz : z ≠ 0) : twistAngle z ≠ 0 :=
  div_ne_zero hz (normCast_ne hz)

private theorem continuousOn_angle : ContinuousOn (fun p : ℂ × ℂ => twistAngle p.1) puncturedProduct :=
  continuous_fst.continuousOn.div
    ((Complex.continuous_ofReal.comp continuous_fst.norm).continuousOn)
    (fun _ hx => normCast_ne hx)

private def twist : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun p := (p.1,twistAngle p.1 * p.2)
  invFun p := (p.1,(twistAngle p.1)⁻¹ * p.2)
  source := puncturedProduct
  target := puncturedProduct
  map_source' _ hx := hx
  map_target' _ hx := hx
  left_inv' p hx := by
    refine Prod.ext rfl ?_
    simp only [← mul_assoc,inv_mul_cancel₀ (twistAngle_ne hx),one_mul]
  right_inv' p hx := by
    refine Prod.ext rfl ?_
    simp only [← mul_assoc,mul_inv_cancel₀ (twistAngle_ne hx),one_mul]
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    (continuousOn_angle.mul continuous_snd.continuousOn)
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    ((continuousOn_angle.inv₀ (fun _ hx => twistAngle_ne hx)).mul continuous_snd.continuousOn)

private theorem no_full_twist {r : ℝ} (hr : 0 < r) :
    ¬ RelativeGaugeExtension hr
      (ContinuousMap.const (GaugeCircle r) (1 : Circle))
      (unitGaugeCircle hr : C(GaugeCircle r,Circle)) := by
  intro he
  obtain ⟨H⟩ := (relativeGaugeExtension_iff_homotopic hr _ _).mp he
  let h₁ : (0 : ℝ) < 1 := by norm_num
  let e := (unitGaugeCircle h₁).trans (unitGaugeCircle hr).symm
  have hcomp : (unitGaugeCircle hr : C(GaugeCircle r,Circle)).comp
      (e : C(GaugeCircle 1,GaugeCircle r)) = (unitGaugeCircle h₁ : C(GaugeCircle 1,Circle)) := by
    ext z
    exact congrArg Subtype.val ((unitGaugeCircle hr).apply_symm_apply (unitGaugeCircle h₁ z))
  apply reference_full_twist_incompatible
  apply (relativeGaugeExtension_iff_homotopic h₁ _ _).mpr
  have h := H.comp (ContinuousMap.Homotopy.refl (e : C(GaugeCircle 1,GaugeCircle r)))
  rw [hcomp] at h
  exact ⟨h⟩

section Model

private abbrev r : ℝ := 1/2
private abbrev n : ℝ := 1/2
private theorem hr : 0 < r := by norm_num [r]
private theorem hn : 0 < n := by norm_num [n]

private def unrotatedReturn : C(disk r × disk n,ℂ × ℂ) := ⟨fun x => (x.1.val,x.2.val),
  continuous_subtype_val.prodMap continuous_subtype_val⟩

private def unrotatedCore : C(disk (2*r),ℂ × ℂ) := ⟨fun z => (z.val,0),
  continuous_subtype_val.prodMk continuous_const⟩

variable {M : FittedAmbientModel}
    (T : RelativeProductAtlas r n M.localModel.marked.returnedProduct
      M.localModel.marked.coreShadow.glue modelD modelA (whitneyPt 4 (-1)) (whitneyPt 4 1))

private def twistedCollar := T.param.symm.trans twist

private def twistedSheet (S : Set Standard) : Set (ℂ × ℂ) :=
  twistedCollar T '' ((twistedCollar T).source ∩ S)

private theorem sheet_read (S : Set Standard) (x : Standard) (hx : x ∈ (twistedCollar T).source) :
    twistedCollar T x ∈ twistedSheet T S ↔ x ∈ S := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (twistedCollar T).injOn hy.1 hx he ▸ hy.2
  · intro h
    exact ⟨x,⟨hx,h⟩,rfl⟩

private theorem rim_mul_nonzero (z : GaugeCircle r) : (2:ℂ) * z.val ≠ 0 := by
  apply mul_ne_zero (by norm_num)
  intro hz
  have hp := mem_sphere_zero_iff_norm.mp z.property
  rw [hz,norm_zero] at hp
  exact hr.ne' hp.symm

private theorem collar_domain (z : GaugeCircle r) (w : disk n) :
    (2*z.val,w.val) ∈ T.param.source ∧
      T.param (2*z.val,w.val) ∈ (twistedCollar T).source := by
  have h : (2*z.val,w.val) ∈ T.param.source :=
    T.domain ⟨(outerPoint z).property,w.property⟩
  refine ⟨h,?_⟩
  rw [twistedCollar,OpenPartialHomeomorph.trans_source]
  refine ⟨T.param.map_source h,?_⟩
  change T.param.symm (T.param (2*z.val,w.val)) ∈ twist.source
  rw [T.param.left_inv h]
  exact rim_mul_nonzero z

private def twistedOuter : OuterWhitneyRay r n unrotatedCore
    (twistedSheet T modelD) (twistedSheet T modelA) where
  reference := T.param
  collar := twistedCollar T
  center_domain z := collar_domain T z ⟨0,mem_closedBall_self hn.le⟩
  center_read z := by
    have h := (collar_domain T z ⟨0,mem_closedBall_self hn.le⟩).1
    change twist (T.param.symm (T.param (2*z.val,0))) = (2*z.val,0)
    rw [T.param.left_inv h]
    exact Prod.ext rfl (mul_zero _)
  sample_domain z := collar_domain T z (seamProbeParam hn z).2
  sample_normal z := T.normal (2*z.val) (normalProbe n)
    ⟨(outerPoint z).property,(seamProbeParam hn z).2.property⟩
  d_read := sheet_read T modelD
  a_read := sheet_read T modelA

private theorem sample_read (z : GaugeCircle r) :
    (twistedOuter T).sample z = (2*z.val,twistAngle (2*z.val)*normalProbe n) := by
  change twist (T.param.symm (T.param (2*z.val,normalProbe n))) = _
  have hd : (2*z.val,normalProbe n) ∈ T.param.source :=
    (collar_domain T z (seamProbeParam hn z).2).1
  rw [T.param.left_inv hd]
  rfl

private theorem sample_positive : normalProbe n ≠ 0 := by
  norm_num [normalProbe,n]

private def twistedPhase : RelativePhaseRead r n unrotatedReturn unrotatedCore
    (twistedSheet T modelD) (twistedSheet T modelA) where
  radius_pos := hn
  outer := twistedOuter T
  tube := OpenPartialHomeomorph.refl _
  center_read _ := ⟨mem_univ _,rfl⟩
  seam_in _ := mem_univ _
  outer_in _ := mem_univ _
  seam_base _ := rfl
  outer_base z := congrArg Prod.fst (sample_read T z)
  seam_nonzero _ := sample_positive
  outer_nonzero z := by
    change ((twistedOuter T).sample z).2 ≠ 0
    rw [sample_read]
    exact mul_ne_zero (twistAngle_ne (rim_mul_nonzero z)) sample_positive

private theorem seam_gauge :
    (twistedPhase T).seamGauge = ContinuousMap.const (GaugeCircle r) (1 : Circle) := by
  ext z
  change (normalProbe n) / ((‖normalProbe n‖ : ℝ) : ℂ) = 1
  norm_num [normalProbe,n,Complex.norm_real]

private theorem rim_angle (z : GaugeCircle r) :
    twistAngle (2*z.val) = (unitGaugeCircle hr z : ℂ) := by
  have hz : ‖z.val‖ = r := mem_sphere_zero_iff_norm.mp z.property
  change (2*z.val) / ((‖(2:ℂ)*z.val‖ : ℝ) : ℂ) = (1 / (r : ℂ))*z.val
  rw [norm_mul,hz]
  norm_num [r]

private theorem rim_gauge :
    (twistedPhase T).outerGauge = (unitGaugeCircle hr : C(GaugeCircle r,Circle)) := by
  ext z
  change ((twistedOuter T).sample z).2 /
    ((‖((twistedOuter T).sample z).2‖ : ℝ) : ℂ) = _
  rw [sample_read,rim_angle,norm_mul,Circle.norm_coe,one_mul]
  have hnrm : ((‖normalProbe n‖ : ℝ) : ℂ) = normalProbe n := by
    norm_num [normalProbe,n,Complex.norm_real]
  rw [hnrm,mul_div_assoc,div_self sample_positive,mul_one]
  rfl

private theorem center_product_domain (z : disk (2*r)) : (z.val,(0:ℂ)) ∈ disk (2*r) ×ˢ disk n :=
  ⟨z.property,mem_closedBall_self hn.le⟩

private theorem param_center_contact (z : disk (2*r)) :
    T.param (z.val,0) ∈ modelD ∪ modelA ↔ z.val ∈ sphere (0:ℂ) (2*r) := by
  let e := M.localModel.marked.param
  have he : 2*r = 1 := by norm_num [r]
  have hdisc : e (z.val,0) ∈ referenceDisk := by
    rw [← M.localModel.marked.body_read]
    exact mem_image_of_mem _ (he ▸ z.property)
  have hx := T.adapted.room (T.in_room (center_product_domain z))
  have hread := or_congr (T.adapted.d_read _ hx) (T.adapted.a_read _ hx)
  change T.adapted.chart (T.param (z.val,0)) ∈ modelD ∪ modelA ↔
    T.param (z.val,0) ∈ modelD ∪ modelA at hread
  rw [T.center_eq hn.le z,M.glued_center z] at hread
  have hset := congrArg (sphere (0:ℂ)) he
  rw [← hread,hset]
  constructor
  · intro h
    have hc : e (z.val,0) ∈ referenceDisk ∩ (modelD ∪ modelA) := ⟨hdisc,h⟩
    rw [← M.localModel.marked.boundary_read] at hc
    obtain ⟨u,hu,hue⟩ := hc
    have hbase : u = z.val := congrArg Prod.fst (e.injective hue)
    rw [← hbase]
    exact hu
  · intro h
    have hc : e (z.val,0) ∈ (fun u : ℂ => e (u,0)) '' sphere 0 1 := mem_image_of_mem _ h
    rw [M.localModel.marked.boundary_read] at hc
    exact hc.2

private theorem twistedSheet_nonzero (S : Set Standard) {p : ℂ × ℂ} (h : p ∈ twistedSheet T S) :
    p.1 ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := h
  have ht := (twistedCollar T).map_source hx.1
  rw [twistedCollar,OpenPartialHomeomorph.trans_target] at ht
  exact ht.1

private theorem twisted_center_contact (z : disk (2*r)) :
    unrotatedCore z ∈ twistedSheet T modelD ∪ twistedSheet T modelA ↔ z.val ∈ sphere (0:ℂ) (2*r) := by
  by_cases hz : z.val = 0
  · have hs : z.val ∉ sphere (0:ℂ) (2*r) := by
      rw [hz,mem_sphere_zero_iff_norm,norm_zero]
      positivity
    constructor
    · intro h
      have hnz := h.elim (twistedSheet_nonzero T modelD) (twistedSheet_nonzero T modelA)
      exact (hnz hz).elim
    · exact fun h => (hs h).elim
  · have hd := T.domain (center_product_domain z)
    have hc : T.param (z.val,0) ∈ (twistedCollar T).source := by
      rw [twistedCollar,OpenPartialHomeomorph.trans_source]
      refine ⟨T.param.map_source hd,?_⟩
      change T.param.symm (T.param (z.val,0)) ∈ twist.source
      rw [T.param.left_inv hd]
      exact hz
    have he : twistedCollar T (T.param (z.val,0)) = unrotatedCore z := by
      change twist (T.param.symm (T.param (z.val,0))) = (z.val,0)
      rw [T.param.left_inv hd]
      exact Prod.ext rfl (mul_zero _)
    rw [← he]
    exact (or_congr (sheet_read T modelD _ hc) (sheet_read T modelA _ hc)).trans
      (param_center_contact T z)

/-- The same center and full fixed inner product can have a prescribed rim
with a full twist. Both reference sheets are read on one actual open chart. -/
theorem measured_twist_nonzero :
    ∃ D A : Set (ℂ × ℂ),
    ∃ K : RelativePhaseRead r n unrotatedReturn unrotatedCore D A,
      K.defect hr ≠ 0 ∧
        ∀ z : disk (2*r), unrotatedCore z ∈ D ∪ A ↔ z.val ∈ sphere (0:ℂ) (2*r) := by
  obtain ⟨M,⟨T⟩⟩ := referenceRelativeAtlas_nonempty
  refine ⟨twistedSheet T modelD,twistedSheet T modelA,twistedPhase T,?_,twisted_center_contact T⟩
  intro h
  have he := ((twistedPhase T).defect_zero_iff_extensions hr).mp h
  rw [seam_gauge,rim_gauge] at he
  exact no_full_twist hr he

end Model
end Poincare4D.R11F
