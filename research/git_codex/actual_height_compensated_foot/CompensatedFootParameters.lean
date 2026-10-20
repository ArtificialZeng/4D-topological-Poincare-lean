import FootCalibrationWindow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualHeightCompensatedFoot
open RelativeNormalHeightCalibration

abbrev FootNormal := Fin 3 → ℝ
abbrev BaseFootBox (c d r : ℝ) := Icc (c-d) (c+d) × Metric.closedBall (0:FootNormal) r
abbrev InwardFootBox (c e r : ℝ) := BaseFootBox c e r × Icc (0:ℝ) e

/-- Produced compact parameter change for the SAME scalar height h and the
SAME normal labels. Its native normal is divided by the already produced
positive collar width; no desired parameter map is assumed. -/
structure CompensatedParameters (h : ℝ → ℝ) (c d w r : ℝ) where
  width : ℝ
  width_pos : 0 < width
  width_lt : width < d
  width_le_collar : width ≤ w/2
  scalar : PartialDiffeomorph NormalPlaneModel NormalPlaneModel (ℝ × ℝ) (ℝ × ℝ) ∞
  map : InwardFootBox c width r → BaseFootBox c d r × unitInterval
  closed_embedding : IsClosedEmbedding map
  source : ∀q : InwardFootBox c width r, ((q.1.1:ℝ),(q.2:ℝ)) ∈ scalar.source
  scalar_formula : ∀q, ((map q).1.1:ℝ) = (scalar ((q.1.1:ℝ),(q.2:ℝ))).1
  normal : ∀q, (map q).1.2 = q.1.2
  native_normal : ∀q, ((map q).2:ℝ) = (q.2:ℝ)/w
  height : ∀q, h ((map q).1.1:ℝ) + w*((map q).2:ℝ) = h (q.1.1:ℝ)
  axis : ∀q, (q.2:ℝ)=0 → ((map q).1.1:ℝ)=(q.1.1:ℝ) ∧ (map q).2=0

theorem exists_compensated_parameters {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (c : ℝ) (hd : deriv h c ≠ 0)
    (d : ℝ) (hdpos : 0 < d) (w : ℝ) (hw : 0 < w) (r : ℝ) :
    Nonempty (CompensatedParameters h c d w r) := by
  obtain ⟨Ψ,hread,e,he,hed,hrect,haxis⟩ :=
    exists_calibration_in_endpoint_window hh c hd d hdpos
  let ε : ℝ := min e (w/2)
  have hε : 0 < ε := lt_min he (half_pos hw)
  have hεe : ε ≤ e := min_le_left _ _
  have hεw : ε ≤ w/2 := min_le_right _ _
  have ht (q : InwardFootBox c ε r) : |(q.1.1:ℝ)-c| ≤ e := by
    apply (abs_le.mpr ?_).trans hεe
    constructor <;> linarith [q.1.1.property.1,q.1.1.property.2]
  have hν (q : InwardFootBox c ε r) : |(q.2:ℝ)| ≤ e := by
    rw [abs_of_nonneg q.2.property.1]
    exact q.2.property.2.trans hεe
  have hz (q : InwardFootBox c ε r) := hrect _ _ (ht q) (hν q)
  let L : InwardFootBox c ε r → BaseFootBox c d r × unitInterval := fun q =>
    ((⟨(Ψ ((q.1.1:ℝ),(q.2:ℝ))).1,by
      have hb := abs_lt.mp (hz q).2
      constructor <;> linarith [hb.1,hb.2]⟩,q.1.2),
      ⟨(q.2:ℝ)/w,⟨div_nonneg q.2.property.1 hw.le,
        (div_le_one hw).2 (q.2.property.2.trans (hεw.trans (by linarith)))⟩⟩)
  have hΨ : Continuous (fun q : InwardFootBox c ε r =>
      Ψ ((q.1.1:ℝ),(q.2:ℝ))) :=
    Ψ.toOpenPartialHomeomorph.continuousOn.comp_continuous (by fun_prop)
      (fun q => (hz q).1)
  have hL : Continuous L := by
    exact ((hΨ.fst.subtype_mk _).prodMk (continuous_snd.comp continuous_fst)).prodMk
      (((continuous_subtype_val.comp continuous_snd).div_const w).subtype_mk _)
  have hiL : Injective L := by
    intro q q' hqq
    have htime : (q.2:ℝ)/w=(q'.2:ℝ)/w :=
      congrArg (fun z : BaseFootBox c d r × unitInterval => (z.2:ℝ)) hqq
    have hνeq : (q.2:ℝ)=(q'.2:ℝ) := (div_left_inj' hw.ne').mp htime
    have hs : (Ψ ((q.1.1:ℝ),(q.2:ℝ))).1=
        (Ψ ((q'.1.1:ℝ),(q'.2:ℝ))).1 :=
      congrArg (fun z : BaseFootBox c d r × unitInterval => (z.1.1:ℝ)) hqq
    have heq : Ψ ((q.1.1:ℝ),(q.2:ℝ))=Ψ ((q'.1.1:ℝ),(q'.2:ℝ)) := by
      apply Prod.ext hs
      rw [(hread _ (hz q).1).1,(hread _ (hz q').1).1,hνeq]
    have hp := Ψ.toOpenPartialHomeomorph.injOn (hz q).1 (hz q').1 heq
    have hbase : (q.1.1:ℝ)=(q'.1.1:ℝ) := congrArg Prod.fst hp
    apply Prod.ext
    · exact Prod.ext (Subtype.ext hbase)
        (congrArg (fun z : BaseFootBox c d r × unitInterval => z.1.2) hqq)
    · exact Subtype.ext hνeq
  refine ⟨⟨ε,hε,hεe.trans_lt hed,hεw,Ψ,L,hL.isClosedEmbedding hiL,
    fun q => (hz q).1,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩⟩
  · intro q
    change h (Ψ ((q.1.1:ℝ),(q.2:ℝ))).1+w*((q.2:ℝ)/w)=h (q.1.1:ℝ)
    have hcancel : w*((q.2:ℝ)/w)=(q.2:ℝ) := by field_simp
    rw [hcancel]
    simpa only [(hread _ (hz q).1).1] using (hread _ (hz q).1).2
  · intro q hzero
    have ha := haxis (q.1.1:ℝ) (ht q)
    constructor
    · change (Ψ ((q.1.1:ℝ),(q.2:ℝ))).1=(q.1.1:ℝ)
      rw [hzero,ha]
    · apply Subtype.ext
      change (q.2:ℝ)/w=0
      rw [hzero,zero_div]

end Poincare4D.ActualHeightCompensatedFoot
