import InitialCocoreAxisTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical NNReal
namespace Poincare4D.ActualInitialCocoreAxis
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open EndRoundingSameCut PositiveConeGauge BoundedModelEndPair

/-- The chosen rectangle-to-ellipsoid gauge has this exact vector formula
on the whole physical zero-time axis, including its centre. -/
theorem gauge_axis {m : ℕ} (R h r : ℝ) (hR : 0<R) (hh : 0<h) (hr : 0<r)
    (v : EuclideanSpace ℝ (Fin m)) :
    gaugeHomeomorph R h r hR hh hr 1 (v,0)=((r/R) • v,0) := by
  by_cases hv : v=0
  · subst v
    simp only [show ((0:EuclideanSpace ℝ (Fin m)),(0:ℝ≥0))=0 from rfl,
      gaugeHomeomorph_apply,forward_zero,smul_zero]
  · have hvn : 0<‖v‖ := norm_pos_iff.mpr hv
    have hw : ((v,(0:ℝ≥0)):Cone m)≠0 := by
      intro hw
      exact hv (congrArg Prod.fst hw)
    have hf : factor R h r 1 (v,0)=r/R := by
      change (1-(1:ℝ))+(1:ℝ)*alpha R h r (v,0)=r/R
      simp only [sub_self,one_mul,zero_add,
        alpha,ite_eq_right hw,PositiveConeGauge.gauge,energy,NNReal.coe_zero,mul_zero,add_zero,
        zero_div,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg v),
        max_eq_left (div_nonneg (norm_nonneg v) hR.le)]
      field_simp [hvn.ne']
    change dilate (factor R h r 1 (v,0)) (v,0)=_
    rw [hf]
    apply Prod.ext
    · rfl
    · apply NNReal.eq
      change (r/R)^2*(0:ℝ)=0
      exact mul_zero _

/-- Cap transport preserves negative zero, because its genuine normalized
negative disk coordinate is zero; no general raw-negative invariance is used. -/
theorem capTransport_negative_zero {n k : ℕ} (hk : k≤n) (ε : ℝ) (hε : 0<ε)
    (j : PositiveCoordinates (n-k)≃ₜPositiveCoordinates (n-k))
    (z : filledCap hk ε) (hz : negPart hk z.val.1=0) :
    (capTransport hk ε hε j z).val=
      (recombine hk 0 (j (capPositive hk ε z)).1,((j (capPositive hk ε z)).2:ℝ)) := by
  change (recombine hk
      (capRadius ε (j (capPositive hk ε z)) •
        ((capRadius ε (capPositive hk ε z))⁻¹ • negPart hk z.val.1))
      (j (capPositive hk ε z)).1,((j (capPositive hk ε z)).2:ℝ))=_
  rw [hz,smul_zero,smul_zero]

/-- Exact chosen cap vector, not only its energy. -/
theorem comparisonCell_axis {n k : ℕ} (hk : k≤n) (ε R h r : ℝ)
    (hε : 0<ε) (hR : 0<R) (hh : 0<h) (hr : 0<r)
    (z : OriginalCap hk ε R h) (hn : negPart hk z.val.1=0) (ht : z.val.2=0) :
    comparisonCell hk ε R h r hε hR hh hr z=
      (recombine hk 0 ((r/R) • posPart hk z.val.1),0) := by
  let w : filledCap hk ε := ⟨z.val,⟨z.property.1,z.property.2.2.2⟩⟩
  change (capTransport hk ε hε (gaugeHomeomorph R h r hR hh hr 1) w).val=_
  rw [capTransport_negative_zero hk ε hε _ w hn]
  have hw : capPositive hk ε w=(posPart hk z.val.1,(0:ℝ≥0)) :=
    Prod.ext rfl (Subtype.ext ht)
  rw [hw,gauge_axis R h r hR hh hr]
  rfl

/-- The actual smooth cap is constant at negative squared radius zero. -/
theorem smoothCap_axis (ε r δ : ℝ) (hε : 0<ε) (hδ : 0<δ) (hδr : δ<r^2) :
    smoothCap ε r δ 0=r^2 :=
  smoothCap_lower hδ (by linarith)

/-- The final cone rounding is the identity on the entire negative-zero,
physical-zero-time axis. -/
theorem coneRound_axis {n k : ℕ} (hk : k≤n) (ε r δ : ℝ)
    (hε : 0<ε) (hr : 0<r) (hδ : 0<δ) (hδr : δ<r^2)
    (v : EuclideanSpace ℝ (Fin (n-k))) :
    coneRound hk ε r δ (recombine hk 0 v,0)=(recombine hk 0 v,0) := by
  have hr2 : r^2≠0 := (sq_pos_of_pos hr).ne'
  simp only [coneRound,modelSharpUnionRound,negPart_recombine,posPart_recombine,
    norm_zero,zero_pow (by decide : 2≠0),smoothCap_axis ε r δ hε hδ hδr,
    modelSharpUnionBound,zero_sub,max_eq_left (by nlinarith : -(2*ε)≤r^2),
    div_self hr2,Real.sqrt_one,one_smul,mul_zero]

end Poincare4D.ActualInitialCocoreAxis
