import R11FShadowBridge

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace ReferenceWhitneyIsotopy
open scoped ContinuousMap

private def centeredAtlas (M : FittedAmbientModel) :
    RelativeProductAtlas (1/2 : ℝ) (1/2 : ℝ) M.localModel.marked.returnedProduct
      M.localModel.marked.coreShadow.glue modelD modelA (whitneyPt 4 (-1)) (whitneyPt 4 1) where
  localCharts := CompatibleCharts.singleton (Homeomorph.refl Standard).toOpenPartialHomeomorph
  η := M.η
  positive := M.positive
  room := fun _ _ => mem_iUnion.mpr ⟨0,mem_univ _⟩
  param := M.localModel.marked.param.toOpenPartialHomeomorph
  domain := subset_univ _
  in_room := by
    change MapsTo M.localModel.marked.param (disk (2*(1/2 : ℝ)) ×ˢ disk (1/2 : ℝ)) _
    simpa [show (2 * (1/2 : ℝ)) = 1 by norm_num] using M.product_room
  normal := fun z w _ => M.localModel.marked.normal_read z w
  disk_read := by
    simpa [show (2 * (1/2 : ℝ)) = 1 by norm_num] using M.localModel.marked.body_read
  d_read := fun _ _ _ => Iff.rfl
  a_read := fun _ _ _ => Iff.rfl
  first := fun _ _ => rfl
  second := fun _ _ => rfl
  return_read := fun _ z _ => (M.localModel.marked.returned_read z).symm
  center_read := fun _ z _ => (M.glued_center z).symm

/-- Both ends keep an open collar and miss a nonempty middle. The linked
patch covers that gap in the same marked product. -/
theorem reference_shadowLink_with_gap :
    ∃ M : FittedAmbientModel,
      ∃ K : RelativePhaseRead (1/2 : ℝ) (1/2 : ℝ) M.localModel.marked.returnedProduct
        M.localModel.marked.coreShadow.glue modelD modelA,
      ∃ (E : AnnularCalibration (by norm_num) K.seamGauge K.outerGauge)
        (U : MarkedOpenEnds (1/2 : ℝ) (1/2 : ℝ) M.localModel.marked.returnedProduct
          M.localModel.marked.coreShadow.glue modelD modelA (whitneyPt 4 (-1)) (whitneyPt 4 1))
        (H : MarkedShadowLink U K (by norm_num) E),
      ChartReadsCalibration K (by norm_num) E H.atlas ∧
      ∃ p ∈ whitneyDom 4 U.reference.η,
        (∀ i, p ∉ (U.charts.patch i).source) ∧
        p ∈ (referenceShadowPatch U.reference K (by norm_num) E).source := by
  obtain ⟨M⟩ := fittedAmbientModel_nonempty
  have hpos : (0 : ℝ) < 1/2 := by norm_num
  let T := centeredAtlas M
  let K := phaseReadOfAtlas T hpos hpos
  let E : AnnularCalibration hpos K.seamGauge K.outerGauge :=
    ⟨ContinuousMap.const _ 1,fun z => (phaseReadOfAtlas_seam T hpos hpos z).symm,
      fun z => (phaseReadOfAtlas_outer T hpos hpos z).symm⟩
  let P := M.localModel.marked.param
  let V : MarkedReferenceCoordinates (1/2 : ℝ) (1/2 : ℝ) :=
    ⟨T.param,T.η,T.positive,T.domain,T.in_room,T.normal,T.disk_read⟩
  let bands : Set Standard := {x | ‖(P.symm x).1‖ < 5/8} ∪ {x | 7/8 < ‖(P.symm x).1‖}
  have hbands : IsOpen bands :=
    (isOpen_Iio.preimage (continuous_fst.comp P.symm.continuous).norm).union
      (isOpen_Ioi.preimage (continuous_fst.comp P.symm.continuous).norm)
  let e := (Homeomorph.refl Standard).toOpenPartialHomeomorph.restrOpen bands hbands
  have heSource : e.source = bands := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact univ_inter _
  have him : ∀ x, x ∈ T.adapted.chart.source :=
    fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩
  have hT : ∀ x, T.adapted.chart x = x :=
    fun x => T.localCharts.paste_eq 0 (mem_univ x)
  have reads (f : OpenPartialHomeomorph Standard Standard) (hf : ∀ x ∈ f.source, f x = x) :
      MarkedPatchReads V M.localModel.marked.returnedProduct M.localModel.marked.coreShadow.glue
        modelD modelA (whitneyPt 4 (-1)) (whitneyPt 4 1) f := by
    exact
      { d_read := fun x hx => by rw [hf x hx]
        a_read := fun x hx => by rw [hf x hx]
        first := fun hx => hf _ hx
        second := fun hx => hf _ hx
        return_read := fun z hz => by
          rw [hf _ hz]
          exact (M.localModel.marked.returned_read z).symm
        center_read := fun z hz => by
          rw [hf _ hz]
          exact (M.glued_center z).symm }
  let U : MarkedOpenEnds (1/2 : ℝ) (1/2 : ℝ) M.localModel.marked.returnedProduct
      M.localModel.marked.coreShadow.glue modelD modelA (whitneyPt 4 (-1)) (whitneyPt 4 1) :=
    ⟨V,CompatibleCharts.singleton e,fun _ => reads e (fun _ _ => rfl)⟩
  have hrot {x : ℂ × ℂ} (hx : x.1 ≠ 0) : E.openRotation x = x := by
    change (x.1,(dite (x.1 ≠ 0) (fun _ => ((1 : Circle) : ℂ)) (fun _ => 1))*x.2) = x
    rw [dif_pos hx,Circle.coe_one,one_mul]
  have hsrc (x : Standard) :
      x ∈ (referenceShadowPatch V K hpos E).source ↔ (P.symm x).1 ≠ 0 := by
    rw [referenceShadowPatch,OpenPartialHomeomorph.trans_source,RelativePhaseRead.calibratedOpenPatch,
      OpenPartialHomeomorph.trans_source]
    constructor
    · intro hx
      exact hx.2.1
    · intro hx
      refine ⟨mem_univ _,hx,?_⟩
      change E.openRotation (P.symm x) ∈ (T.param.trans T.adapted.chart).source
      rw [hrot hx,OpenPartialHomeomorph.trans_source]
      exact ⟨mem_univ _,him _⟩
  have hforward (x : Standard) (hx : x ∈ (referenceShadowPatch V K hpos E).source) :
      referenceShadowPatch V K hpos E x = x := by
    change T.adapted.chart (P (E.openRotation (P.symm x))) = x
    rw [hrot ((hsrc x).mp hx),P.apply_symm_apply,hT]
  have hbackward (y : Standard) (hy : y ∈ (referenceShadowPatch V K hpos E).target) :
      (referenceShadowPatch V K hpos E).symm y = y :=
    (hforward _ ((referenceShadowPatch V K hpos E).map_target hy)).symm.trans
      ((referenceShadowPatch V K hpos E).right_inv hy)
  let J : MarkedShadowLink U K hpos E :=
    { full_tube := fun z w => by
        change (z.val,w.val) ∈ (T.param.trans T.adapted.chart).source
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_univ _,him _⟩
      room := fun x _ => by
        by_cases hz : (P.symm x).1 = 0
        · apply Or.inr
          apply mem_iUnion.mpr
          refine ⟨0,?_⟩
          change x ∈ e.source
          rw [heSource]
          apply Or.inl
          change ‖(P.symm x).1‖ < 5/8
          rw [hz,norm_zero]
          norm_num
        · exact Or.inl ((hsrc x).mpr hz)
      reads := reads _ hforward
      forward := fun _ x hx _ => hforward x hx
      backward := fun _ y hy _ => hbackward y hy }
  refine ⟨M,K,E,U,J,J.calibrated, P ((3/4 : ℝ),(0 : ℂ)),?_,?_,?_⟩
  · apply V.in_room
    constructor <;> rw [mem_closedBall_zero_iff] <;> norm_num [Complex.norm_real]
  · intro i
    change P ((3/4 : ℝ),(0 : ℂ)) ∉ e.source
    rw [heSource]
    change ¬ (‖(P.symm (P ((3/4 : ℝ),(0 : ℂ)))).1‖ < 5/8 ∨
      7/8 < ‖(P.symm (P ((3/4 : ℝ),(0 : ℂ)))).1‖)
    rw [P.symm_apply_apply]
    norm_num [Complex.norm_real]
  · apply (hsrc _).mpr
    rw [P.symm_apply_apply]
    norm_num

end Poincare4D.R11F
