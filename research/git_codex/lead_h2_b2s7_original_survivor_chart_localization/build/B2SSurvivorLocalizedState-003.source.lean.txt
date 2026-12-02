import B2SSurvivorChartScaleFamily

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeRelativeCancelTransit

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}
  {c : SourceData fiveModel S.f C.a C.b}

namespace OriginalSurvivorChartScaleFamily
variable (F : OriginalSurvivorChartScaleFamily C) (T : Transit c)
  {p : W U} (hp : p ∈ Crit S \ {C.p,C.q})

omit [T2Space P] in
theorem image_off_closed_strip (y : Fin 5 → ℝ) (hy : ‖y‖ ≤ (F.chart p hp).R) :
    S.f ((F.chart p hp).χ y) ∉ Icc C.a C.b :=
  (F.room_safe ⟨p,hp⟩ (F.image_in p hp (mem_image_of_mem _ (by
    rwa [Metric.mem_closedBall,dist_zero_right])))).2

omit [T2Space P] in
theorem factor_eq_one {x : W U} (hx : x ∉ tsupport (fun y => F.factor y - 1)) :
    F.factor x = 1 :=
  sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport
    (f := fun y => F.factor y - 1) hx)

/-- Same restricted original chart map for the calibrated height. The
new chart image lies on the fixed side of the original strip. -/
def calibratedChart : MorseNormalChart fiveModel (calibrated T) p := by
  let d := F.chart p hp
  have hn : S.f p ∉ Ioo C.a C.b := fun h =>
    (original_surviving_critical_center_outside_closed_strip (C := C) hp).elim
      (fun l => l.not_ge h.1.le) (fun u => u.not_ge h.2.le)
  have hg := original_calibrated_germ_of_off_band T hn
  refine {
    k := d.k, hk := d.hk
    hkidx := (MonotoneShift.morseIndex_congr_nhds (I := fiveModel) hg).trans d.hkidx
    χ := d.χ, R := d.R, R' := d.R', r₀ := d.r₀
    hr₀ := d.hr₀, hr₀R := d.hr₀R, hRR' := d.hRR', hχ0 := d.hχ0
    hball := d.hball, hsrc := d.hsrc, hχ := d.hχ, hχsymm := d.hχsymm
    hnorm := ?_ }
  intro y hy
  have hout := F.image_off_closed_strip hp y ((morseNorm_piNorm_le y).trans hy)
  rw [calibrated_of_notMem T (fun h => hout (Ioo_subset_Icc_self h)),
    calibrated_of_notMem T hn]
  exact d.hnorm y hy

end OriginalSurvivorChartScaleFamily

/-- The identical original ascent transit gives an actual same-carrier
state once only the surviving centers are disjoint from the prescribed
collar closure. Its final field has the correctly re-normalized local
models on the smaller original chart maps. -/
theorem exists_survivorLocalized_ascent_cancellation (X : OneCrossing C)
    (A : OriginalSupportedAscentField C K O L) (T : Transit c)
    (hfield : T.cancellationField = A.field)
    (hroom : originalCalibratedHeightSupport T ⊆ originalCancellationRoom D)
    (hmark : Disjoint (Crit S \ {C.p,C.q}) (closure D.N)) :
    Nonempty (OriginalSupportedAscentCancellation A T) := by
  let E := originalCalibratedHeightSupport T
  let G := originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b
  have hec := originalCalibratedHeightSupport_compact A T hfield
  have hE : E ⊆ G := subset_inter hroom (originalCalibratedHeightSupport_in_open_strip A T hfield)
  have hG : IsOpen G := (isOpen_interior.sdiff isClosed_closure).inter
    (isOpen_Ioo.preimage S.smooth.continuous)
  obtain ⟨J⟩ := exists_originalFieldSplice hec hG hE
  obtain ⟨F⟩ := exists_originalSurvivorChartScaleFamily C hmark
  let V₀ := J.field S.V A.field
  let V₁ : OriginalNativeField U := fun x => F.factor x • V₀ x
  let H := J.changeSupport ∪ tsupport (fun x => F.factor x - 1)
  have hHc : IsCompact H := J.compact.union F.compact
  have hHr : H ⊆ originalCancellationRoom D :=
    union_subset (J.support_in.trans inter_subset_left) (F.support_in.trans inter_subset_left)
  have hHs : InteriorSupport Z D H :=
    ⟨hHc,fun _ hx => ⟨(hHr hx).1,fun hn => (hHr hx).2 (subset_closure hn)⟩⟩
  have hEsub : E ⊆ H := J.core_in_support.trans subset_union_left
  have hf : EqOn (calibrated T) S.f Eᶜ := original_calibrated_eq_off_heightSupport T
  have hfH : EqOn (calibrated T) S.f Hᶜ := fun x hx => hf (fun h => hx (hEsub h))
  have hvH (x : W U) (hx : x ∉ H) : V₁ x = S.V x := by
    change F.factor x • J.field S.V A.field x = S.V x
    rw [F.factor_eq_one (fun h => hx (Or.inr h)),one_smul,
      J.field_outer S.V A.field (fun h => hx (Or.inl h))]
  have hcrit : originalHeightCrit (Z := Z) (calibrated T) = Crit S \ {C.p,C.q} :=
    original_calibrated_critical_set T X
  have hsurv {x : W U} (hx : x ∈ originalHeightCrit (Z := Z) (calibrated T)) :
      x ∈ Crit S \ {C.p,C.q} := hcrit ▸ hx
  have hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (calibrated T) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := nativeModel) fiveCoordinates).mp (calibrated_contMDiff T)
  have hd (x : W U) (hx : x ∈ G) : dfV fiveModel (calibrated T) A.field x < 0 := by
    rw [← hfield]
    exact original_calibrated_transit_negative T hx.2
  have oldGerm {x : W U} (hx : x ∈ Crit S \ {C.p,C.q}) :
      calibrated T =ᶠ[𝓝 x] S.f :=
    original_calibrated_germ_of_off_band T (fun h =>
      (original_surviving_critical_center_outside_closed_strip (C := C) hx).elim
        (fun r => r.not_ge h.1.le) (fun r => r.not_ge h.2.le))
  have hjoint : ∃ M, InteriorSupport Z D M ∧ EqOn (calibrated T) D.base Mᶜ ∧
      ∀ x, x ∉ M → V₁ x = D.Vref x := by
    obtain ⟨M,hM,hMf,hMv⟩ := S.joint_support
    refine ⟨M ∪ H,⟨hM.1.union hHs.1,union_subset hM.2 hHs.2⟩,?_,?_⟩
    · intro x hx
      exact (hfH (fun h => hx (Or.inr h))).trans (hMf (fun h => hx (Or.inl h)))
    · intro x hx
      exact (hvH x (fun h => hx (Or.inr h))).trans (hMv x (fun h => hx (Or.inl h)))
  have hV₀smooth : originalFieldSmooth V₀ := J.field_smooth S.V A.field S.V_smooth A.smooth
  have hV₁smooth : originalFieldSmooth V₁ := by
    exact ContMDiff.smul_section (I := fiveModel) (F := Fin 5 → ℝ)
      (V := fun x : W U => TangentSpace fiveModel x) (f := F.factor) (s := V₀)
      F.smooth hV₀smooth
  have hV₁neg (x : W U) (hx : x ∈ Z.carrier)
      (hxc : ¬ IsCriticalPointAt nativeModel (calibrated T) x) :
      dfV fiveModel (calibrated T) V₁ x < 0 := by
    have hneg : dfV fiveModel (calibrated T) V₀ x < 0 :=
      calibratedSplice_negative J hec.isClosed hf hd hx hxc
    have he := original_rate_of_positive_smul (calibrated T) (V := V₁) (V₀ := V₀)
      (x := x) (a := F.factor x) rfl
    rw [he]
    exact mul_neg_of_pos_of_neg (F.positive x) hneg
  have hmodel (p : W U) (h : p ∈ Crit S \ {C.p,C.q}) (y : Fin 5 → ℝ)
      (hy : ‖y‖ < (F.calibratedChart T h).r₀) :
      let d := F.calibratedChart T h
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y) (V₁ (d.χ y)) =
        ModelField.modelField d.k d.r₀ y := by
    let d := F.chart p h
    change ‖y‖ < d.r₀ at hy
    have hyR : ‖y‖ ≤ d.R := by linarith [d.hr₀R,d.hr₀]
    have hout := F.image_off_closed_strip h y hyR
    have hv₀ : V₀ (d.χ y) = S.V (d.χ y) :=
      J.field_outer S.V A.field (fun hJ => hout (Ioo_subset_Icc_self (J.support_in hJ).2))
    change mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y)
      (F.factor (d.χ y) • V₀ (d.χ y)) = ModelField.modelField d.k d.r₀ y
    rw [hv₀]
    exact F.model p h y hy
  let S' : MorseState D := {
    f := calibrated T
    smooth := hg
    fixed := fun x hx => (hfH (fun h => (hHr h).2 (subset_closure hx))).trans (S.fixed hx)
    range := original_calibrated_range T
    critical := S.critical.subset (fun _ hx => (hsurv hx).1)
    nondegenerate := fun x hx hc =>
      (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds (oldGerm (hsurv ⟨hx,hc⟩))).2
        (S.nondegenerate x hx (hsurv ⟨hx,hc⟩).1.2)
    critical_interior := fun x hx hc => S.critical_interior x hx (hsurv ⟨hx,hc⟩).1.2
    support := hjoint.imp fun _ h => ⟨h.1,h.2.1⟩
    V := V₁
    V_smooth := hV₁smooth
    V_fixed := fun x hx => (hvH x (fun h => (hHr h).2 (subset_closure hx))).trans (S.V_fixed x hx)
    negative := hV₁neg
    chart := fun x hx hc => F.calibratedChart T (hsurv ⟨hx,hc⟩)
    model := fun p hp hcp y hy => hmodel p (hsurv ⟨hp,hcp⟩) y hy
    joint_support := hjoint }
  refine ⟨⟨S',H,hHs,hHr,rfl,hcrit,?_,?_,?_⟩⟩
  · intro x hx
    exact MonotoneShift.morseIndex_congr_nhds (I := nativeModel) (oldGerm (hsurv hx))
  · intro x hx
    have hn := hHc.isClosed.isOpen_compl.mem_nhds hx
    exact ⟨eventuallyEq_of_mem hn hfH,eventuallyEq_of_mem hn (fun y hy => hvH y hy)⟩
  · intro x hx
    have hstrip := (isOpen_Ioo.preimage S.smooth.continuous).mem_nhds (hE hx).2
    filter_upwards [hstrip,J.inner_germ S.V A.field hx] with y hs hy
    have hh : y ∉ tsupport (fun z => F.factor z - 1) := fun h =>
      (F.support_in h).2 (Ioo_subset_Icc_self hs)
    change F.factor y • V₀ y = A.field y
    rw [F.factor_eq_one hh,one_smul]
    exact hy

end Poincare4D.B2S
