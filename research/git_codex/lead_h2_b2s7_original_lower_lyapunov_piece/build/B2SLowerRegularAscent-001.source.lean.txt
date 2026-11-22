import B2SLowerCentralAscent

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap
open OriginalCommonCalibratedPatch UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X} {A : OriginalCommonBlendCutoffs B}
  {R : OriginalCommonCalibratedPatch A} {L : OriginalCentralLyapunovPatch R}

namespace OriginalLowerLyapunovPiece

variable (J : OriginalLowerLyapunovPiece L)

private theorem lower_height_derivative {x : W U} (hx : x ∈ B.lowerExtendedRoom)
    (v : TangentSpace fiveModel x) :
    (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v) =
      fderiv ℝ (morseNormalForm (lowerChart C).hk (S.f C.p)) (B.pRead x)
        (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.pRead x v) := by
  have hN := (isOpen_lowerExtendedModelDomain C B.lower.sectionData.radius_le).mem_nhds hx
  have hg := (B.lower.extension_smooth.contMDiffAt hN).mdifferentiableAt (by simp)
  have he : S.f =ᶠ[𝓝 x] morseNormalForm (lowerChart C).hk (S.f C.p) ∘ B.pRead :=
    eventuallyEq_of_mem hN (fun y hy => (B.lower.extension_height y hy).symm)
  have hd := ModelField.hasFDerivAt_nf (lowerChart C).hk (S.f C.p) (B.pRead x)
  rw [hd.fderiv]
  exact DFunLike.congr_fun ((hd.hasMFDerivAt.comp x hg.hasMFDerivAt).congr_of_eventuallyEq_abuse he).mfderiv v

set_option backward.isDefEq.respectTransparency false in
/-- On the positive lower room away from the closed orbit, correct the
original strip direction by the actual axial chart lift to stay on old height. -/
theorem lower_oldLevel_ascent {x : W U} (hx : x ∈ J.positiveRoom)
    (hΓ : x ∉ closure (range X.gamma)) {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ) :
    ∃ v ∈ oldHeightKernel S x,
      (0 : ℝ) < (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ)
        (fun y => J.quadratic η y + μ * J.axial y) x v) := by
  let a := B.pAxial x
  have ha : 0 < a := hx.2
  let d := lowerChart C
  let y := B.pRead x
  let θ := ModelField.theta d.r₀ y
  let m := morseNorm 5 y ^ 2
  let Df : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x
  let DG : TangentSpace fiveModel x →L[ℝ] ℝ :=
    mfderiv fiveModel 𝓘(ℝ,ℝ) (fun z => J.quadratic η z + μ * J.axial z) x
  let V := C.strip.V x
  obtain ⟨w,hw,hwG⟩ := J.lower_combined_derivative hx.1 η μ
  have hExt := J.room_in_extended hx.1
  have hwF : Df w = a := by
    change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x w) = a
    rw [lower_height_derivative hExt w, hw, ModelField.fderiv_nf_apply,
      lowerAxialVector, ModelField.negPart_recombine,ModelField.posPart_recombine,
      inner_zero_right,sub_zero]
    rfl
  have hVF : Df V = -(θ * m) := by
    change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x (C.strip.V x)) = _
    rw [lower_height_derivative hExt, B.lower.extension_field x hExt, ModelField.fderiv_nf_modelField]
  have hVm : DG V = dfV fiveModel (J.quadratic η) C.strip.V x - μ * (θ * a) := by
    have hN := J.open_room.mem_nhds hx.1
    have hp := ((J.smooth_lower η).2.contMDiffAt hN).mdifferentiableAt (by simp)
    have hq := ((J.smooth_lower η).1.contMDiffAt hN).mdifferentiableAt (by simp)
    have h := DFunLike.congr_fun (hp.hasMFDerivAt.add (hq.hasMFDerivAt.const_smul μ)).mfderiv V
    simp only [add_apply,smul_apply,smul_eq_mul] at h
    have hr : dfV fiveModel J.axial C.strip.V x = -(θ * a) :=
      (J.lower_rate_eq hx.1 η C.strip.V).2.trans (B.lower_piece_axial_rate hExt)
    change DG V = dfV fiveModel (J.quadratic η) C.strip.V x +
      μ * dfV fiveModel J.axial C.strip.V x at h
    rw [hr] at h
    linarith only [h]
  have hθ : 0 < θ := ModelField.theta_pos d.hr₀ y
  have hma : a ^ 2 ≤ m := by
    have hinner := real_inner_le_norm (posPart d.hk y) (lowerDirection X B.lower.tail.T)
    rw [B.lower.tail.direction_unit,mul_one] at hinner
    change a ≤ ‖posPart d.hk y‖ at hinner
    have hp := pow_le_pow_left₀ ha.le hinner 2
    change a ^ 2 ≤ morseNorm 5 y ^ 2
    rw [morseNorm_sq_eq_negPart_add_posPart d.hk]
    linarith only [hp,sq_nonneg ‖negPart d.hk y‖]
  let α := θ * m / a
  have hα : θ * a ≤ α := (le_div_iff₀ ha).mpr (by
    calc
      θ * a * a = θ * a ^ 2 := by ring
      _ ≤ θ * m := mul_le_mul_of_nonneg_left hma hθ.le)
  have hd : J.d ∈ Icc B.cp B.cq := ⟨J.d_order.1.le,J.d_order.2.le.trans (L.order.2.1.trans
    (A.order.2.2.1.trans (A.order.2.2.2.1.trans A.order.2.2.2.2))).le⟩
  have hTrans : ¬ B.pTransverseZero x := fun h => hΓ (by
    have he := (B.lower_piece_axis_iff hd J.d_native (J.room_in_piece_domain hx.1)).mp ⟨h,ha.le⟩
    rw [crossing_closure_range X]
    exact he.elim Or.inl (fun hp => Or.inr (Or.inl hp)))
  have hQ := (J.rate_signs hx.1 hη).2.2.1.mpr hTrans
  refine ⟨V + α • w,?_,?_⟩
  · change Df (V + α • w) = 0
    rw [map_add,map_smul,hVF,hwF]
    change -(θ * m) + α * a = 0
    rw [show α * a = θ * m from div_mul_cancel₀ _ ha.ne',neg_add_cancel]
  · change 0 < DG (V + α • w)
    have hG : DG w = μ := hwG
    rw [map_add,map_smul,hVm,hG]
    change 0 < dfV fiveModel (J.quadratic η) C.strip.V x - μ * (θ * a) + α * μ
    have hm := mul_le_mul_of_nonneg_left hα hμ
    linarith only [hQ,hm]

/-- The support of any two branches with the lower-extended blend stays
inside the existing cancellation room. -/
theorem blend_compact_safe (p q : W U → ℝ) :
    HasCompactSupport (J.blend p q) ∧ tsupport (J.blend p q) ⊆ originalCancellationRoom D := by
  have hsub : tsupport (J.blend p q) ⊆ tsupport J.χ ∪ tsupport A.χ := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x hx
    by_contra h
    exact hx (J.blend_zero_off_support p q h)
  refine ⟨(J.χ_compact.union A.χ_compact).of_isClosed_subset (isClosed_tsupport _) hsub, ?_⟩
  exact hsub.trans (union_subset (fun _ hx => (J.χ_support hx).2.1)
    (fun _ hx => (B.domain_safe (A.χ_support hx)).1.1))

theorem central_rate_signs {x : W U} (hx : x ∈ L.room) {η : ℝ} (hη : η ∈ Ioc 0 L.η₀) :
    dfV fiveModel J.axial C.strip.V x < 0 ∧
    (0 < dfV fiveModel (J.quadratic η) C.strip.V x ↔ x ∉ range X.gamma) ∧
    (dfV fiveModel (J.quadratic η) C.strip.V x = 0 ↔ x ∈ range X.gamma) := by
  have hrate (p q : W U → ℝ) :
      dfV fiveModel (J.blend p q) C.strip.V x = dfV fiveModel (A.blend p q) C.strip.V x := by
    have he := eventuallyEq_of_mem (L.open_room.mem_nhds hx) (J.central_blend_eq p q)
    unfold dfV
    rw [he.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)),he.eq_of_nhds]
    rfl
  change dfV fiveModel (J.blend B.pAxial B.qCalibrated) C.strip.V x < 0 ∧
    (0 < dfV fiveModel (J.blend (B.pQuadratic η) (B.qQuadratic η)) C.strip.V x ↔ x ∉ range X.gamma) ∧
    (dfV fiveModel (J.blend (B.pQuadratic η) (B.qQuadratic η)) C.strip.V x = 0 ↔ x ∈ range X.gamma)
  rw [hrate,hrate]
  exact L.rate_signs hx hη

end OriginalLowerLyapunovPiece
end Poincare4D.B2S
