import B2SLowerPieceCutoff

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap
open OriginalCommonCalibratedPatch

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

abbrev room : Set (W U) := J.N ∩ S.f ⁻¹' Iio J.t₁

abbrev positiveRoom : Set (W U) := J.room ∩ B.pAxial ⁻¹' Ioi (0 : ℝ)

def cutoff (x : W U) : ℝ := commonHeightWeight J.t₁ J.t₂ (S.f x)

def weightP (x : W U) : ℝ := (1 - J.cutoff x) * J.χ x + J.cutoff x * A.weightP x

def weightQ (x : W U) : ℝ := J.cutoff x * A.weightQ x

def blend (p q : W U → ℝ) (x : W U) : ℝ := J.weightP x * p x + J.weightQ x * q x

abbrev axial := J.blend B.pAxial B.qCalibrated

abbrev quadratic (η : ℝ) := J.blend (B.pQuadratic η) (B.qQuadratic η)

omit [T2Space P] in
theorem open_room : IsOpen J.room :=
  J.open_N.inter (isOpen_Iio.preimage S.smooth.continuous)

omit [T2Space P] in
theorem room_in_piece_domain : J.room ⊆ B.lowerPieceDomain J.d :=
  fun _ hx => (J.N_safe hx.1).1

omit [T2Space P] in
theorem room_in_extended : J.room ⊆ B.lowerExtendedRoom :=
  J.room_in_piece_domain.trans (B.lowerPieceDomain_in_extended J.d)

omit [T2Space P] in
theorem open_positiveRoom : IsOpen J.positiveRoom :=
  (B.lower_piece_smooth.1.continuousOn.mono J.room_in_extended).isOpen_inter_preimage
    J.open_room isOpen_Ioi

omit [T2Space P] in
theorem switch_zero {x : W U} (hx : S.f x ≤ J.t₁) : J.cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (sub_nonneg.mpr J.order.2.2.1.le))

omit [T2Space P] in
theorem switch_one {x : W U} (hx : J.t₂ ≤ S.f x) : J.cutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (sub_pos.mpr J.order.2.2.1)).mpr (by linarith)

omit [T2Space P] in
theorem pure_weights {x : W U} (hx : x ∈ J.room) :
    J.weightP x = 1 ∧ J.weightQ x = 0 := by
  have hh : S.f x < J.t₁ := hx.2
  have hχ : J.χ x = 1 := J.χ_one hx.1
  simp [weightP,weightQ,J.switch_zero hh.le,hχ]

omit [T2Space P] in
theorem lower_blend_eq (p q : W U → ℝ) : EqOn (J.blend p q) p J.room :=
  fun _ hx => by simp [blend,(J.pure_weights hx).1,(J.pure_weights hx).2]

omit [T2Space P] in
theorem axial_eq {x : W U} (hx : x ∈ J.room) : J.axial x = B.pAxial x :=
  J.lower_blend_eq _ _ hx

omit [T2Space P] in
theorem quadratic_eq {x : W U} (hx : x ∈ J.room) (η : ℝ) : J.quadratic η x = B.pQuadratic η x :=
  J.lower_blend_eq _ _ hx

omit [T2Space P] in
theorem central_blend_eq (p q : W U → ℝ) : EqOn (J.blend p q) (A.blend p q) L.room := by
  intro x hx
  by_cases hh : J.t₂ ≤ S.f x
  · simp [blend,weightP,weightQ,J.switch_one hh,OriginalCommonBlendCutoffs.blend]
  · have ht : S.f x ≤ J.t₂ := le_of_not_ge hh
    have hxR := L.admitted hx
    have h1 : J.χ x = 1 := J.χ_one (J.central_low_in_N x hx ht)
    have hk := A.switch_zero (ht.trans J.order.2.2.2.le)
    obtain ⟨hp,hq⟩ := R.weights_exact hxR
    rw [hk,sub_zero] at hp
    rw [hk] at hq
    simp only [blend,weightP,weightQ,OriginalCommonBlendCutoffs.blend,h1,hp,hq,mul_one,mul_zero,zero_mul,add_zero]
    ring

omit [T2Space P] in
theorem smooth_lower (η : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ J.axial J.room ∧
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (J.quadratic η) J.room :=
  ⟨(B.lower_piece_smooth.1.mono J.room_in_extended).congr (J.lower_blend_eq _ _),
    ((B.lower_piece_smooth.2 η).mono J.room_in_extended).congr (J.lower_blend_eq _ _)⟩

theorem smooth_on_union (η : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ J.axial (J.room ∪ L.room) ∧
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (J.quadratic η) (J.room ∪ L.room) := by
  have gl {F : W U → ℝ} (h₁ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ F J.room)
      (h₂ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ F L.room) :
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ F (J.room ∪ L.room) := by
    intro x hx
    rcases hx with hx | hx
    · exact (h₁.contMDiffAt (J.open_room.mem_nhds hx)).contMDiffWithinAt
    · exact (h₂.contMDiffAt (L.open_room.mem_nhds hx)).contMDiffWithinAt
  exact ⟨gl (J.smooth_lower η).1 (L.axial_smooth.congr (J.central_blend_eq _ _)),
    gl (J.smooth_lower η).2 ((L.quadratic_smooth η).congr (J.central_blend_eq _ _))⟩

omit [T2Space P] in
theorem blend_zero_off_support (p q : W U → ℝ) {x : W U}
    (hx : x ∉ tsupport J.χ ∪ tsupport A.χ) : J.blend p q x = 0 := by
  have hJ := image_eq_zero_of_notMem_tsupport (fun h : x ∈ tsupport J.χ => hx (Or.inl h))
  have hA := image_eq_zero_of_notMem_tsupport (fun h : x ∈ tsupport A.χ => hx (Or.inr h))
  simp [blend,weightP,weightQ,OriginalCommonBlendCutoffs.weightP,OriginalCommonBlendCutoffs.weightQ,hJ,hA]

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
private theorem lower_rate_of_germ {F G : W U → ℝ} {x : W U}
    (he : F =ᶠ[𝓝 x] G) (V : (x : W U) → TangentSpace fiveModel x) :
    dfV fiveModel F V x = dfV fiveModel G V x := by
  unfold dfV
  rw [he.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)),he.eq_of_nhds]
  rfl

omit [T2Space P] in
theorem lower_rate_eq {x : W U} (hx : x ∈ J.room) (η : ℝ)
    (V : (x : W U) → TangentSpace fiveModel x) :
    dfV fiveModel (J.quadratic η) V x = dfV fiveModel (B.pQuadratic η) V x ∧
    dfV fiveModel J.axial V x = dfV fiveModel B.pAxial V x :=
  ⟨lower_rate_of_germ (eventuallyEq_of_mem (J.open_room.mem_nhds hx) (J.lower_blend_eq _ _)) V,
    lower_rate_of_germ (eventuallyEq_of_mem (J.open_room.mem_nhds hx) (J.lower_blend_eq _ _)) V⟩

theorem rate_signs {x : W U} (hx : x ∈ J.room) {η : ℝ} (hη : 0 < η) :
    0 ≤ dfV fiveModel (J.quadratic η) C.strip.V x ∧
    (dfV fiveModel (J.quadratic η) C.strip.V x = 0 ↔ B.pTransverseZero x) ∧
    (0 < dfV fiveModel (J.quadratic η) C.strip.V x ↔ ¬ B.pTransverseZero x) ∧
    (dfV fiveModel J.axial C.strip.V x < 0 ↔ 0 < B.pAxial x) ∧
    (dfV fiveModel J.axial C.strip.V x = 0 ↔ B.pAxial x = 0) ∧
    (0 < dfV fiveModel J.axial C.strip.V x ↔ B.pAxial x < 0) := by
  obtain ⟨hq,ha⟩ := J.lower_rate_eq hx η C.strip.V
  rw [hq,ha]
  obtain ⟨h₁,h₂,h₃⟩ := B.lower_piece_quadratic_rate_sign (J.room_in_extended hx) hη
  exact ⟨h₁,h₂,h₃,B.lower_piece_axial_sign (J.room_in_extended hx)⟩

theorem off_orbit_rates {x : W U} (hx : x ∈ J.room)
    (hΓ : x ∉ closure (range X.gamma)) {η : ℝ} (hη : 0 < η) :
    0 < dfV fiveModel (J.quadratic η) C.strip.V x ∨
      (dfV fiveModel (J.quadratic η) C.strip.V x = 0 ∧ 0 < dfV fiveModel J.axial C.strip.V x) := by
  obtain ⟨_,hz,hpos,_,_,hax⟩ := J.rate_signs hx hη
  by_cases h : B.pTransverseZero x
  · right
    refine ⟨hz.mpr h,hax.mpr (lt_of_not_ge fun ha => hΓ ?_)⟩
    have hδ : J.d ∈ Icc B.cp B.cq :=
      ⟨J.d_order.1.le,J.d_order.2.le.trans (L.order.2.1.trans
        (A.order.2.2.1.trans (A.order.2.2.2.1.trans A.order.2.2.2.2))).le⟩
    have he := (B.lower_piece_axis_iff hδ J.d_native (J.room_in_piece_domain hx)).mp ⟨h,ha⟩
    rw [crossing_closure_range X]
    exact he.elim Or.inl (fun hp => Or.inr (Or.inl hp))
  · exact Or.inl (hpos.mpr h)

theorem crossing_values {x : W U} (hx : x ∈ J.room)
    (hΓ : x ∈ closure (range X.gamma)) (η : ℝ) :
    J.axial x = Real.sqrt (2 * (S.f x - S.f C.p)) ∧ J.quadratic η x = 0 := by
  have h : x ∈ range X.gamma ∪ {C.p} := by
    rw [crossing_closure_range X] at hΓ
    rcases hΓ with hΓ | hΓ
    · exact Or.inl hΓ
    · rcases (show x = C.p ∨ x = C.q by simpa only [mem_insert_iff,mem_singleton_iff] using hΓ)
        with hp | rfl
      · exact Or.inr hp
      · have h : S.f C.q < A.lo := (J.N_safe hx.1).2.2.2
        exact False.elim (lt_irrefl _ (h.trans ((A.order.2.2.1.trans
          (A.order.2.2.2.1.trans A.order.2.2.2.2)).trans B.upper.cut_lt)))
  rw [J.axial_eq hx,J.quadratic_eq hx η]
  exact B.lower_endpoint_values (J.room_in_extended hx) h η

theorem lower_combined_derivative {x : W U} (hx : x ∈ J.room) (η μ : ℝ) :
    ∃ v : TangentSpace fiveModel x,
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.pRead x v = lowerAxialVector B.lower ∧
      mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => J.quadratic η y + μ * J.axial y) x v = μ := by
  obtain ⟨v,hv,hB⟩ := B.lower_piece_axial_direction (J.room_in_extended hx) η μ
  have hev : (fun y => J.quadratic η y + μ * J.axial y) =ᶠ[𝓝 x] B.pBranch η μ := by
    filter_upwards [J.open_room.mem_nhds hx] with y hy
    rw [J.axial_eq hy,J.quadratic_eq hy η]
    rfl
  refine ⟨v,hv,?_⟩
  rw [hev.mfderiv_eq,hev.eq_of_nhds]
  exact hB

theorem lower_combined_nonzero {x : W U} (hx : x ∈ J.room) (η : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => J.quadratic η y + μ * J.axial y) x ≠ 0 := by
  obtain ⟨v,_,hv⟩ := J.lower_combined_derivative hx η μ
  intro h
  have hh := DFunLike.congr_fun h v
  change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => J.quadratic η y + μ * J.axial y) x v) = 0 at hh
  exact hμ.ne' (hv.symm.trans hh)

end OriginalLowerLyapunovPiece
end Poincare4D.B2S
