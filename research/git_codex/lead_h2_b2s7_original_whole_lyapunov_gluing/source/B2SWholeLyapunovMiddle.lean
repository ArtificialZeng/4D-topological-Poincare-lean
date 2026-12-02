import B2SWholeLyapunovRooms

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

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C} {B : OriginalCommonRegularTube X}
  {A : OriginalCommonBlendCutoffs B} {R : OriginalCommonCalibratedPatch A}
  {L : OriginalCentralLyapunovPatch R}

namespace WholeLyapunov

omit [T2Space P] in
theorem germ_rate {F G : W U → ℝ} {x : W U} (he : F =ᶠ[𝓝 x] G) :
    dfV fiveModel F C.strip.V x = dfV fiveModel G C.strip.V x := by
  unfold dfV
  rw [he.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)),he.eq_of_nhds]
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem germ_nonzero {F G : W U → ℝ} {x : W U} (he : F =ᶠ[𝓝 x] G)
    (hG : mfderiv fiveModel 𝓘(ℝ,ℝ) G x ≠ 0) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) F x ≠ 0 := by
  intro h
  apply hG
  ext v
  have hv := DFunLike.congr_fun (he.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ))) v
  rw [h] at hv
  exact hv.symm

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem pair_germ {F G F' G' : W U → ℝ} {x : W U} (hF : F =ᶠ[𝓝 x] F')
    (hG : G =ᶠ[𝓝 x] G') (μ : ℝ) :
    (fun y => F y + μ * G y) =ᶠ[𝓝 x] (fun y => F' y + μ * G' y) := by
  filter_upwards [hF,hG] with y hy hz
  rw [hy,hz]

omit [T2Space P] in
theorem sum_rate {F G : W U → ℝ} {x : W U}
    (hF : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) F x)
    (hG : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) G x) (μ : ℝ) :
    dfV fiveModel (fun y => F y + μ * G y) C.strip.V x =
      dfV fiveModel F C.strip.V x + μ * dfV fiveModel G C.strip.V x := by
  have hg : HasMFDerivAt fiveModel 𝓘(ℝ,ℝ) (fun y => μ * G y) x
      (μ • mfderiv fiveModel 𝓘(ℝ,ℝ) G x) := hG.hasMFDerivAt.const_smul μ
  have hm := (hF.hasMFDerivAt.add hg).mfderiv
  change mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => F y + μ * G y) x = _ at hm
  unfold dfV
  rw [hm]
  rfl

omit [T2Space P] in
theorem central_pure_lower (J : OriginalLowerLyapunovPiece L) {x : W U}
    (hx : x ∈ L.room) (hh : S.f x < A.lo) (η μ : ℝ) :
    (fun y => J.quadratic η y + μ * J.axial y) =ᶠ[𝓝 x] B.pBranch η μ := by
  have hn := (isOpen_Iio.preimage S.smooth.continuous).mem_nhds
    (show x ∈ S.f ⁻¹' Iio A.lo from hh)
  filter_upwards [L.open_room.mem_nhds hx,hn] with y hy hs
  have hq := J.central_blend_eq (B.pQuadratic η) (B.qQuadratic η) hy
  have ha := J.central_blend_eq B.pAxial B.qCalibrated hy
  have ⟨hp,hq'⟩ := R.weights_exact (L.admitted hy)
  have hzero := A.switch_zero (show S.f y ≤ A.lo from hs.le)
  rw [hzero,sub_zero] at hp
  rw [hzero] at hq'
  change J.quadratic η y = A.centralQuadratic η y at hq
  change J.axial y = A.centralAxial y at ha
  rw [hq,ha]
  change A.weightP y * B.pQuadratic η y + A.weightQ y * B.qQuadratic η y +
      μ * (A.weightP y * B.pAxial y + A.weightQ y * B.qCalibrated y) = _
  simp only [hp,hq',one_mul,zero_mul,add_zero,
    OriginalCommonRegularTube.pBranch]

omit [T2Space P] in
theorem central_pure_upper (J : OriginalLowerLyapunovPiece L) {x : W U}
    (hx : x ∈ L.room) (hh : A.hi < S.f x) (η μ : ℝ) :
    (fun y => J.quadratic η y + μ * J.axial y) =ᶠ[𝓝 x] qProfilePotential B.upper η μ := by
  have hn := (isOpen_Ioi.preimage S.smooth.continuous).mem_nhds
    (show x ∈ S.f ⁻¹' Ioi A.hi from hh)
  filter_upwards [L.open_room.mem_nhds hx,hn] with y hy hs
  have hq := J.central_blend_eq (B.pQuadratic η) (B.qQuadratic η) hy
  have ha := J.central_blend_eq B.pAxial B.qCalibrated hy
  have ⟨hp,hq'⟩ := R.weights_exact (L.admitted hy)
  have hone := A.switch_one (show A.hi ≤ S.f y from hs.le)
  rw [hone,sub_self] at hp
  rw [hone] at hq'
  change J.quadratic η y = A.centralQuadratic η y at hq
  change J.axial y = A.centralAxial y at ha
  rw [hq,ha]
  change A.weightP y * B.pQuadratic η y + A.weightQ y * B.qQuadratic η y +
      μ * (A.weightP y * B.pAxial y + A.weightQ y * B.qCalibrated y) = _
  simp only [hp,hq',one_mul,zero_mul,zero_add]
  rfl

/-- Use the actual common old-level ascent inside the switch,
the old field on the orbit, and the original model directions on
both constant parts of the switch. -/
theorem middle_nonzero (J : OriginalLowerLyapunovPiece L) {η r μ₀ : ℝ}
    (hη : η ∈ Ioc 0 L.η₀)
    (ha : ∀ μ ∈ Ioc 0 μ₀, ∀ x ∈ L.room, S.f x ∈ Icc A.lo A.hi →
      ‖B.pRead x - B.pRead (ascentCenter B (S.f x))‖ ≤ r → x ∉ range X.gamma →
        ∃ v ∈ oldHeightKernel S x,
          mixedDifferential B x v = (lowerMixedRead B x, -upperMixedRead B x) ∧
          (0 : ℝ) < (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ)
            (fun y => J.quadratic η y + μ * J.axial y) x v))
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {x : W U} (hx : x ∈ middle L r) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => J.quadratic η y + μ * J.axial y) x ≠ 0 := by
  by_cases hlo : S.f x < A.lo
  · apply germ_nonzero (central_pure_lower J hx.1 hlo η μ)
    obtain ⟨v,_,hv⟩ := B.lower_piece_axial_direction (Or.inr hx.1.1.1.1) η μ
    intro hz
    rw [hz,zero_apply] at hv
    exact hμ.1.ne' hv.symm
  by_cases hhi : A.hi < S.f x
  · apply germ_nonzero (central_pure_upper J hx.1 hhi η μ)
    have hs := B.domain_safe hx.1.1
    have hQ : x ∈ upperLyapunovRoom B A :=
      ⟨hs.1,hhi,(R.admitted (L.admitted hx.1)).2.2.1,Or.inl hx.1.1⟩
    exact upperProfile_mfderiv_ne_zero B hQ η hμ.1
  by_cases hg : x ∈ range X.gamma
  · intro hz
    have h := J.central_rate_signs hx.1 hη
    have hs := J.smooth_on_union η
    have hn := (J.open_room.union L.open_room).mem_nhds (Or.inr hx.1)
    have he : dfV fiveModel (fun y => J.quadratic η y + μ * J.axial y) C.strip.V x < 0 := by
      rw [sum_rate (hs.2.contMDiffAt hn |>.mdifferentiableAt (by simp))
        (hs.1.contMDiffAt hn |>.mdifferentiableAt (by simp)) μ,h.2.2.mpr hg,zero_add]
      exact mul_neg_of_pos_of_neg hμ.1 h.1
    unfold dfV at he
    rw [hz] at he
    exact (lt_irrefl (0 : ℝ)) he
  · have hnear : ‖B.pRead x - B.pRead (ascentCenter B (S.f x))‖ ≤ r :=
      le_of_lt (show distanceFromCenter (B := B) x < r from hx.2)
    obtain ⟨v,_,_,hv⟩ := ha μ hμ x hx.1 ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩ hnear hg
    intro hz
    rw [hz,zero_apply] at hv
    exact (lt_irrefl (0 : ℝ)) hv

end WholeLyapunov
end Poincare4D.B2S
