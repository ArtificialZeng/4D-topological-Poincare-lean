import B2SLowerLyapunovConsumer

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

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

set_option backward.isDefEq.respectTransparency false in
/-- The central derivative of the lower-extended blend on the old height
kernel has the same two actual central weights. -/
theorem central_combined_deriv_on_kernel {x : W U} (hx : x ∈ L.room)
    (η μ : ℝ) (v : TangentSpace fiveModel x) (hv : v ∈ oldHeightKernel S x) :
    (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => J.quadratic η y + μ * J.axial y) x v) =
      A.weightP x * (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.pBranch η μ) x v) +
      A.weightQ x * (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.qBranch η μ) x v) := by
  let k := commonHeightWeight A.lo A.hi
  have hk : ContDiff ℝ ∞ k := commonHeightWeight_smooth A.lo A.hi
  have hf := (original_height_smooth_five S).contMDiffAt.mdifferentiableAt (x := x) (by simp)
  have hh : mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v = 0 := hv
  have hw {k' : ℝ → ℝ} (hk' : ContDiff ℝ ∞ k') {g : W U → ℝ}
      (he : g =ᶠ[𝓝 x] k' ∘ S.f) :
      mfderiv fiveModel 𝓘(ℝ,ℝ) g x v = 0 := by
    have hdr := ((hk'.differentiable (by simp) (S.f x)).hasFDerivAt.hasMFDerivAt.comp
      x hf.hasMFDerivAt).congr_of_eventuallyEq_abuse he
    have h := DFunLike.congr_fun hdr.mfderiv v
    change (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) g x v) =
      fderiv ℝ k' (S.f x) (mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x v) at h
    erw [hh, map_zero] at h
    exact h
  have nh := R.open_room.mem_nhds (L.admitted hx)
  have hwp : mfderiv fiveModel 𝓘(ℝ,ℝ) A.weightP x v = 0 :=
    hw (contDiff_const.sub hk) (eventuallyEq_of_mem nh (fun y hy => (R.weights_exact hy).1))
  have hwq : mfderiv fiveModel 𝓘(ℝ,ℝ) A.weightQ x v = 0 :=
    hw hk (eventuallyEq_of_mem nh (fun y hy => (R.weights_exact hy).2))
  have hpDom : L.room ⊆ B.lowerExtendedRoom := fun _ hy => Or.inr hy.1.1.1
  have hpSmooth : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (B.pBranch η μ) L.room :=
    ((B.lower_piece_smooth.2 η).mono hpDom).add
      (contMDiffOn_const.mul (B.lower_piece_smooth.1.mono hpDom))
  have hqSmooth : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (B.qBranch η μ) L.room :=
    (qProfilePotential_smooth B.upper η μ).mono (fun _ hy => (R.admitted (L.admitted hy)).2.2.1)
  have n := L.open_room.mem_nhds hx
  have hp := (hpSmooth.contMDiffAt n).mdifferentiableAt (by simp)
  have hq := (hqSmooth.contMDiffAt n).mdifferentiableAt (by simp)
  have hdP := A.weights_smooth.1.contMDiffAt.mdifferentiableAt (x := x) (by simp)
  have hdQ := A.weights_smooth.2.contMDiffAt.mdifferentiableAt (x := x) (by simp)
  have hEq : (fun y => J.quadratic η y + μ * J.axial y) =ᶠ[𝓝 x]
      (A.weightP * B.pBranch η μ + A.weightQ * B.qBranch η μ) := by
    filter_upwards [n] with y hy
    have hq := J.central_blend_eq (B.pQuadratic η) (B.qQuadratic η) hy
    have ha := J.central_blend_eq B.pAxial B.qCalibrated hy
    change J.quadratic η y = A.centralQuadratic η y at hq
    change J.axial y = A.centralAxial y at ha
    rw [hq,ha]
    change (A.weightP y * B.pQuadratic η y + A.weightQ y * B.qQuadratic η y) +
        μ * (A.weightP y * B.pAxial y + A.weightQ y * B.qCalibrated y) =
      A.weightP y * (B.pQuadratic η y + μ * B.pAxial y) +
        A.weightQ y * (B.qQuadratic η y + μ * B.qCalibrated y)
    ring
  have hh' := DFunLike.congr_fun ((((hdP.hasMFDerivAt.mul hp.hasMFDerivAt).add
    (hdQ.hasMFDerivAt.mul hq.hasMFDerivAt)).congr_of_eventuallyEq_abuse hEq).mfderiv) v
  simp only [add_apply, smul_apply] at hh'
  erw [hwp, hwq] at hh'
  simp only [smul_zero, add_zero, smul_eq_mul, mul_zero] at hh'
  exact hh'

/-- Off the same orbit, in the actual switch interval and the admitted
distance from its center, one old-level tangent increases both native
branches and the lower-extended central blend. -/
theorem central_ascent_on_switch :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∃ r μ₀ : ℝ, 0 < r ∧ 0 < μ₀ ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ x ∈ L.room, S.f x ∈ Icc A.lo A.hi →
        ‖B.pRead x - B.pRead (ascentCenter B (S.f x))‖ ≤ r → x ∉ range X.gamma →
          ∃ v ∈ oldHeightKernel S x,
            mixedDifferential B x v = (lowerMixedRead B x, -upperMixedRead B x) ∧
            (0 : ℝ) < (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ)
              (fun y => J.quadratic η y + μ * J.axial y) x v) := by
  obtain ⟨η₀,hη₀,h⟩ := R.common_oldLevel_ascent
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨r,μ₀,hr,hμ₀,h'⟩ := h η hη
  refine ⟨r,μ₀,hr,hμ₀,?_⟩
  intro μ hμ x hx hs hnear hoff
  obtain ⟨v,hker,hblock,hp,hq⟩ := h' μ hμ x (L.admitted hx) hs hnear hoff
  refine ⟨v,hker,hblock,?_⟩
  rw [J.central_combined_deriv_on_kernel hx η μ v hker]
  obtain ⟨h₁,h₂,hsum⟩ := R.weights_nonneg_sum (L.admitted hx)
  rcases h₁.eq_or_lt with hp0 | hp0
  · rw [← hp0,zero_mul,zero_add]
    exact mul_pos (by linarith) hq
  · exact add_pos_of_pos_of_nonneg (mul_pos hp0 hp) (mul_nonneg h₂ hq.le)

/-- Direct handoff of the original compact lower piece and coverage through
the central switch, with the same original geometric witnesses. -/
theorem exists_originalLowerLyapunovCoverage (L : OriginalCentralLyapunovPatch R)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    ∃ J : OriginalLowerLyapunovPiece L,
      lowerClosedOrbitPart X J.m ⊆ interior J.K ∧
      lowerClosedOrbitPart X A.hi ⊆ interior J.K ∪ L.room ∧
      ∀ η : ℝ, 0 < η → J.LowerLyapunovOn C.strip.V J.K η := by
  obtain ⟨J⟩ := exists_originalLowerLyapunovPiece L hclear
  exact ⟨J,J.orbit_in_interior,J.lower_central_cover,fun _ hη => J.lower_lyapunovOn hη⟩

end OriginalLowerLyapunovPiece
end Poincare4D.B2S
