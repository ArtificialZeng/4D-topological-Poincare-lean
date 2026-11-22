import B2SUpperTransverseModel
import B2SProfileUpperRay

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} (T : OriginalUpperModelTube X)

local notation "dq" => upperNativeChart C
local notation "Q" => upperExtendedModelChart C T.cq
local notation "e₀" => upperSectionDirection T

omit [T2Space P] in
def upperTransversePotential (η : ℝ) : W U → ℝ :=
  qQuad (dq).hk e₀ η ∘ Q

omit [T2Space P] in
theorem upperTransversePotential_smooth (η : ℝ) :
    ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (upperTransversePotential T η)
      (upperExtendedModelDomain C T.cq T.ρ) :=
  (contDiff_qQuad (dq).hk e₀ η).contMDiff.comp_contMDiffOn T.extension_smooth

private theorem mfderiv_comp_upperExtended {H : (Fin 5 → ℝ) → ℝ} {x : W U}
    (hx : x ∈ upperExtendedModelDomain C T.cq T.ρ)
    (hH : DifferentiableAt ℝ H (Q x)) (w : TangentSpace fiveModel x) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (H ∘ Q) x w =
      fderiv ℝ H (Q x) (mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) Q x w) := by
  have hρ := T.radius_le
  have hQ := (T.extension_smooth.contMDiffAt
    ((isOpen_upperExtendedModelDomain C hρ).mem_nhds hx)).mdifferentiableAt (by simp)
  have h := (hH.hasFDerivAt.hasMFDerivAt.comp x hQ.hasMFDerivAt).mfderiv
  rw [h]
  rfl

theorem upperTransversePotential_field {x : W U} (hx : x ∈ upperExtendedModelDomain C T.cq T.ρ)
    (hbig : x ∉ upperNativeCore C → (dq).r₀ / 2 ≤ morseNorm 5 (Q x)) (η : ℝ) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (upperTransversePotential T η) x (C.strip.V x) =
      ModelField.theta (dq).r₀ (Q x) *
        (2 * η * ‖qPerp (dq).hk e₀ (Q x)‖ ^ 2 + 2 * ‖posPart (dq).hk (Q x)‖ ^ 2) := by
  unfold upperTransversePotential
  rw [mfderiv_comp_upperExtended T hx (hasFDerivAt_qQuad (dq).hk e₀ η (Q x)).differentiableAt,
    T.extension_field x hx hbig]
  exact fderiv_qQuad_modelField (dq).hk e₀ η (dq).r₀ (Q x)

theorem upperTransversePotential_field_zero_iff {x : W U}
    (hx : x ∈ upperExtendedModelDomain C T.cq T.ρ)
    (hbig : x ∉ upperNativeCore C → (dq).r₀ / 2 ≤ morseNorm 5 (Q x)) {η : ℝ} (hη : 0 < η) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (upperTransversePotential T η) x (C.strip.V x) = 0 ↔
      ∃ σ : ℝ, Q x = recombine (dq).hk (σ • e₀) 0 := by
  unfold upperTransversePotential
  rw [mfderiv_comp_upperExtended T hx (hasFDerivAt_qQuad (dq).hk e₀ η (Q x)).differentiableAt,
    T.extension_field x hx hbig]
  exact fderiv_qQuad_modelField_eq_zero_iff (dq).hk e₀ hη (dq).hr₀ (upperSectionDirection_norm T) (Q x)

theorem upperPotential_cut_values (η : ℝ) :
    qArc (dq).hk e₀ (Q (X.gamma T.τ)) = Real.sqrt (2 * (S.f C.q - T.cq)) ∧
    qPerp (dq).hk e₀ (Q (X.gamma T.τ)) = 0 ∧
    posPart (dq).hk (Q (X.gamma T.τ)) = 0 ∧
    upperTransversePotential T η (X.gamma T.τ) = 0 := by
  rw [upperTransversePotential, Function.comp_apply, upperSection_extended_anchor T]
  have ha := qArc_recombine (dq).hk e₀ (upperSectionDirection_norm T) (Real.sqrt (2 * (S.f C.q - T.cq)))
  have hp : qPerp (dq).hk e₀
      (recombine (dq).hk (Real.sqrt (2 * (S.f C.q - T.cq)) • e₀) 0) = 0 := by
    rw [qPerp, ha, negPart_recombine, sub_self]
  exact ⟨ha, hp, posPart_recombine _ _ _, by rw [qQuad, hp, posPart_recombine]; simp⟩

theorem upperTube_projection_eq_cut_iff {x : W U} (hx : x ∈ upperModelDomain C T.cq T.ρ) :
    C.flow.π T.cq x = X.gamma T.τ ↔ x ∈ range X.gamma := by
  constructor
  · intro h
    have hback : C.flow.flow (T.cq - S.f x) (C.flow.π T.cq x) = x := by
      unfold RelativeGradientFlow.π
      rw [C.flow.add, show S.f x - T.cq + (T.cq - S.f x) = 0 by ring, C.flow.flow_zero]
    rw [h, ← X.orbit] at hback
    exact ⟨_, hback⟩
  · rintro ⟨t, rfl⟩
    let u := S.f (X.gamma t) - T.cq
    have hπ : C.flow.π T.cq (X.gamma t) = X.gamma (u + t) := (X.orbit u t).symm
    have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
      fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
    have hc : S.f (C.flow.π T.cq (X.gamma t)) = T.cq :=
      C.flow.f_π hf ⟨T.cut_mem.1.le,T.cut_mem.2.le⟩ hx.1.2
    rw [hπ, ← T.section_height] at hc
    rw [hπ, (upper_crossing_height_strictAnti X).injective hc]

theorem upperTube_coord_on_crossing {x : W U} (hx : x ∈ upperModelDomain C T.cq T.ρ)
    (hcross : x ∈ range X.gamma) :
    Q x = recombine (dq).hk (Real.sqrt (2 * (S.f C.q - S.f x)) • e₀) 0 := by
  have hc : T.cq ∈ Icc C.a C.b := ⟨T.cut_mem.1.le,T.cut_mem.2.le⟩
  rw [upperExtendedModelChart_on_tube C T.radius_le hc T.cut_lt hx, upperModelLift,
    (upperTube_projection_eq_cut_iff T hx).mpr hcross]
  change UpperModel.modelLift (dq).hk (S.f C.q) (S.f x) (upperOrbitCoord X T.τ) = _
  rw [upperSection_anchor T]
  exact modelLift_on_ray (dq).hk e₀ (upperSectionDirection_norm T)
    (Real.sqrt_pos.2 (by linarith [T.cut_lt])) (hx.1.1.trans T.cut_lt)

theorem upperTube_axial_iff_crossing {x : W U} (hx : x ∈ upperModelDomain C T.cq T.ρ) :
    (qPerp (dq).hk e₀ (Q x) = 0 ∧ posPart (dq).hk (Q x) = 0 ∧ 0 ≤ qArc (dq).hk e₀ (Q x)) ↔
      x ∈ range X.gamma := by
  have hc : T.cq ∈ Icc C.a C.b := ⟨T.cut_mem.1.le,T.cut_mem.2.le⟩
  have he := upperSectionDirection_norm T
  constructor
  · rintro ⟨hp, hv, ha⟩
    obtain ⟨σ, hσ⟩ := (transverse_zero_iff (dq).hk e₀ he (Q x)).mp ⟨hp, hv⟩
    rw [hσ, qArc_recombine (dq).hk e₀ he] at ha
    have hσp : 0 < σ := by
      by_contra! hh
      have hs : σ = 0 := le_antisymm hh ha
      have hh := T.extension_height x (Or.inr hx)
      rw [hσ, hs, zero_smul, morseNormalForm_split, negPart_recombine, posPart_recombine] at hh
      simp only [norm_zero, sub_self, mul_zero, add_zero] at hh
      exact (hx.1.1.trans T.cut_lt).ne hh.symm
    have hinv : upperModelInverse C T.cq (Q x) = x := by
      rw [upperExtendedModelChart_on_tube C T.radius_le hc T.cut_lt hx]
      exact (upperModelTubeChart C T.radius_le hc T.cut_lt).left_inv hx
    have hheight : upperModelHeight C (Q x) = S.f x := T.extension_height x (Or.inr hx)
    have hsection : upperModelSectionCoord C T.cq (Q x) = upperOrbitCoord X T.τ := by
      unfold upperModelSectionCoord
      rw [hσ, modelLift_on_ray (dq).hk e₀ he hσp T.cut_lt, upperSection_anchor T]
    have hback : (dq).χ (upperOrbitCoord X T.τ) = X.gamma T.τ := by
      apply (dq).symm_image_eq
      obtain ⟨z, hz, hzχ⟩ := T.section_in_chart
      exact ⟨z, (dq).mem_ball_of_le (hz.1.le.trans T.radius_le), hzχ⟩
    unfold upperModelInverse at hinv
    rw [hheight, hsection, hback, ← X.orbit] at hinv
    exact ⟨_, hinv⟩
  · intro h
    rw [upperTube_coord_on_crossing T hx h]
    exact ⟨by rw [qPerp, qArc_recombine (dq).hk e₀ he, negPart_recombine, sub_self],
      posPart_recombine _ _ _, by rw [qArc_recombine (dq).hk e₀ he]; exact Real.sqrt_nonneg _⟩

theorem upperTube_potential_field_zero_iff_crossing {x : W U}
    (hx : x ∈ upperModelDomain C T.cq T.ρ)
    (hbig : x ∉ upperNativeCore C → (dq).r₀ / 2 ≤ morseNorm 5 (Q x))
    (hs : 0 ≤ qArc (dq).hk e₀ (Q x)) {η : ℝ} (hη : 0 < η) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (upperTransversePotential T η) x (C.strip.V x) = 0 ↔
      x ∈ range X.gamma := by
  rw [upperTransversePotential_field_zero_iff T (Or.inr hx) hbig hη,
    ← transverse_zero_iff (dq).hk e₀ (upperSectionDirection_norm T),
    ← upperTube_axial_iff_crossing T hx]
  exact ⟨fun h => ⟨h.1, h.2, hs⟩, fun h => ⟨h.1, h.2.1⟩⟩

omit [T2Space P] in
theorem upperPotential_index_two (h : Index S C.q = 2) :
    ∃ y : Fin 5 → ℝ, posPart (dq).hk y = 0 ∧ qPerp (dq).hk e₀ y ≠ 0 :=
  exists_qPerp_ne_zero_of_two_le (dq).hk e₀ ((T.index.trans h).symm ▸ le_rfl)

theorem upperPotential_profile_direction {x : W U}
    (hx : x ∈ upperExtendedModelDomain C T.cq T.ρ)
    (η μ : ℝ) {H : ℝ → ℝ} {v : ℝ} (hH : HasDerivAt H v (qArc (dq).hk e₀ (Q x)))
    {w : TangentSpace fiveModel x}
    (hw : mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) Q x w = recombine (dq).hk e₀ 0) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (fun z => upperTransversePotential T η z + μ * H (qArc (dq).hk e₀ (Q z))) x w = μ * v := by
  let G := fun y => qQuad (dq).hk e₀ η y + μ * H (qArc (dq).hk e₀ y)
  have hA : DifferentiableAt ℝ (qArc (dq).hk e₀) (Q x) := by
    rw [← show (⇑(qArcL (dq).hk e₀)) = qArc (dq).hk e₀ from funext (qArcL_apply (dq).hk e₀)]
    exact (qArcL (dq).hk e₀).differentiableAt
  have hG : DifferentiableAt ℝ G (Q x) :=
    (hasFDerivAt_qQuad (dq).hk e₀ η (Q x)).differentiableAt.add
      ((hH.differentiableAt.comp (Q x) hA).const_mul μ)
  change mfderiv fiveModel 𝓘(ℝ,ℝ) (G ∘ Q) x w = μ * v
  rw [mfderiv_comp_upperExtended T hx hG, hw]
  exact fderiv_qQuad_add_profile_axis (dq).hk e₀ (upperSectionDirection_norm T) η μ hH

end Poincare4D.B2S
