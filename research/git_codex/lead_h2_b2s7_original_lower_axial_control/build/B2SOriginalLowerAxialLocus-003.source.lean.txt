import B2SOriginalLowerAxialRate

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalLowerModelTube X)

local notation "cp" => B.sectionData.cp
local notation "rho" => B.sectionData.ρ
local notation "tau" => B.sectionData.τ
local notation "r0" => B.sectionData.r
local notation "L" => lowerExtendedModelChart C cp
local notation "ld" => lowerChart C
local notation "E" => lowerDirection X B.tail.T
local notation "A" => lowerArc X B.tail.T
local notation "Pv" => lowerPerp X B.tail.T

private theorem lowerLiftScale_zero {c h : ℝ} (hh : c < h) :
    liftScale c h 0 = Real.sqrt (2 * (h - c)) := by
  unfold liftScale
  rw [add_zero, Real.sqrt_sq (sub_nonneg.mpr hh.le)]
  congr 1
  ring

private theorem lowerModelLift_on_positive_ray {n k : ℕ} (hk : k ≤ n)
    (e : EuclideanSpace ℝ (Fin (n - k))) (he : ‖e‖ = 1) {a c h : ℝ}
    (ha : 0 < a) (hh : c < h) :
    modelLift hk c h (recombine hk 0 (a • e)) =
      recombine hk 0 (Real.sqrt (2 * (h - c)) • e) := by
  have hnorm : ‖a • e‖ = a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, he, mul_one]
  simp only [modelLift, ModelField.posPart_recombine, ModelField.negPart_recombine,
    smul_zero, hnorm, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
  rw [lowerLiftScale_zero hh, smul_smul, div_mul_cancel₀ _ ha.ne']

omit [T2Space P] in
private theorem lowerArc_recombine (a : ℝ) :
    A (recombine (ld).hk 0 (a • E)) = a := by
  rw [lowerArc, ModelField.posPart_recombine, real_inner_smul_left,
    real_inner_self_eq_norm_sq, B.tail.direction_unit]
  ring

omit [T2Space P] in
private theorem lowerPerp_recombine (a : ℝ) :
    Pv (recombine (ld).hk 0 (a • E)) = 0 := by
  rw [lowerPerp, lowerArc_recombine B, ModelField.posPart_recombine, sub_self]

omit [T2Space P] in
private theorem cut_in_strip : cp ∈ Icc C.a C.b :=
  Ioo_subset_Icc_self B.sectionData.cut_mem

omit [T2Space P] in
private theorem lowerAnchor_back : (ld).χ (lowerCoordinates X tau) = X.gamma tau := by
  obtain ⟨z,hz,hzg⟩ := B.sectionData.section_in_chart
  apply (ld).symm_image_eq
  exact ⟨z,(ld).mem_ball_of_le (hz.1.le.trans B.sectionData.radius_le),hzg⟩

/-- The original projection to the lower section lands on its original marked
anchor precisely on the actual orbit. -/
theorem lowerTube_projection_eq_cut_iff {x : W U}
    (hx : x ∈ lowerModelDomain C cp rho) :
    C.flow.π cp x = X.gamma tau ↔ x ∈ range X.gamma := by
  constructor
  · intro h
    have hback : C.flow.flow (cp - S.f x) (C.flow.π cp x) = x := by
      unfold RelativeGradientFlow.π
      rw [C.flow.add, show S.f x - cp + (cp - S.f x) = 0 by ring, C.flow.flow_zero]
    rw [h, ← X.orbit] at hback
    exact ⟨_, hback⟩
  · rintro ⟨t,rfl⟩
    let u := S.f (X.gamma t) - cp
    have hπ : C.flow.π cp (X.gamma t) = X.gamma (u + t) := (X.orbit u t).symm
    have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
      fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
    have h := C.flow.f_π hf (cut_in_strip B) hx.1.2
    rw [hπ, ← B.sectionData.section_height] at h
    rw [hπ, (crossing_height_strictAnti X).injective h]

theorem lowerTube_coord_on_crossing {x : W U}
    (hx : x ∈ lowerModelDomain C cp rho) (hcross : x ∈ range X.gamma) :
    L x = recombine (ld).hk 0 (Real.sqrt (2 * (S.f x - S.f C.p)) • E) := by
  rw [lowerExtendedModelChart_on_tube C B.sectionData.radius_le (cut_in_strip B)
      B.sectionData.cut_lower hx, lowerModelLift, (lowerTube_projection_eq_cut_iff B hx).mpr hcross]
  change modelLift (ld).hk (S.f C.p) (S.f x) (lowerCoordinates X tau) = _
  rw [B.anchor_ray]
  have hr : 0 < r0 := (ld).hr₀.trans B.sectionData.ring_lower
  exact lowerModelLift_on_positive_ray (ld).hk E B.tail.direction_unit hr
    (B.sectionData.cut_lower.trans hx.1.1)

/-- The correctly oriented lower axial zero locus is the same physical orbit. -/
theorem lowerTube_axial_iff_crossing {x : W U} (hx : x ∈ lowerModelDomain C cp rho) :
    (negPart (ld).hk (L x) = 0 ∧ Pv (L x) = 0 ∧ 0 ≤ lowerTubeArc B x) ↔
      x ∈ range X.gamma := by
  constructor
  · rintro ⟨hn,hp,ha⟩
    let a := lowerTubeArc B x
    have hpos : posPart (ld).hk (L x) = a • E := sub_eq_zero.mp hp
    have hL : L x = recombine (ld).hk 0 (a • E) := by
      conv_lhs => rw [← recombine_decompose (ld).hk (L x)]
      rw [hn, hpos]
    have hheight := B.extension_height x (Or.inr hx)
    have hap : 0 < a := by
      by_contra! hz
      have h0 : a = 0 := le_antisymm hz ha
      rw [hL, h0, zero_smul, morseNormalForm_split, ModelField.negPart_recombine,
        ModelField.posPart_recombine] at hheight
      simp only [norm_zero, sub_self, mul_zero, add_zero] at hheight
      exact (B.sectionData.cut_lower.trans hx.1.1).ne hheight
    have hinv : lowerModelInverse C cp (L x) = x := by
      rw [lowerExtendedModelChart_on_tube C B.sectionData.radius_le (cut_in_strip B)
        B.sectionData.cut_lower hx]
      exact (lowerModelTubeChart C B.sectionData.radius_le (cut_in_strip B)
        B.sectionData.cut_lower).left_inv hx
    have hsqrt : Real.sqrt (2 * (cp - S.f C.p)) = r0 := by
      rw [B.anchor_height, show 2 * (S.f C.p + r0 ^ 2 / 2 - S.f C.p) = r0 ^ 2 by ring,
        Real.sqrt_sq ((ld).hr₀.trans B.sectionData.ring_lower).le]
    have hsection : lowerModelSectionCoord C cp (L x) = lowerCoordinates X tau := by
      unfold lowerModelSectionCoord
      rw [hL, lowerModelLift_on_positive_ray (ld).hk E B.tail.direction_unit hap
        B.sectionData.cut_lower, hsqrt, B.anchor_ray]
    unfold lowerModelInverse lowerModelHeight at hinv
    rw [hheight, hsection, lowerAnchor_back B, ← X.orbit] at hinv
    exact ⟨_,hinv⟩
  · intro h
    have he := lowerTube_coord_on_crossing B hx h
    refine ⟨by rw [he, ModelField.negPart_recombine], by rw [he, lowerPerp_recombine B], ?_⟩
    change 0 ≤ A (L x)
    rw [he, lowerArc_recombine B]
    exact Real.sqrt_nonneg _

theorem lowerTube_crossing_values {x : W U}
    (hx : x ∈ lowerModelDomain C cp rho) (hc : x ∈ range X.gamma) (η : ℝ) :
    lowerTubeArc B x = Real.sqrt (2 * (S.f x - S.f C.p)) ∧
      lowerTubePotential X B.sectionData B.tail η x = 0 ∧
      dfV fiveModel (lowerTubeArc B) C.strip.V x < 0 := by
  have he := lowerTube_coord_on_crossing B hx hc
  have ha : lowerTubeArc B x = Real.sqrt (2 * (S.f x - S.f C.p)) := by
    change A (L x) = _
    rw [he, lowerArc_recombine B]
  refine ⟨ha, ?_, lowerTubeArc_rate_negative B (Or.inr hx) ?_⟩
  · change lowerQuad X B.tail.T η (L x) = 0
    rw [he, lowerQuad, ModelField.negPart_recombine, lowerPerp_recombine B]
    simp
  · rw [ha]
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num)
      (sub_pos.mpr (B.sectionData.cut_lower.trans hx.1.1)))

/-- On the admitted positive lower tube the transverse potential has strictly
positive field derivative off the actual crossing. -/
theorem lowerTube_potential_rate_pos_off_crossing {x : W U}
    (hx : x ∈ lowerModelDomain C cp rho) (ha : 0 ≤ lowerTubeArc B x)
    (hnot : x ∉ range X.gamma) {η : ℝ} (hη : 0 < η) :
    0 < dfV fiveModel (lowerTubePotential X B.sectionData B.tail η) C.strip.V x := by
  apply B.potential_strict X (Or.inr hx) hη
  by_contra! hn
  exact hnot ((lowerTube_axial_iff_crossing B hx).mp ⟨hn.1, hn.2, ha⟩)

theorem lowerTube_potential_rate_zero_iff_crossing {x : W U}
    (hx : x ∈ lowerModelDomain C cp rho) (ha : 0 ≤ lowerTubeArc B x)
    {η : ℝ} (hη : 0 < η) :
    dfV fiveModel (lowerTubePotential X B.sectionData B.tail η) C.strip.V x = 0 ↔
      x ∈ range X.gamma := by
  constructor
  · intro hz
    by_contra hnot
    exact (ne_of_gt (lowerTube_potential_rate_pos_off_crossing B hx ha hnot hη)) hz
  · intro hg
    obtain ⟨hn,hp,-⟩ := (lowerTube_axial_iff_crossing B hx).mpr hg
    rw [B.potential_rate η x (Or.inr hx), lowerQuadRate, hn, hp]
    simp

end Poincare4D.B2S
