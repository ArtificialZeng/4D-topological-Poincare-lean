import B2SOriginalStripAlignment

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

/-- Conversion factor for the two literal normalized model fields when the
underlying local coordinate map is the same. -/
def originalModelFieldRatio (rState rStrip : ℝ) (y : Fin 5 → ℝ) : ℝ :=
  ModelField.theta rState y / ModelField.theta rStrip y

theorem originalModelFieldRatio_smooth {rState rStrip : ℝ}
    (hs : 0 < rState) (hc : 0 < rStrip) :
    ContDiff ℝ ∞ (originalModelFieldRatio rState rStrip) :=
  (ModelField.contDiff_theta hs).div (ModelField.contDiff_theta hc)
    (fun y => (ModelField.theta_pos hc y).ne')

theorem originalModelFieldRatio_pos {rState rStrip : ℝ}
    (hs : 0 < rState) (hc : 0 < rStrip) (y : Fin 5 → ℝ) :
    0 < originalModelFieldRatio rState rStrip y :=
  div_pos (ModelField.theta_pos hs y) (ModelField.theta_pos hc y)

omit [T2Space P] in
/-- Positive collinearity of the actual two fields on the overlap of their
normalized model regions, when both original charts have the same coordinate
map. The two radii and both normalization factors remain visible. -/
theorem state_eq_pos_smul_strip_at_shared_endpoint_chart
    {p : W U} (hp : p ∈ ({C.p,C.q} : Finset (W U))) (hs : p ∈ Crit S)
    (hχ : (S.chart p hs.1 hs.2).χ = (C.strip.chart p hp).χ)
    (y : Fin 5 → ℝ) (hyS : ‖y‖ < (S.chart p hs.1 hs.2).r₀)
    (hyC : morseNorm 5 y < C.strip.rm p hp) :
    S.V ((C.strip.chart p hp).χ y) =
      originalModelFieldRatio (S.chart p hs.1 hs.2).r₀ (C.strip.chart p hp).r₀ y •
        C.strip.V ((C.strip.chart p hp).χ y) := by
  let s := S.chart p hs.1 hs.2
  let d := C.strip.chart p hp
  let a := originalModelFieldRatio s.r₀ d.r₀ y
  have hk : s.k = d.k := s.hkidx.symm.trans d.hkidx
  have hmS : mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y) (S.V (d.χ y)) =
      ModelField.modelField d.k s.r₀ y := by
    change s.χ = d.χ at hχ
    have hm : mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) s.χ.symm (s.χ y) (S.V (s.χ y)) =
        ModelField.modelField s.k s.r₀ y := S.model p hs.1 hs.2 y hyS
    let read (e : OpenPartialHomeomorph (Fin 5 → ℝ) (W U)) : Fin 5 → ℝ :=
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) e.symm (e y) (S.V (e y))
    have hread := congrArg read hχ
    exact hread.symm.trans (by simpa only [hk] using hm)
  have hmC := C.strip.model p hp y hyC
  have hb := d.mem_ball_of_le (hyC.le.trans (C.strip.hrm p hp).2)
  have hD : mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y) (S.V (d.χ y)) =
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y) (a • C.strip.V (d.χ y)) := by
    erw [hmS,map_smul,hmC]
    unfold a originalModelFieldRatio ModelField.modelField
    rw [smul_smul, div_mul_cancel₀ _ (ModelField.theta_pos d.hr₀ y).ne']
  have h := congrArg (mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel d.χ y) hD
  exact (MorseNormalChart.mfderiv_chart_symm_apply hb _).symm.trans
    (h.trans (MorseNormalChart.mfderiv_chart_symm_apply hb _))

omit [T2Space P] in
theorem original_rate_of_positive_smul (f : W U → ℝ)
    {V V₀ : OriginalNativeField U} {x : W U} {a : ℝ} (h : V x = a • V₀ x) :
    dfV fiveModel f V x = a * dfV fiveModel f V₀ x := by
  unfold dfV
  rw [h,map_smul]
  rfl

namespace OriginalLowerLyapunovPiece

variable {B : OriginalCommonRegularTube X} {A : OriginalCommonBlendCutoffs B}
  {R : OriginalCommonCalibratedPatch A} {L : OriginalCentralLyapunovPatch R}
  (J : OriginalLowerLyapunovPiece L)

/-- The lower certificate is preserved by any pointwise positive time
scaling on the actual compact test set. Its independent differential
condition is the original, unscaled condition. -/
theorem lower_lyapunovOn_of_positive_smul {K : Set (W U)}
    (hK : IsCompact K) (hKR : K ⊆ J.room) {V : OriginalNativeField U}
    (hV : ∀ x ∈ K, ∃ a : ℝ, 0 < a ∧ V x = a • C.strip.V x)
    {η : ℝ} (hη : 0 < η) : J.LowerLyapunovOn V K η := by
  obtain ⟨hc,ho,hs,hn,hpos,_⟩ :=
    J.lower_lyapunovOn_of_field hK hKR (fun _ _ => rfl) hη
  refine ⟨hc,ho,hs,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,he⟩ := hV x hx
    rw [original_rate_of_positive_smul _ he]
    exact mul_nonneg ha.le (hn x hx)
  · intro x hx hΓ
    obtain ⟨a,ha,he⟩ := hV x hx
    rw [original_rate_of_positive_smul _ he,original_rate_of_positive_smul _ he]
    rcases hpos x hx hΓ with hp | ⟨h0,hp⟩
    · exact Or.inl (mul_pos ha hp)
    · exact Or.inr ⟨by rw [h0,mul_zero],mul_pos ha hp⟩
  · exact ⟨1,one_pos,fun μ hμ _ x hx _ => J.lower_combined_nonzero (hKR hx) η hμ⟩

/-- For an aligned plateau containing a supplied box, use the original
lower certificate on that exact box. -/
theorem lower_lyapunovOn_of_stripAlignment {ℓ : ℝ} {Q : OriginalSweptRoom X ℓ}
    {E K : Set (W U)} (F : OriginalStripAlignment Q E)
    (hK : IsCompact K) (hKr : K ⊆ J.room) (hKF : K ⊆ F.plateau)
    {η : ℝ} (hη : 0 < η) : J.LowerLyapunovOn F.alignedField K η :=
  J.lower_lyapunovOn_of_field hK hKr (fun _ hx => F.field_inner S.V C.strip.V (hKF hx)) hη

/-- The unconditional original lower certificate on a smaller compact box
still covers the entire original closed lower orbit segment in its interior.
The field is the same aligned field on the entire crossing. -/
theorem lower_lyapunovOn_of_crossingStripAlignment {ℓ : ℝ} {Q : OriginalSweptRoom X ℓ}
    (F : OriginalStripAlignment Q (closure (range X.gamma))) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (W U), lowerClosedOrbitPart X J.m ⊆ interior K ∧ K ⊆ J.K ∧
      J.LowerLyapunovOn F.alignedField K η := by
  let V := interior J.K ∩ F.plateau
  have hV : IsOpen V := isOpen_interior.inter F.plateau_open
  have hΓ : lowerClosedOrbitPart X J.m ⊆ V :=
    fun _ hx => ⟨J.orbit_in_interior hx,F.inner_in hx.1⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨O,hO,hΓO,hOV,hc⟩ := exists_open_between_and_isCompact_closure
    (lowerClosedOrbitPart_compact X J.m) hV hΓ
  have hKJ : closure O ⊆ J.K := fun _ hx => interior_subset (hOV hx).1
  exact ⟨closure O,hΓO.trans (interior_maximal subset_closure hO),hKJ,
    J.lower_lyapunovOn_of_stripAlignment F hc (hKJ.trans J.K_in_room) (fun _ hx => (hOV hx).2) hη⟩

end OriginalLowerLyapunovPiece
end Poincare4D.B2S
