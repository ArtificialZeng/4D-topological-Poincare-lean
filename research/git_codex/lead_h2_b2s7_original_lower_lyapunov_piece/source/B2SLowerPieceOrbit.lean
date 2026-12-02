import B2SCentralLyapunov
import B2SOriginalCommonHeightAscent
import B2SOriginalLowerAxialDirection
import B2SLowerPotentialConsumer
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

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
  {C : NativePair S} {X : OneCrossing C}

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

abbrev lowerExtendedRoom : Set (W U) :=
  lowerExtendedModelDomain C B.cp B.lower.sectionData.ρ

/-- The endpoint chart and its q-independent continuation. The endpoint
chart is retained below a small height strictly above the actual lower cut. -/
def lowerPieceDomain (d : ℝ) : Set (W U) :=
  (lowerNativeModelBall C ∩ S.f ⁻¹' Iio d) ∪ lowerModelDomain C B.cp B.lower.sectionData.ρ

theorem lowerPieceDomain_open (d : ℝ) : IsOpen (B.lowerPieceDomain d) :=
  ((isOpen_lowerNativeModelBall C).inter (isOpen_Iio.preimage S.smooth.continuous)).union
    (isOpen_lowerModelDomain C B.lower.sectionData.radius_le)

omit [T2Space P] in
theorem lowerPieceDomain_in_extended (d : ℝ) :
    B.lowerPieceDomain d ⊆ B.lowerExtendedRoom :=
  union_subset_union inter_subset_left (Subset.rfl)

omit [T2Space P] in
theorem lower_piece_p_in_native : C.p ∈ lowerNativeModelBall C := by
  refine ⟨0,?_,(lowerChart C).hχ0⟩
  change morseNorm 5 0 < C.strip.rm C.p (lower_mem C)
  rw [morseNorm_zero]
  exact C.strip.rm_pos C.p (lower_mem C)

omit [T2Space P] in
theorem lower_piece_cut_in_native : X.gamma B.lower.sectionData.τ ∈ lowerNativeModelBall C := by
  let d := lowerChart C
  obtain ⟨z,hz,he⟩ := B.lower.sectionData.section_in_chart
  have hz' : morseNorm 5 z ≤ d.R := hz.1.le.trans B.lower.sectionData.radius_le
  have hzEq : lowerCoordinates X B.lower.sectionData.τ = z := by
    change d.χ.symm (X.gamma B.lower.sectionData.τ) = z
    rw [← he, d.χ.left_inv (d.hsrc z hz')]
  have hr := B.lower.sectionData.section_radius
  rw [hzEq] at hr
  refine ⟨z,?_ ,he⟩
  change morseNorm 5 z < C.strip.rm C.p (lower_mem C)
  rw [hr]
  linarith [B.lower.sectionData.ring_upper, C.strip.rm_pos C.p (lower_mem C)]

omit [T2Space P] in
theorem lower_piece_center_height {s : ℝ} (hs : s ∈ Icc B.cp B.cq) :
    S.f (ascentCenter B s) = s :=
  B.move_height _ ⟨B.orbit_in_V,B.lower.sectionData.section_height⟩ _ hs

/-- Select a positive height margin in the existing native chart at
the actual lower cut, below any specified higher height. -/
theorem exists_lower_native_cut_extension {u : ℝ} (hu : B.cp < u) :
    ∃ d ∈ Ioo B.cp u, ascentCenter B d ∈ lowerNativeModelBall C := by
  have hcont : Continuous (ascentCenter B) :=
    (originalFlow_joint_continuous C).comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hbase : ascentCenter B B.cp ∈ lowerNativeModelBall C := by
    change C.flow.flow (B.cp - B.cp) (X.gamma B.lower.sectionData.τ) ∈ lowerNativeModelBall C
    rw [sub_self, C.flow.flow_zero]
    exact B.lower_piece_cut_in_native
  have hpre := ((isOpen_lowerNativeModelBall C).preimage hcont).mem_nhds hbase
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpre
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hb hu)
  exact ⟨d,⟨hd,hd'.trans_le (min_le_right _ _)⟩,hsub ⟨ha.trans hd,hd'.trans_le (min_le_left _ _)⟩⟩

theorem later_orbit_in_lower_native {t t₀ : ℝ}
    (h₀ : X.gamma t₀ ∈ lowerNativeModelBall C) (ht : t₀ ≤ t) :
    X.gamma t ∈ lowerNativeModelBall C := by
  have hnon : 0 ≤ t - t₀ := sub_nonneg.mpr ht
  have hstay := lowerChart_flow_stays C h₀ hnon (fun u _ => by
    rw [← X.orbit]
    exact (originalOrbit_strict_heights X (u + t₀)).1.le)
  have h := hstay _ (right_mem_Icc.mpr hnon)
  rwa [← X.orbit,sub_add_cancel] at h

theorem lower_orbit_at_native_height {d s : ℝ}
    (hd : d ∈ Icc B.cp B.cq) (hn : ascentCenter B d ∈ lowerNativeModelBall C)
    (hs : S.f C.p < s) (hsd : s ≤ d) :
    ∃ x ∈ range X.gamma, x ∈ lowerNativeModelBall C ∧ S.f x = s := by
  obtain ⟨t₀, h0⟩ := B.center_mem_orbit d
  have hf0 : S.f (X.gamma t₀) = d := h0 ▸ B.lower_piece_center_height hd
  have hlim := S.smooth.continuous.continuousAt.tendsto.comp X.lower_limit
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hs))
  have he : s ∈ Icc ((S.f ∘ X.gamma) (max t₀ T)) ((S.f ∘ X.gamma) t₀) :=
    ⟨(hT _ (le_max_right _ _)).le, by change s ≤ S.f (X.gamma t₀); rwa [hf0]⟩
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' (le_max_left t₀ T)
    (S.smooth.continuous.comp (crossing_gamma_continuous X)).continuousOn he
  exact ⟨X.gamma t, mem_range_self t, later_orbit_in_lower_native (X := X) (h0.symm ▸ hn) ht.1, heq⟩

theorem lower_orbit_mem_piece_domain {d : ℝ} (hd : B.cp < d) {x : W U}
    (hγ : x ∈ closure (range X.gamma)) (hhi : S.f x < B.cq) :
    x ∈ B.lowerPieceDomain d := by
  rw [crossing_closure_range X] at hγ
  rcases hγ with ⟨t,rfl⟩ | hγ
  · by_cases hs : S.f (X.gamma t) ≤ B.cp
    · left
      refine ⟨later_orbit_in_lower_native (X := X) B.lower_piece_cut_in_native ?_, hs.trans_lt hd⟩
      by_contra! hlt
      have hh := crossing_height_strictAnti X hlt
      change S.f (X.gamma B.lower.sectionData.τ) < S.f (X.gamma t) at hh
      rw [B.lower.sectionData.section_height] at hh
      exact hh.not_ge hs
    · right
      have hy : S.f (X.gamma t) ∈ Ioo B.cp B.cq := ⟨lt_of_not_ge hs,hhi⟩
      have h := B.center _ hy
      have hh := B.lower_piece_center_height (Ioo_subset_Icc_self hy)
      obtain ⟨u,hu⟩ := B.center_mem_orbit (S.f (X.gamma t))
      change X.gamma u = ascentCenter B (S.f (X.gamma t)) at hu
      have hut : u = t := (crossing_height_strictAnti X).injective ((congrArg S.f hu).trans hh)
      change ascentCenter B (S.f (X.gamma t)) ∈ B.domain at h
      rw [← hu,hut] at h
      exact h.1.1
  · rcases (show x = C.p ∨ x = C.q by simpa only [mem_insert_iff,mem_singleton_iff] using hγ) with rfl | rfl
    · exact Or.inl ⟨(lower_piece_p_in_native (C := C)),B.lower.sectionData.cut_lower.trans hd⟩
    · exact False.elim (lt_irrefl _ (hhi.trans B.upper.cut_lt))

/-- Native height and oriented axis values, with the endpoint included. -/
theorem lower_endpoint_values {x : W U} (hx : x ∈ B.lowerExtendedRoom)
    (hγ : x ∈ range X.gamma ∪ {C.p}) (η : ℝ) :
    B.pAxial x = Real.sqrt (2 * (S.f x - S.f C.p)) ∧ B.pQuadratic η x = 0 := by
  rcases hγ with hg | hp
  · have hr := lowerExtended_coord_on_crossing B.lower hx hg
    have ha := lowerExtended_pArc_on_crossing B.lower hx hg
    refine ⟨ha,?_⟩
    change lowerQuad X B.lower.tail.T η (B.pRead x) = 0
    change B.pRead x = _ at hr
    change lowerArc X B.lower.tail.T (B.pRead x) = _ at ha
    rw [lowerQuad, lowerPerp, ha, hr, negPart_recombine,posPart_recombine,sub_self]
    simp
  · have hp' : x = C.p := hp
    subst x
    have h0 : B.pRead C.p = 0 := by
      change lowerExtendedModelChart C B.cp C.p = 0
      rw [lowerExtendedModelChart,ite_eq_left (lower_piece_p_in_native (C := C))]
      exact (congrArg (lowerChart C).χ.symm (lowerChart C).hχ0.symm).trans
        ((lowerChart C).χ.left_inv ((lowerChart C).hball (lowerChart C).zero_mem_ball))
    constructor
    · change lowerArc X B.lower.tail.T (B.pRead C.p) = _
      rw [h0]
      simp [lowerArc, ← ModelField.posPartL_apply]
    · change lowerQuad X B.lower.tail.T η (B.pRead C.p) = 0
      rw [h0]
      simp [lowerQuad, lowerPerp, lowerArc, ← ModelField.posPartL_apply, ← ModelField.negPartL_apply]

/-- The nonnegative axial zero ray in the admitted lower room is exactly
the original orbit together with its lower endpoint. -/
theorem lower_piece_axis_iff {d : ℝ} (hd : d ∈ Icc B.cp B.cq)
    (hn : ascentCenter B d ∈ lowerNativeModelBall C)
    {x : W U} (hx : x ∈ B.lowerPieceDomain d) :
    (B.pTransverseZero x ∧ 0 ≤ B.pAxial x) ↔ x ∈ range X.gamma ∪ {C.p} := by
  rcases hx with hx | hx
  · let dp := lowerChart C
    have hread : B.pRead x = dp.χ.symm x := by
      change lowerExtendedModelChart C B.cp x = _
      rw [lowerExtendedModelChart,ite_eq_left hx.1]
    have hback : dp.χ (B.pRead x) = x := by
      rw [hread]
      exact dp.symm_image_eq (C.strip.modelBall_subset_image_ball C.p (lower_mem C) hx.1)
    have ha_ray (hn : B.pTransverseZero x) :
        B.pRead x = recombine dp.hk 0 (B.pAxial x • lowerDirection X B.lower.tail.T) := by
      conv_lhs => rw [← recombine_decompose dp.hk (B.pRead x)]
      rw [hn.1, sub_eq_zero.mp hn.2]
      rfl
    constructor
    · rintro ⟨hz,ha⟩
      by_cases h0 : B.pAxial x = 0
      · right
        change x = C.p
        rw [ha_ray hz,h0,zero_smul,← ModelField.recombineL_apply] at hback
        change dp.χ (ModelField.recombineL dp.hk 0) = x at hback
        rw [map_zero,dp.hχ0] at hback
        exact hback.symm
      · have hpos := lt_of_le_of_ne ha (Ne.symm h0)
        have hH := B.lower.extension_height x (Or.inl hx.1)
        change morseNormalForm dp.hk (S.f C.p) (B.pRead x) = S.f x at hH
        rw [ha_ray hz,morseNormalForm_split,negPart_recombine,posPart_recombine,norm_zero,
          norm_smul,Real.norm_of_nonneg ha,B.lower.tail.direction_unit,mul_one] at hH
        have hf : S.f C.p < S.f x := by nlinarith only [hH,sq_pos_of_pos hpos]
        have hsq : B.pAxial x ^ 2 = 2 * (S.f x - S.f C.p) := by linarith
        have hr : Real.sqrt (2 * (S.f x - S.f C.p)) = B.pAxial x := by rw [←hsq,Real.sqrt_sq ha]
        obtain ⟨y,hy,hyB,hyH⟩ := B.lower_orbit_at_native_height hd hn hf (le_of_lt hx.2)
        have he := lowerExtended_coord_on_crossing B.lower (Or.inl hyB) hy
        change B.pRead y = _ at he
        have hxy : B.pRead x = B.pRead y := by rw [he,hyH,hr,ha_ray hz]
        have hyback : dp.χ (B.pRead y) = y := by
          change dp.χ (lowerExtendedModelChart C B.cp y) = y
          rw [lowerExtendedModelChart,ite_eq_left hyB]
          exact dp.symm_image_eq (C.strip.modelBall_subset_image_ball C.p (lower_mem C) hyB)
        left
        rwa [←hback,hxy,hyback]
    · intro hg
      rcases hg with hg | hg
      · have hr := lowerExtended_coord_on_crossing B.lower (Or.inl hx.1) hg
        have hA := lowerExtended_pArc_on_crossing B.lower (Or.inl hx.1) hg
        change B.pRead x = _ at hr
        change B.pAxial x = _ at hA
        refine ⟨⟨by rw [hr,negPart_recombine],?_⟩,hA.ge.trans' (Real.sqrt_nonneg _)⟩
        change lowerPerp X B.lower.tail.T (B.pRead x) = 0
        change lowerArc X B.lower.tail.T (B.pRead x) = _ at hA
        rw [lowerPerp,hA,hr,posPart_recombine,sub_self]
      · have hp : x = C.p := hg
        subst x
        have h0 : B.pRead C.p = 0 := by
          rw [hread]
          exact (congrArg dp.χ.symm dp.hχ0.symm).trans (dp.χ.left_inv (dp.hball dp.zero_mem_ball))
        constructor
        · change negPart dp.hk (B.pRead C.p) = 0 ∧ lowerPerp X B.lower.tail.T (B.pRead C.p) = 0
          rw [h0]
          simp [lowerPerp,lowerArc,← ModelField.negPartL_apply,← ModelField.posPartL_apply]
        · rw [(B.lower_endpoint_values (Or.inl (lower_piece_p_in_native (C := C))) (Or.inr rfl) 0).1]
          exact Real.sqrt_nonneg _
  · have hp : x ≠ C.p := fun he => B.lower.sectionData.cut_lower.not_ge (he ▸ hx.1.1.le)
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hA⟩
      exact Or.inl ((lowerTube_axial_iff_crossing B.lower hx).mp ⟨h₁,h₂,hA⟩)
    · intro h
      obtain ⟨h₁,h₂,hA⟩ := (lowerTube_axial_iff_crossing B.lower hx).mpr
        (h.resolve_right (fun h0 => hp h0))
      exact ⟨⟨h₁,h₂⟩,hA⟩

end OriginalCommonRegularTube
end Poincare4D.B2S
