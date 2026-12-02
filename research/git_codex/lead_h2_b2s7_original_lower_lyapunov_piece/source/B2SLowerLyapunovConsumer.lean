import B2SLowerLyapunovPiece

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

omit [T2Space P] in
/-- The original cutoff makes the frozen central function zero below the
actual lower cut, including on an open neighborhood of p. -/
theorem frozen_blend_zero_below_lower_cut (g h : W U → ℝ) {x : W U} (hx : S.f x ≤ B.cp) :
    A.blend g h x = 0 := by
  have hχ : A.χ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => ((B.height_mem (A.χ_support h)).1.not_ge hx))
  simp [OriginalCommonBlendCutoffs.blend,OriginalCommonBlendCutoffs.weightP,
    OriginalCommonBlendCutoffs.weightQ,hχ]

omit [T2Space P] in
theorem frozen_blend_zero_germ_at_p (g h : W U → ℝ) :
    A.blend g h =ᶠ[𝓝 C.p] 0 := by
  have ho : IsOpen (S.f ⁻¹' Iio B.cp) := isOpen_Iio.preimage S.smooth.continuous
  have hp : C.p ∈ S.f ⁻¹' Iio B.cp := B.lower.sectionData.cut_lower
  filter_upwards [ho.mem_nhds hp] with x hx
  exact frozen_blend_zero_below_lower_cut g h (le_of_lt hx)

namespace OriginalLowerLyapunovPiece

variable (J : OriginalLowerLyapunovPiece L)

theorem regular_orbit_piece_in_positiveRoom {u : ℝ} (hu : S.f C.p < u) :
    lowerClosedOrbitPart X J.m ∩ S.f ⁻¹' Ici u ⊆ J.positiveRoom := by
  intro x hx
  have hr := J.K_in_room (interior_subset (J.orbit_in_interior hx.1))
  refine ⟨hr,?_⟩
  have hAx := (J.crossing_values hr hx.1.1 0).1
  change 0 < B.pAxial x
  rw [← J.axial_eq hr,hAx]
  exact Real.sqrt_pos.2 (mul_pos (by norm_num) (sub_pos.mpr (hu.trans_le hx.2)))

theorem lower_regular_crossing_contracts {x : W U} (hx : x ∈ J.room)
    (hΓ : x ∈ range X.gamma) :
    dfV fiveModel J.axial C.strip.V x < 0 := by
  have hval := (J.crossing_values hx (subset_closure hΓ) 0).1
  have hheight : S.f C.p < S.f x := by
    obtain ⟨t,rfl⟩ := hΓ
    exact (originalOrbit_strict_heights X t).1
  have hax : 0 < B.pAxial x := by
    rw [← J.axial_eq hx,hval]
    exact Real.sqrt_pos.2 (mul_pos (by norm_num) (sub_pos.mpr hheight))
  exact ((J.rate_signs hx (η := 1) one_pos).2.2.2.1).mpr hax

theorem lower_piece_index_one_values {x : W U} (hx : x ∈ J.room)
    (hindex : Index S C.p = 1) (η : ℝ) :
    J.quadratic η x = (B.lowerNegativeCoord hindex x) ^ 2 -
      η * ‖lowerPerp X B.lower.tail.T (B.pRead x)‖ ^ 2 := by
  rw [J.quadratic_eq hx η,B.lowerNegativeCoord_sq hindex x]
  rfl

/-- The compact Lyapunov test from the endpoint calculation, in the
original relative model and with the field exposed. -/
def LowerLyapunovOn (J : OriginalLowerLyapunovPiece L)
    (V : (x : W U) → TangentSpace fiveModel x) (K : Set (W U)) (η : ℝ) : Prop :=
  IsCompact K ∧ K ⊆ S.f ⁻¹' Ioo C.a C.b ∧
    (∃ O : Set (W U), IsOpen O ∧ K ⊆ O ∧
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (J.quadratic η) O ∧
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ J.axial O) ∧
    (∀ x ∈ K, 0 ≤ dfV fiveModel (J.quadratic η) V x) ∧
    (∀ x ∈ K, x ∉ closure (range X.gamma) →
      0 < dfV fiveModel (J.quadratic η) V x ∨
        (dfV fiveModel (J.quadratic η) V x = 0 ∧ 0 < dfV fiveModel J.axial V x)) ∧
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∀ x ∈ K,
      dfV fiveModel (fun y => J.quadratic η y + μ * J.axial y) V x ≤ 0 →
        mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => J.quadratic η y + μ * J.axial y) x ≠ 0

/-- An arbitrary compact box in the admitted lower room has the actual
Lyapunov endpoint certificate for every compatible field there. -/
theorem lower_lyapunovOn_of_field {K : Set (W U)} (hK : IsCompact K) (hKR : K ⊆ J.room)
    {V : (x : W U) → TangentSpace fiveModel x} (hV : ∀ x ∈ K, V x = C.strip.V x)
    {η : ℝ} (hη : 0 < η) : J.LowerLyapunovOn V K η := by
  refine ⟨hK,fun _ hx => (J.N_safe (hKR hx).1).2.2.1,
    ⟨J.room,J.open_room,hKR,(J.smooth_lower η).2,(J.smooth_lower η).1⟩,?_,?_,?_⟩
  · intro x hx
    unfold dfV
    rw [hV x hx]
    exact (J.rate_signs (hKR hx) hη).1
  · intro x hx hΓ
    unfold dfV
    rw [hV x hx]
    exact J.off_orbit_rates (hKR hx) hΓ hη
  · exact ⟨1,one_pos,fun μ hμ _ x hx _ => J.lower_combined_nonzero (hKR hx) η hμ⟩

theorem lower_lyapunovOn {η : ℝ} (hη : 0 < η) : J.LowerLyapunovOn C.strip.V J.K η :=
  J.lower_lyapunovOn_of_field J.compact_K J.K_in_room (fun _ _ => rfl) hη

theorem lower_lyapunovOn_state_V
    (hV : ∀ x ∈ J.K, S.V x = C.strip.V x) {η : ℝ} (hη : 0 < η) :
    J.LowerLyapunovOn S.V J.K η :=
  J.lower_lyapunovOn_of_field J.compact_K J.K_in_room hV hη

theorem lower_rates_under_state_V {x : W U} (hx : x ∈ J.room)
    (hV : S.V x = C.strip.V x) (η : ℝ) :
    dfV fiveModel (J.quadratic η) S.V x =
      ModelField.theta (lowerChart C).r₀ (B.pRead x) *
        (2 * ‖negPart (lowerChart C).hk (B.pRead x)‖ ^ 2 +
         2 * η * ‖lowerPerp X B.lower.tail.T (B.pRead x)‖ ^ 2) ∧
    dfV fiveModel J.axial S.V x =
      -(ModelField.theta (lowerChart C).r₀ (B.pRead x) * B.pAxial x) := by
  obtain ⟨h₁,h₂⟩ := J.lower_rate_eq hx η S.V
  rw [h₁,h₂]
  unfold dfV
  rw [hV]
  exact ⟨B.lower_piece_quadratic_rate (J.room_in_extended hx) η,
    B.lower_piece_axial_rate (J.room_in_extended hx)⟩

/-- The two proved patches cover the original closed orbit through the
upper edge of its switch, on the same chart and cutoff data. -/
theorem lower_central_cover :
    lowerClosedOrbitPart X A.hi ⊆ interior J.K ∪ L.room := by
  intro x hx
  by_cases hs : S.f x ≤ J.m
  · exact Or.inl (J.orbit_in_interior ⟨hx.1,hs⟩)
  · right
    have hmid : J.m < S.f x := lt_of_not_ge hs
    have hcp : B.cp < S.f x := R.order.1.trans_lt
      (L.order.1.trans (J.order.1.trans hmid))
    have hcq : S.f x < B.cq := (show S.f x ≤ A.hi from hx.2).trans_lt
      (A.order.2.2.2.1.trans A.order.2.2.2.2)
    have hg : x ∈ range X.gamma := by
      have ho := hx.1
      rw [crossing_closure_range X] at ho
      apply ho.resolve_right
      intro hpq
      rcases (show x = C.p ∨ x = C.q by simpa only [mem_insert_iff,mem_singleton_iff] using hpq)
          with rfl | rfl
      · exact hcp.not_ge B.lower.sectionData.cut_lower.le
      · exact hcq.not_ge B.upper.cut_lt.le
    have hh := B.lower_piece_center_height (s := S.f x) ⟨hcp.le,hcq.le⟩
    obtain ⟨t,hγ⟩ := hg
    obtain ⟨u,hu⟩ := B.center_mem_orbit (S.f x)
    change X.gamma u = ascentCenter B (S.f x) at hu
    have hut : u = t := (crossing_height_strictAnti X).injective
      ((congrArg S.f hu).trans (hh.trans (congrArg S.f hγ).symm))
    have he : ascentCenter B (S.f x) = x := hu.symm.trans (hut ▸ hγ)
    rw [← he,L.room_eq_swept]
    exact mem_image_of_mem _ (show (S.f x,X.gamma B.lower.sectionData.τ) ∈
      Ioo L.l L.r ×ˢ commonRegularSection C B.cp L.V from
      ⟨⟨J.order.1.trans hmid,(show S.f x ≤ A.hi from hx.2).trans_lt L.order.2.2.1⟩,
        L.anchor_mem,B.lower.sectionData.section_height⟩)

end OriginalLowerLyapunovPiece
end Poincare4D.B2S
