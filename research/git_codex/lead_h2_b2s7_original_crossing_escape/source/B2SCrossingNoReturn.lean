import B2SCrossingEscape

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

/-- The entire original closed orbit lies strictly inside the actual height window. -/
theorem original_closedOrbit_strictBand (X : OneCrossing C) :
    closure (range X.gamma) ⊆ S.f ⁻¹' Ioo C.a C.b := by
  have hanti := (crossing_height_strictAnti X).antitone
  have hl := S.smooth.continuous.continuousAt.tendsto.comp X.lower_limit
  have hu := S.smooth.continuous.continuousAt.tendsto.comp X.upper_limit
  have hwindow := C.window
  rw [crossing_closure_range X]
  rintro z (⟨t, rfl⟩ | hz)
  · exact ⟨hwindow.2.1.trans_le
        (le_of_tendsto hl ((eventually_ge_atTop t).mono fun _ h => hanti h)),
      (ge_of_tendsto hu ((eventually_le_atBot t).mono fun _ h => hanti h)).trans_lt hwindow.2.2.2.1⟩
  · rcases (show z = C.p ∨ z = C.q by simpa using hz) with rfl | rfl
    · exact ⟨hwindow.2.1, hwindow.2.2.1.trans hwindow.2.2.2.1⟩
    · exact ⟨hwindow.2.1.trans hwindow.2.2.1, hwindow.2.2.2.1⟩

/-- Compact finite arcs based outside the closed orbit can be separated
uniformly from it on a neighborhood of the basepoint. -/
private theorem original_arc_separation (X : OneCrossing C) {z : W U}
    (hz : z ∉ closure (range X.gamma)) (T : ℝ) :
    ∃ O N : Set (W U), IsOpen O ∧ closure (range X.gamma) ⊆ O ∧ N ∈ 𝓝 z ∧
      ∀ y ∈ N, ∀ t ∈ uIcc 0 T, C.flow.flow t y ∉ O := by
  let Γ := closure (range X.gamma)
  let arc := (fun t => C.flow.flow t z) '' uIcc 0 T
  have hA : IsCompact arc := isCompact_uIcc.image
    ((originalFlow_joint_continuous C).comp (continuous_id.prodMk continuous_const))
  have hdisj : Disjoint Γ arc := by
    rw [Set.disjoint_left]
    rintro _ hw ⟨t, _, rfl⟩
    apply hz
    have h : C.flow.flow (-t) (C.flow.flow t z) ∈ Γ := by
      change C.flow.flow (-t) (C.flow.flow t z) ∈ closure (range X.gamma)
      rw [← crossing_flow_image_closure X (-t)]
      exact mem_image_of_mem _ hw
    rwa [C.flow.flow_neg_flow] at h
  obtain ⟨O, N', hO, hN', hΓO, hAN', hON'⟩ :=
    SeparatedNhds.of_isCompact_isCompact (crossing_closure_compact X) hA hdisj
  have hev : ∀ᶠ y in 𝓝 z, ∀ t ∈ uIcc 0 T, C.flow.flow t y ∈ N' := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually (x₀ := z)
    intro t ht
    have hc : ContinuousAt (fun u : W U × ℝ => C.flow.flow u.2 u.1) (z, t) :=
      ((originalFlow_joint_continuous C).comp continuous_swap).continuousAt
    exact hc.preimage_mem_nhds (hN'.mem_nhds (hAN' ⟨t, ht, rfl⟩))
  exact ⟨O, _, hO, hΓO, hev, fun _ hy t ht htO =>
    Set.disjoint_left.mp hON' htO (hy t ht)⟩

/-- Native port of the finite-cover argument in CrossFieldDynamics.exists_noReturn.
The exact compact height band and escape theorem supply the two possible exits. -/
private theorem original_noReturn_in_band (X : OneCrossing C)
    {O : Set (W U)} (hO : IsOpen O) (hΓO : closure (range X.gamma) ⊆ O)
    (hOb : O ⊆ S.f ⁻¹' Icc C.a C.b) :
    ∃ V : Set (W U), IsOpen V ∧ closure (range X.gamma) ⊆ V ∧ V ⊆ O ∧
      OriginalNoReturn C O V := by
  let Γ := closure (range X.gamma)
  let B := S.f ⁻¹' Icc C.a C.b
  let K := B \ O
  have hK : IsCompact K := (originalBand_compact C).diff hO
  have hmono := C.flow.f_flow_antitone (original_height_smooth_five S)
  have hsep : ∀ z ∈ K, ∃ A N : Set (W U), IsOpen A ∧ Γ ⊆ A ∧ N ∈ 𝓝 z ∧
      ((∀ y ∈ N, ∀ t : ℝ, 0 ≤ t → C.flow.flow t y ∈ B → C.flow.flow t y ∉ A) ∨
        (∀ y ∈ N, ∀ t : ℝ, t ≤ 0 → C.flow.flow t y ∈ B → C.flow.flow t y ∉ A)) := by
    intro z hz
    have hzΓ : z ∉ Γ := fun h => hz.2 (hΓO h)
    rcases originalCrossingEscape_holds X z hz.1 hzΓ with ⟨T, hT, hlt⟩ | ⟨T, hT, hgt⟩
    · obtain ⟨A, N, hA, hΓA, hN, havoid⟩ := original_arc_separation X hzΓ T
      have hN' : {y | S.f (C.flow.flow T y) < C.a} ∈ 𝓝 z :=
        (S.smooth.continuous.comp (C.flow.continuous_flow T)).continuousAt.preimage_mem_nhds
          (isOpen_Iio.mem_nhds hlt)
      refine ⟨A, _, hA, hΓA, inter_mem hN hN', Or.inl ?_⟩
      intro y hy t ht htb
      rcases le_or_gt t T with h | h
      · exact havoid y hy.1 t (by rw [uIcc_of_le hT.le]; exact ⟨ht, h⟩)
      · exact False.elim (not_lt_of_ge htb.1 ((hmono y h.le).trans_lt hy.2))
    · obtain ⟨A, N, hA, hΓA, hN, havoid⟩ := original_arc_separation X hzΓ T
      have hN' : {y | C.b < S.f (C.flow.flow T y)} ∈ 𝓝 z :=
        (S.smooth.continuous.comp (C.flow.continuous_flow T)).continuousAt.preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hgt)
      refine ⟨A, _, hA, hΓA, inter_mem hN hN', Or.inr ?_⟩
      intro y hy t ht htb
      rcases le_or_gt T t with h | h
      · exact havoid y hy.1 t (by rw [uIcc_of_ge hT.le]; exact ⟨h, ht⟩)
      · exact False.elim (not_lt_of_ge htb.2 (hy.2.trans_le (hmono y h.le)))
  choose! A N hA hΓA hN hdir using hsep
  obtain ⟨J, hJK, hcov⟩ := hK.elim_nhds_subcover N hN
  refine ⟨O ∩ ⋂ z ∈ J, A z, hO.inter (isOpen_biInter_finset fun z hz => hA z (hJK z hz)),
    fun z hz => ⟨hΓO hz, mem_iInter₂.mpr fun j hj => hΓA j (hJK j hj) hz⟩,
    inter_subset_left, ?_⟩
  intro x hx s t hs hst hsO htV
  have hxb : x ∈ B := hOb hx.1
  have htb : C.flow.flow t x ∈ B := hOb htV.1
  have hsx : S.f (C.flow.flow s x) ≤ S.f x := by
    simpa only [C.flow.initial] using hmono x hs
  have hsK : C.flow.flow s x ∈ K :=
    ⟨⟨htb.1.trans (hmono x hst), hsx.trans hxb.2⟩, hsO⟩
  obtain ⟨z, hz, hsz⟩ := mem_iUnion₂.mp (hcov hsK)
  rcases hdir z (hJK z hz) with hp | hq
  · have h := hp _ hsz (t - s) (sub_nonneg.mpr hst)
    rw [C.flow.add, add_sub_cancel] at h
    exact h htb (mem_iInter₂.mp htV.2 z hz)
  · have h := hq _ hsz (-s) (neg_nonpos.mpr hs)
    rw [C.flow.flow_neg_flow] at h
    exact h hxb (mem_iInter₂.mp hx.2 z hz)

/-- The returned inner neighborhood has compact closure within the prescribed
outer room intersected with the literal original band. -/
theorem originalCrossingNoReturn_holds (X : OneCrossing C)
    {O : Set (W U)} (hO : IsOpen O) (hΓO : closure (range X.gamma) ⊆ O) :
    OriginalCrossingNoReturn X O := by
  let G := O ∩ S.f ⁻¹' Ioo C.a C.b
  have hG : IsOpen G := hO.inter (isOpen_Ioo.preimage S.smooth.continuous)
  have hΓG : closure (range X.gamma) ⊆ G := fun _ hx =>
    ⟨hΓO hx, original_closedOrbit_strictBand X hx⟩
  have hGb : G ⊆ S.f ⁻¹' Icc C.a C.b := fun _ hx => Ioo_subset_Icc_self hx.2
  obtain ⟨V₀, hV₀, hΓV₀, hV₀G, hreturn⟩ := original_noReturn_in_band X hG hΓG hGb
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨V, hV, hΓV, hclV, hcomp⟩ :=
    exists_open_between_and_isCompact_closure (crossing_closure_compact X) hV₀ hΓV₀
  have hVO : closure V ⊆ O ∩ S.f ⁻¹' Icc C.a C.b :=
    (hclV.trans hV₀G).trans fun _ hx => ⟨hx.1, hGb hx⟩
  refine ⟨V, hV, hΓV, hcomp, hVO, ?_⟩
  intro x hx s t hs hst hsG ht
  have hsub : V ⊆ V₀ := subset_closure.trans hclV
  exact hreturn x (hsub hx) s t hs hst
    (fun h => hsG ⟨h.1, hGb h⟩) (hsub ht)

end Poincare4D.B2S
