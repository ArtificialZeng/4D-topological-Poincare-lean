import B2SUpperLyapunovCore

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

variable (B) (A : OriginalCommonBlendCutoffs B)

theorem isOpen_upperLyapunovRoom : IsOpen (upperLyapunovRoom B A) :=
  ((isOpen_interior.sdiff isClosed_closure).inter (isOpen_Ioo.preimage S.smooth.continuous)).inter
    ((isOpen_Ioi.preimage S.smooth.continuous).inter ((isOpen_qProfileDomain B.upper).inter
      (B.open_tube.union ((isOpen_upperNativeCore C).inter
        (isOpen_Ioi.preimage S.smooth.continuous)))))

omit [T2Space P] in
theorem upperEndSection_compact {V : Set (W U)} (hV : IsCompact (closure V)) :
    IsCompact (upperEndSection B V) :=
  (hV.inter_right (isClosed_singleton.preimage S.smooth.continuous)).image
    (C.flow.continuous_flow _)

omit [T2Space P] in
theorem upperEndSweep_compact {V : Set (W U)} (hV : IsCompact (closure V)) (l r : ℝ) :
    IsCompact (upperEndSweep B l r V) :=
  (isCompact_Icc.prod (upperEndSection_compact B hV)).image
    ((originalFlow_joint_continuous C).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))

omit [T2Space P] in
private theorem upperSweep_rebase (s : ℝ) (y : W U) :
    commonRegularMove C B.cq s (commonRegularMove C B.cp B.cq y) =
      commonRegularMove C B.cp s y := by
  unfold commonRegularMove
  rw [C.flow.add, show B.cp - B.cq + (B.cq - s) = B.cp - s by ring]

omit [T2Space P] in
theorem upperEndSweep_eq (l r : ℝ) (V : Set (W U)) :
    upperEndSweep B l r V =
      (fun z : ℝ × W U => commonRegularMove C B.cp z.1 z.2) ''
        (Icc l r ×ˢ (closure V ∩ S.f ⁻¹' {B.cp})) := by
  ext x
  constructor
  · rintro ⟨⟨s,z⟩,⟨hs,⟨y,hy,rfl⟩⟩,rfl⟩
    exact ⟨(s,y),⟨hs,hy⟩,(upperSweep_rebase B s y).symm⟩
  · rintro ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
    exact ⟨(s,commonRegularMove C B.cp B.cq y),⟨hs,⟨y,hy,rfl⟩⟩,upperSweep_rebase B s y⟩

private theorem upperTail_in_good (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D)
    (hhi : A.hi < B.cq) :
    closure (range X.gamma) ∩ S.f ⁻¹' Ici B.cq ⊆
      upperLyapunovRoom B A ∩ upperNativeCore C ∩ S.f ⁻¹' Ioi (upperNativeEndHeight B) := by
  intro x hx
  have hh : B.cq ≤ S.f x := hx.2
  have hband := original_closedOrbit_strictBand X hx.1
  have hsafe := hclear hx.1
  have hfloor : upperNativeEndHeight B < S.f x := (upperNativeEndHeight_lt_cut B).trans_le hh
  have hor := hx.1
  rw [crossing_closure_range X] at hor
  rcases hor with ⟨t,rfl⟩ | hor
  · have ht : t ≤ B.upper.τ := by
      by_contra! h
      have hs := (crossing_height_strictAnti X) h
      rw [Function.comp_apply, Function.comp_apply, B.upper.section_height] at hs
      exact hs.not_ge hh
    obtain ⟨hc,hr⟩ := upperNative_tail_ray B (ht.trans (by linarith [B.upper.time_pos]))
    have ha : B.qAxial (X.gamma t) = Real.sqrt (2 * (S.f C.q - S.f (X.gamma t))) := by
      change qArc _ _ (B.qRead (X.gamma t)) = _
      rw [hr,qArc_recombine _ _ (upperSectionDirection_norm B.upper)]
    have hQ : X.gamma t ∈ qProfileDomain B.upper := by
      refine ⟨Or.inl hc, ?_⟩
      change -(qProfileRadius C) < B.qAxial (X.gamma t) ∧ (B.qAxial (X.gamma t)) ^ 2 < qProfileSqSum C
      rw [ha, Real.sq_sqrt (by linarith [(originalOrbit_strict_heights X t).2])]
      exact ⟨by linarith [qProfileRadius_pos C, Real.sqrt_nonneg (2 * (S.f C.q - S.f (X.gamma t)))],
        by unfold qProfileSqSum; linarith [(originalOrbit_strict_heights X t).1]⟩
    exact ⟨⟨⟨⟨hsafe,hband⟩,hhi.trans_le hh,hQ,Or.inr ⟨hc,hfloor⟩⟩,hc⟩,hfloor⟩
  · rcases (by simpa using hor : x = C.p ∨ x = C.q) with rfl | rfl
    · exact False.elim (B.lower.sectionData.cut_lower.not_ge (B.height_order.le.trans hh))
    · have hc : C.q ∈ upperNativeCore C := upper_endpoint_core
      have hQ : C.q ∈ qProfileDomain B.upper :=
        (qProfile_mem_of_small_coord B.upper (Or.inl hc) (by
          rw [show upperExtendedModelChart C B.cq C.q = 0 from upper_endpoint_read B]
          rw [morseNorm_zero]
          exact qProfileRadius_pos C)).1
      exact ⟨⟨⟨⟨hsafe,hband⟩,hhi.trans_le hh,hQ,Or.inr ⟨hc,hfloor⟩⟩,hc⟩,hfloor⟩

private theorem upperCenter_in_good (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D)
    {s : ℝ} (hs : A.hi < s) (hsc : s < B.cq) :
    commonCenter B s ∈ upperLyapunovRoom B A ∩ {x | qProfileCutoff B.upper < B.qAxial x} := by
  have hs' : s ∈ Ioo B.cp B.cq :=
    ⟨(A.order.1.trans (A.order.2.1.trans A.order.2.2.1)).trans hs,hsc⟩
  have hx := B.center s hs'
  have hγ := commonCenter_on_orbit B s
  have hcl := subset_closure hγ
  have hp := qProfile_tube_axis B.upper hx.1.2 hγ
  refine ⟨⟨⟨hclear hcl,original_closedOrbit_strictBand X hcl⟩,?_,hp.2.2.1,Or.inl hx⟩,
    hp.2.1⟩
  change A.hi < S.f (commonCenter B s)
  rwa [commonCenter_height B (Ioo_subset_Icc_self hs')]

private theorem orbit_eq_upperCenter {x : W U} (hx : x ∈ range X.gamma)
    (hh : S.f x ∈ Icc B.cp B.cq) : x = commonCenter B (S.f x) := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,hu⟩ := commonCenter_on_orbit B (S.f (X.gamma t))
  have H := commonCenter_height B hh
  rw [← hu] at H
  rw [← hu, show u = t from (crossing_height_strictAnti X).injective H]

variable {A} {R : OriginalCommonCalibratedPatch A} (L : OriginalCentralLyapunovPatch R)

theorem exists_originalUpperLyapunovPiece
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (OriginalUpperLyapunovPiece B L) := by
  have hh : A.hi < B.cq := (L.order.2.2.1.trans L.order.2.2.2).trans_le R.order.2.2.2
  let K := closure (range X.gamma) ∩ S.f ⁻¹' Ici B.cq
  let G := upperLyapunovRoom B A ∩ upperNativeCore C ∩ S.f ⁻¹' Ioi (upperNativeEndHeight B)
  have hK : IsCompact K :=
    (crossing_closure_compact X).inter_right (isClosed_Ici.preimage S.smooth.continuous)
  have hG : IsOpen G := ((isOpen_upperLyapunovRoom B A).inter (isOpen_upperNativeCore C)).inter
    (isOpen_Ioi.preimage S.smooth.continuous)
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨cap,hcap,hKcap,hcapG,hcc⟩ :=
    exists_open_between_and_isCompact_closure hK hG (upperTail_in_good B A hclear hh)
  have hcenterQ : commonCenter B B.cq ∈ K :=
    ⟨subset_closure (commonCenter_on_orbit B B.cq),by
      change B.cq ≤ S.f (commonCenter B B.cq)
      rw [commonCenter_height B (right_mem_Icc.mpr B.height_order.le)]⟩
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hcap.preimage (commonCenter_continuous B)).mem_nhds (hKcap hcenterQ))
  let s₀ := (max a A.hi + B.cq) / 2
  have h₀ : max a A.hi < B.cq := max_lt ha hh
  have hms₀ : max a A.hi < s₀ := by dsimp [s₀]; linarith
  have has₀ : a < s₀ := (le_max_left _ _).trans_lt hms₀
  have hhis₀ : A.hi < s₀ := (le_max_right _ _).trans_lt hms₀
  have hs₀cq : s₀ < B.cq := by dsimp [s₀]; linarith
  let s₁ := (A.hi + min L.r s₀) / 2
  have h₁ : A.hi < min L.r s₀ := lt_min L.order.2.2.1 hhis₀
  have hhis₁ : A.hi < s₁ := by dsimp [s₁]; linarith
  have hs₁m : s₁ < min L.r s₀ := by dsimp [s₁]; linarith
  have hs₁r : s₁ < L.r := hs₁m.trans_le (min_le_left _ _)
  have hs₁s₀ : s₁ < s₀ := hs₁m.trans_le (min_le_right _ _)
  let l := (A.hi + s₁) / 2
  let r := (s₀ + B.cq) / 2
  have hl : A.hi < l := by dsimp [l]; linarith
  have hls₁ : l < s₁ := by dsimp [l]; linarith
  have hs₀r : s₀ < r := by dsimp [r]; linarith
  have hrcq : r < B.cq := by dsimp [r]; linarith
  let H := upperLyapunovRoom B A ∩ {x | qProfileCutoff B.upper < B.qAxial x}
  have hax : ContinuousOn B.qAxial (upperLyapunovRoom B A) := by
    let d := upperNativeChart C
    have he : ⇑(qArcL d.hk (upperSectionDirection B.upper)) =
        qArc d.hk (upperSectionDirection B.upper) :=
      funext (qArcL_apply d.hk (upperSectionDirection B.upper))
    change ContinuousOn (qArc d.hk (upperSectionDirection B.upper) ∘ B.qRead) _
    rw [← he]
    exact (qArcL d.hk (upperSectionDirection B.upper)).continuous.comp_continuousOn
      (B.upper.extension_smooth.continuousOn.mono (fun _ hx => hx.2.2.1.1))
  have hH : IsOpen H :=
    hax.isOpen_inter_preimage (isOpen_upperLyapunovRoom B A) isOpen_Ioi
  have hcov : commonCenter B '' Icc l r ⊆ H := by
    rintro _ ⟨s,hs,rfl⟩
    exact upperCenter_in_good B A hclear (hl.trans_le hs.1) (hs.2.trans_lt hrcq)
  obtain ⟨V,hV,hanchor,hcomp,hcl,hsw⟩ := exists_uniform_flow_patch B hH hcov
  have hsw' : upperEndSweep B l r V ⊆ H := by
    rw [upperEndSweep_eq B]
    rintro _ ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
    exact hsw y hy.1 s hs
  have hcapInterior : cap ⊆ interior (upperEndSweep B l r V ∪ closure cap) :=
    interior_maximal (subset_closure.trans subset_union_right) hcap
  let U' := calibratedSubTube B l r V
  have hUo : IsOpen U' := B.open_tube.inter
    ((isOpen_Ioo.preimage S.smooth.continuous).inter (hV.preimage B.projection_smooth.1.continuous))
  have hUsub : U' ⊆ upperEndSweep B l r V := by
    rw [upperEndSweep_eq B]
    intro x hx
    exact ⟨(S.f x,C.flow.π B.cp x),⟨Ioo_subset_Icc_self hx.2.1,
      subset_closure hx.2.2,(B.project_p x hx.1).2⟩,B.inverse_p x hx.1⟩
  have hUint : U' ⊆ interior (upperEndSweep B l r V ∪ closure cap) :=
    interior_maximal (hUsub.trans subset_union_left) hUo
  refine ⟨⟨l,s₁,r,⟨hl,hls₁,hs₁r,hs₁s₀.trans hs₀r,hrcq⟩,V,hV,hanchor,hcomp,hcl,hsw',
    cap,hcap,hcc,hcapG,hKcap,?_,?_⟩⟩
  · have hs₀band : s₀ ∈ Ioo B.cp B.cq :=
      ⟨(A.order.1.trans (A.order.2.1.trans A.order.2.2.1)).trans hhis₀,hs₀cq⟩
    have hsection : C.flow.π B.cp (commonCenter B s₀) = X.gamma B.lower.sectionData.τ :=
      (B.project_move _ ⟨B.orbit_in_V,B.lower.sectionData.section_height⟩
        s₀ (Ioo_subset_Icc_self hs₀band)).1
    refine ⟨s₀, ⟨hs₁s₀,hs₀r⟩, hab ⟨has₀,hs₀cq.trans hb⟩,
      interior_maximal hUsub hUo ?_⟩
    exact ⟨B.center s₀ hs₀band,by
      change S.f (commonCenter B s₀) ∈ Ioo l r
      rw [commonCenter_height B (Ioo_subset_Icc_self hs₀band)]
      exact ⟨hls₁.trans hs₁s₀,hs₀r⟩,
      by change C.flow.π B.cp (commonCenter B s₀) ∈ V; rwa [hsection]⟩
  · intro x hx
    have hstart : s₁ ≤ S.f x := hx.2
    by_cases hcut : B.cq ≤ S.f x
    · exact hcapInterior (hKcap ⟨hx.1,hcut⟩)
    have hbelow : S.f x < B.cq := lt_of_not_ge hcut
    have hlo : B.cp < S.f x :=
      ((A.order.1.trans (A.order.2.1.trans A.order.2.2.1)).trans hhis₁).trans_le hstart
    have hγ : x ∈ range X.gamma := by
      have H := hx.1
      rw [crossing_closure_range X] at H
      refine H.resolve_right ?_
      intro he
      rcases (by simpa using he : x = C.p ∨ x = C.q) with rfl | rfl
      · exact B.lower.sectionData.cut_lower.not_ge hlo.le
      · exact B.upper.cut_lt.not_ge hbelow.le
    have he := orbit_eq_upperCenter B hγ ⟨hlo.le,hbelow.le⟩
    by_cases h₀x : s₀ ≤ S.f x
    · apply hcapInterior
      rw [he]
      exact hab ⟨has₀.trans_le h₀x,hbelow.trans hb⟩
    · apply hUint
      have hxD : x ∈ B.domain := by
        rw [he]
        exact B.center (S.f x) ⟨hlo,hbelow⟩
      have hp := (B.project_move _ ⟨B.orbit_in_V,B.lower.sectionData.section_height⟩
        (S.f x) ⟨hlo.le,hbelow.le⟩).1
      have hpx : C.flow.π B.cp x = X.gamma B.lower.sectionData.τ := by
        rw [he]
        exact hp
      exact ⟨hxD,⟨hls₁.trans_le hstart,(lt_of_not_ge h₀x).trans hs₀r⟩,by
        change C.flow.π B.cp x ∈ V
        rwa [hpx]⟩

end Poincare4D.B2S
