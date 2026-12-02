import B2SWholeLyapunovMiddle
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap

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

theorem spatial_cutoff {K G : Set (W U)} (hK : IsCompact K)
    (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ (χ : W U → ℝ) (N : Set (W U)), IsOpen N ∧ K ⊆ N ∧ N ⊆ G ∧
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ G ∧
      EqOn χ 1 N ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  run_tac
    let n := (Lean.Name.num `_private.B2SCommonRegularCutoff 0) ++ `Poincare4D.B2S.exists_commonSpatialCutoff
    let e ← Lean.Meta.mkConstWithFreshMVarLevels n
    let goal ← Lean.Elab.Tactic.getMainGoal
    Lean.Elab.Tactic.replaceMainGoal (← goal.apply e)
  exacts [hK,hG,hKG]

omit [T2Space P] in
theorem agrees_on_upper_overlap (J : OriginalLowerLyapunovPiece L)
    (Q : OriginalUpperLyapunovPiece B L) (E : OriginalUpperSupportedProfiles Q) (η : ℝ) :
    EqOn J.axial E.axial (E.O ∩ Q.overlap) ∧
      EqOn (J.quadratic η) (E.quadratic η) (E.O ∩ Q.overlap) := by
  obtain ⟨ha,hq⟩ := E.equality_on_old_pure_q_overlap η
  exact ⟨fun _ hx => (J.central_blend_eq _ _ hx.2.1.1).trans (ha hx).symm,
    fun _ hx => (J.central_blend_eq _ _ hx.2.1.1).trans (hq hx).symm⟩

theorem upper_overlap_meets_orbit (J : OriginalLowerLyapunovPiece L)
    (Q : OriginalUpperLyapunovPiece B L) (E : OriginalUpperSupportedProfiles Q) {r : ℝ}
    (hr : 0 < r) : commonCenter B Q.start ∈ left J Q r ∩ right E := by
  have hx := E.overlap_contains_start
  exact ⟨⟨Or.inr (orbit_in_middle (subset_closure (commonCenter_on_orbit B _)) hx.2.1.1 hr),
    Or.inr hx.2⟩, hx.1, Or.inr hx.2⟩

theorem lower_overlap_meets_orbit (J : OriginalLowerLyapunovPiece L) {r : ℝ} (hr : 0 < r) :
    commonCenter B J.m ∈ J.room ∩ middle L r := by
  have hm : J.m < A.hi := J.order.2.1.trans (J.order.2.2.1.trans (J.order.2.2.2.trans A.order.2.2.1))
  have hs : J.m ∈ Ioo L.l L.r := ⟨J.order.1,hm.trans L.order.2.2.1⟩
  have ht : J.m ∈ Icc B.cp B.cq :=
    ⟨R.order.1.trans (L.order.1.le.trans hs.1.le),
      hs.2.le.trans (L.order.2.2.2.le.trans R.order.2.2.2)⟩
  have hcl := subset_closure (commonCenter_on_orbit B J.m)
  refine ⟨J.K_in_room (interior_subset (J.orbit_in_interior ⟨hcl,?_⟩)),
    orbit_in_middle hcl (central_center hs) hr⟩
  change S.f (commonCenter B J.m) ≤ J.m
  rw [commonCenter_height B ht]

def paste (Pset : Set (W U)) (χ p q : W U → ℝ) (x : W U) : ℝ :=
  χ x * (if x ∈ Pset then p x else q x)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem paste_smooth {Pset V G : Set (W U)} {χ p q : W U → ℝ}
    (hU : IsOpen Pset) (hV : IsOpen V) (hG : G ⊆ Pset ∪ V)
    (hχ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ ⊆ G)
    (hp : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ p Pset) (hq : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ q V)
    (he : EqOn p q (Pset ∩ V)) : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (paste Pset χ p q) := by
  intro x
  by_cases hx : x ∈ G
  · rcases hG hx with h | h
    · refine (hχ.contMDiffAt.mul (hp.contMDiffAt (hU.mem_nhds h))).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds h] with y hy
      simp only [paste,ite_eq_left hy,Pi.mul_apply]
    · refine (hχ.contMDiffAt.mul (hq.contMDiffAt (hV.mem_nhds h))).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds h] with y hy
      by_cases hu : y ∈ Pset
      · simp only [paste,ite_eq_left hu,he ⟨hu,hy⟩,Pi.mul_apply]
      · simp only [paste,ite_eq_right hu,Pi.mul_apply]
  · have hn := (isClosed_tsupport χ).isOpen_compl.mem_nhds (show x ∉ tsupport χ from fun h => hx (hs h))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    simp [paste,image_eq_zero_of_notMem_tsupport hy]

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem paste_support {Pset : Set (W U)} {χ p q : W U → ℝ} :
    tsupport (paste Pset χ p q) ⊆ tsupport χ :=
  tsupport_mul_subset_left

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem paste_germ_left {Pset N : Set (W U)} {χ p q : W U → ℝ} {x : W U}
    (hU : IsOpen Pset) (hN : IsOpen N) (hχ : EqOn χ 1 N) (hx : x ∈ Pset) (hn : x ∈ N) :
    paste Pset χ p q =ᶠ[𝓝 x] p := by
  filter_upwards [hU.mem_nhds hx,hN.mem_nhds hn] with y hy hny
  simp only [paste,ite_eq_left hy,hχ hny,Pi.one_apply,one_mul]

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem paste_germ_right {Pset V N : Set (W U)} {χ p q : W U → ℝ} {x : W U}
    (hV : IsOpen V) (hN : IsOpen N) (hχ : EqOn χ 1 N) (he : EqOn p q (Pset ∩ V))
    (hx : x ∈ V) (hn : x ∈ N) : paste Pset χ p q =ᶠ[𝓝 x] q := by
  filter_upwards [hV.mem_nhds hx,hN.mem_nhds hn] with y hy hny
  by_cases hu : y ∈ Pset
  · simp only [paste,ite_eq_left hu,hχ hny,Pi.one_apply,one_mul,he ⟨hu,hy⟩]
  · simp only [paste,ite_eq_right hu,hχ hny,Pi.one_apply,one_mul]

/-- These two verified profiles use one plateau on a fixed compact
neighborhood of the original orbit. The differential bound is uniform in the
single coefficient used for the axial profile at both ends and in the middle. -/
structure GluedProfiles (X : OneCrossing C) where
  K : Set (W U)
  compact_K : IsCompact K
  covers : closure (range X.gamma) ⊆ interior K
  safe : K ⊆ originalCancellationRoom D
  physical : ∀ x ∈ K, nativeModel.IsInteriorPoint x
  strip : K ⊆ S.f ⁻¹' Ioo C.a C.b
  quadratic : W U → ℝ
  axial : W U → ℝ
  smoothQ : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ quadratic
  smoothA : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ axial
  compactQ : HasCompactSupport quadratic
  compactA : HasCompactSupport axial
  support_safe : tsupport quadratic ∪ tsupport axial ⊆ originalCancellationRoom D
  quad_nonnegative : ∀ x ∈ K, 0 ≤ dfV fiveModel quadratic C.strip.V x
  off_crossing : ∀ x ∈ K, x ∉ closure (range X.gamma) →
    0 < dfV fiveModel quadratic C.strip.V x ∨
      (dfV fiveModel quadratic C.strip.V x = 0 ∧ 0 < dfV fiveModel axial C.strip.V x)
  μ₀ : ℝ
  μ₀_pos : 0 < μ₀
  differential : ∀ μ ∈ Ioc 0 μ₀, ∀ x ∈ K,
    mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => quadratic y + μ * axial y) x ≠ 0

theorem exists_gluedProfiles (L : OriginalCentralLyapunovPatch R)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (GluedProfiles X) := by
  obtain ⟨J,_,_,_⟩ := OriginalLowerLyapunovPiece.exists_originalLowerLyapunovCoverage L hclear
  obtain ⟨Q,⟨E⟩⟩ := exists_originalUpperSupportedLyapunovPiece L hclear
  obtain ⟨e,he,ha⟩ := J.central_ascent_on_switch
  let η := min e L.η₀
  have hη : 0 < η := lt_min he L.η₀_pos
  have hηL : η ∈ Ioc 0 L.η₀ := ⟨hη,min_le_right _ _⟩
  obtain ⟨r,μ₀,hr,hμ₀,hascent⟩ := ha η ⟨hη,min_le_left _ _⟩
  let Pset := left J Q r
  let Qset := right E
  let G := (Pset ∪ Qset) ∩
    (originalCancellationRoom D ∩ ({x | nativeModel.IsInteriorPoint x} ∩ S.f ⁻¹' Ioo C.a C.b))
  have hp := open_left J Q r
  have hq := open_right Q E
  have hG : IsOpen G := (hp.union hq).inter ((isOpen_interior.sdiff isClosed_closure).inter
    ((nativeModel.isOpen_interior (n := ∞) (by simp)).inter (isOpen_Ioo.preimage S.smooth.continuous)))
  have hΓG : closure (range X.gamma) ⊆ G := fun x hx =>
    ⟨orbit_covered J Q E hr hx,hclear hx,crossing_closure_physical_interior X x hx,
      original_closedOrbit_strictBand X hx⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨V,hV,hΓV,hVG,hK⟩ := exists_open_between_and_isCompact_closure
    (crossing_closure_compact X) hG hΓG
  obtain ⟨χ,N,hN,hKN,_,hχ,hχc,hχG,hχ1,_⟩ := spatial_cutoff hK hG hVG
  let F := paste Pset χ (J.quadratic η) (E.quadratic η)
  let H := paste Pset χ J.axial E.axial
  obtain ⟨heA,heQ⟩ := agrees_on_upper_overlap J Q E η
  have heA' : EqOn J.axial E.axial (Pset ∩ Qset) :=
    fun _ h => heA (upper_overlap J Q E h.1 h.2)
  have heQ' : EqOn (J.quadratic η) (E.quadratic η) (Pset ∩ Qset) :=
    fun _ h => heQ (upper_overlap J Q E h.1 h.2)
  have hleft : Pset ⊆ J.room ∪ L.room := by
    intro x hx
    rcases hx.1 with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  have hsm := J.smooth_on_union η
  have hsQ : tsupport F ⊆ tsupport χ := paste_support
  have hsA : tsupport H ⊆ tsupport χ := paste_support
  have hl {x : W U} (hx : x ∈ closure V) (hxP : x ∈ Pset) :
      F =ᶠ[𝓝 x] J.quadratic η ∧ H =ᶠ[𝓝 x] J.axial :=
    ⟨paste_germ_left hp hN hχ1 hxP (hKN hx),paste_germ_left hp hN hχ1 hxP (hKN hx)⟩
  have hqg {x : W U} (hx : x ∈ closure V) (hxQ : x ∈ Qset) :
      F =ᶠ[𝓝 x] E.quadratic η ∧ H =ᶠ[𝓝 x] E.axial :=
    ⟨paste_germ_right hq hN hχ1 heQ' hxQ (hKN hx),
      paste_germ_right hq hN hχ1 heA' hxQ (hKN hx)⟩
  have hsign : ∀ x ∈ closure V, 0 ≤ dfV fiveModel F C.strip.V x ∧
      (x ∉ closure (range X.gamma) → 0 < dfV fiveModel F C.strip.V x ∨
        (dfV fiveModel F C.strip.V x = 0 ∧ 0 < dfV fiveModel H C.strip.V x)) := by
    intro x hx
    rcases (hVG hx).1 with hp' | hq'
    · rw [germ_rate (hl hx hp').1,germ_rate (hl hx hp').2]
      rcases hp'.1 with hJ | hL
      · exact ⟨(J.rate_signs hJ hη).1,fun h => J.off_orbit_rates hJ h hη⟩
      · have ht := J.central_rate_signs hL.1 hηL
        refine ⟨?_,fun hoff => Or.inl (ht.2.1.mpr (fun h => hoff (subset_closure h)))⟩
        by_cases hh : x ∈ range X.gamma
        · exact (ht.2.2.mpr hh).ge
        · exact (ht.2.1.mpr hh).le
    · rw [germ_rate (hqg hx hq').1,germ_rate (hqg hx hq').2]
      exact ⟨(E.rate_signs hq'.1 hη).1,(E.rate_signs hq'.1 hη).2.1⟩
  refine ⟨{
    K := closure V
    compact_K := hK
    covers := hΓV.trans (interior_maximal subset_closure hV)
    safe := fun _ h => (hVG h).2.1
    physical := fun _ h => (hVG h).2.2.1
    strip := fun _ h => (hVG h).2.2.2
    quadratic := F
    axial := H
    smoothQ := paste_smooth hp hq (fun _ h => h.1) hχ hχG (hsm.2.mono hleft)
      ((E.smooth η).2.contMDiffOn) heQ'
    smoothA := paste_smooth hp hq (fun _ h => h.1) hχ hχG (hsm.1.mono hleft)
      ((E.smooth η).1.contMDiffOn) heA'
    compactQ := hχc.of_isClosed_subset (isClosed_tsupport _) hsQ
    compactA := hχc.of_isClosed_subset (isClosed_tsupport _) hsA
    support_safe := (union_subset hsQ hsA).trans (hχG.trans fun _ h => h.2.1)
    quad_nonnegative := fun x hx => (hsign x hx).1
    off_crossing := fun x hx => (hsign x hx).2
    μ₀ := μ₀
    μ₀_pos := hμ₀
    differential := ?_ }⟩
  intro μ hμ x hx
  rcases (hVG hx).1 with hp' | hq'
  · have h := hl hx hp'
    apply germ_nonzero (pair_germ h.1 h.2 μ)
    rcases hp'.1 with hJ | hL
    · exact J.lower_combined_nonzero hJ η hμ.1
    · exact middle_nonzero J hηL hascent hμ hL
  · have h := hqg hx hq'
    exact germ_nonzero (pair_germ h.1 h.2 μ) (E.mixed_profile_noncritical hq'.1 η hμ.1)

end WholeLyapunov
end Poincare4D.B2S
