import B2SBornDeeperSlice

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

/-- The actual old regular carrier away from the closed collar and birth support. -/
def nonlocalOldRegion (F : NativeBirthField B O) : Set (W U) :=
  nativeModel.interior (W U) ∩ ((interior Z.carrier \ closure D.N) ∩ ((Crit S)ᶜ ∩ F.Kᶜ))

theorem isOpen_nonlocalOldRegion (F : NativeBirthField B O) : IsOpen (nonlocalOldRegion F) :=
  (nativeModel.isOpen_interior (n := ∞) (by simp)).inter
    ((isOpen_interior.sdiff isClosed_closure).inter
      (S.critical.isClosed.isOpen_compl.inter F.compact.isClosed.isOpen_compl))

variable {F : NativeBirthField B O}

omit [T2Space P] in
theorem nonlocalOldRegion_oldRate {x : W U} (hx : x ∈ nonlocalOldRegion F) :
    dfV fiveModel S.f S.V x < 0 :=
  S.negative x (interior_subset hx.2.1.1)
    (fun h => hx.2.2.1 ⟨interior_subset hx.2.1.1,h⟩)

omit [T2Space P] in
theorem nonlocalOldRegion_height : EqOn B.f S.f (nonlocalOldRegion F) :=
  fun x hx => (B.germ_off x (fun h => hx.2.2.2 (F.contains_height_support h))).eq_of_nhds

omit [T2Space P] in
theorem nonlocalOldRegion_bornRegular : nonlocalOldRegion F ⊆ bornRegularRegion F := by
  intro x hx
  have hn : x ∉ F.K := hx.2.2.2
  have hf := (B.germ_off x (fun h => hn (F.contains_height_support h))).mfderiv_eq
    (I := fiveModel) (I' := IR)
  have hEq : dfV fiveModel B.f F.V x = dfV fiveModel S.f S.V x := by
    unfold dfV
    rw [F.eq_off x hn]
    exact congrArg (fun L : TangentSpace fiveModel x →L[ℝ] ℝ => L (S.V x)) hf
  refine ⟨hx.1,hx.2.1,?_⟩
  change dfV fiveModel B.f F.V x < 0
  rw [hEq]
  exact nonlocalOldRegion_oldRate hx

theorem NativeBornTubeFlow.eq_old_nonlocal {K : Set (W U)} (N : NativeBornTubeFlow F K)
    {x : W U} (hN : x ∈ N.region) (hx : x ∈ nonlocalOldRegion F) :
    N.field x = originalOldUnit S x :=
  congrArg (fun v : TangentBundle fiveModel (W U) => (show E5 from v.2))
    (N.germ_old hN hx.2.2.2).eq_of_nhds

/-- Side control is a geometric forward line condition in an actual old
flowbox through each lateral point. Interior points need no side data. -/
structure OriginalOldStrip (F : NativeBirthField B O) (lo hi : ℝ) where
  K : Set (W U)
  compact : IsCompact K
  clear : K ⊆ nonlocalOldRegion F
  band : ∀ x ∈ K, S.f x ∈ Icc lo hi
  side : ∀ x ∈ K, S.f x ∈ Ioo lo hi →
    x ∈ interior K ∨
      ∃ (p : W U) (Q : OriginalOldFlowbox S p) (y : E5), y ∈ Q.chart.source ∧ Q.chart y = x ∧
        ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ s → Q.chart (y - s • axis 1) ∈ K

omit [T2Space P] in
theorem originalOldStrip_fullSlab {lo hi : ℝ}
    (hc : IsCompact (S.f ⁻¹' Icc lo hi)) (hs : S.f ⁻¹' Icc lo hi ⊆ nonlocalOldRegion F) :
    ∃ C : OriginalOldStrip F lo hi, C.K = S.f ⁻¹' Icc lo hi := by
  refine ⟨⟨_,hc,hs,fun _ hx => hx,?_⟩,rfl⟩
  intro x _ hx
  exact Or.inl (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((isOpen_Ioo.preimage S.smooth.continuous).mem_nhds hx)
      (preimage_mono Ioo_subset_Icc_self)))

theorem OriginalOldStrip.exists_flow {lo hi : ℝ} (C : OriginalOldStrip F lo hi) :
    ∃ N : NativeBornTubeFlow F C.K, tsupport N.field ⊆ nonlocalOldRegion F :=
  exists_nativeBornTubeFlow_in F C.compact (isOpen_nonlocalOldRegion F)
    C.clear nonlocalOldRegion_bornRegular

theorem OriginalOldStrip.forward_germ {lo hi : ℝ} (C : OriginalOldStrip F lo hi)
    (N : NativeBornTubeFlow F C.K) {x : W U} (hx : x ∈ C.K) (hh : S.f x ∈ Ioo lo hi) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → N.flow x t ∈ C.K := by
  rcases C.side x hx hh with hint | ⟨p,Q,y,hy,hyx,hline⟩
  · have h := (N.integral x).continuous.continuousAt.eventually_mem
        (show interior C.K ∈ 𝓝 (N.flow x 0) by rw [N.zero]; exact isOpen_interior.mem_nhds hint)
    filter_upwards [h] with t ht _
    exact interior_subset ht
  · let γ := Q.motion.flow x
    have hxR := N.tube_in hx
    have hxQ := Q.target_in (hyx ▸ Q.chart.map_source hy)
    have h0 : γ 0 = x := Q.motion.zero x
    have hγ : Continuous γ := (Q.motion.integral x).continuous
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈
        (N.region ∩ nonlocalOldRegion F) ∩ Q.motion.region :=
      hγ.continuousAt.eventually_mem
        (((N.open_region.inter (isOpen_nonlocalOldRegion F)).inter Q.motion.open_region).mem_nhds
          (h0.symm ▸ ⟨⟨hxR,C.clear hx⟩,hxQ⟩))
    have hcurve : IsMIntegralCurveAt γ N.field 0 := by
      filter_upwards [hnear] with t ht
      rw [N.eq_old_nonlocal ht.1.1 ht.1.2,← Q.motion.field_eq _ ht.2]
      exact Q.motion.integral x t
    have hInt : fiveModel.IsInteriorPoint (N.flow x 0) := by
      rw [N.zero]
      exact (((modelChange U).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).mp (C.clear hx).1
    have he := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt hInt
      ((N.smooth_field.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contMDiffAt)
      ((N.integral x).isMIntegralCurveAt 0) hcurve ((N.zero x).trans h0.symm)
    have hv : Continuous (fun t : ℝ => y - t • axis 1) := by fun_prop
    have hsrc : ∀ᶠ t : ℝ in 𝓝 0, y - t • axis 1 ∈ Q.chart.source :=
      hv.continuousAt.eventually_mem (Q.chart.open_source.mem_nhds (by simpa using hy))
    filter_upwards [he,hline,hsrc] with t ht hl hs ht0
    change N.flow x t = Q.motion.flow x t at ht
    rw [ht,← hyx,← Q.line y hy t hs]
    exact hl ht0

/-- Actual no-first-exit argument on the compact admitted strip. The clock
is derived from the field equation, including the final height face. -/
theorem OriginalOldStrip.confine {lo hi : ℝ} (C : OriginalOldStrip F lo hi)
    (N : NativeBornTubeFlow F C.K) {x : W U} (hx : x ∈ C.K)
    (hh : S.f x ∈ Ioo lo hi) :
    ∀ t ∈ Icc 0 (S.f x-lo), N.flow x t ∈ C.K ∧ S.f (N.flow x t) = S.f x-t := by
  let L := S.f x-lo
  have hL : 0 < L := sub_pos.mpr hh.1
  let E : Set ℝ := {t | t ∈ Icc 0 L ∧ ∀ s ∈ Icc 0 t, N.flow x s ∈ C.K}
  have h0 : (0:ℝ) ∈ E := by
    refine ⟨⟨le_rfl,hL.le⟩,?_⟩
    intro s hs
    rw [le_antisymm hs.2 hs.1,N.zero]
    exact hx
  have hE : BddAbove E := ⟨L,fun _ ht => ht.1.2⟩
  let u := sSup E
  have hu0 : 0 ≤ u := le_csSup hE h0
  have huL : u ≤ L := csSup_le ⟨0,h0⟩ (fun t ht => ht.1.2)
  have hbefore (s : ℝ) (hs : s ∈ Ico 0 u) : N.flow x s ∈ C.K := by
    obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup ⟨0,h0⟩ hs.2
    exact ht.2 s ⟨hs.1,hst.le⟩
  have hstay (s : ℝ) (hs : s ∈ Icc 0 u) : N.flow x s ∈ C.K := by
    rcases hu0.eq_or_lt with hu | hu
    · have he : s = 0 := le_antisymm (hs.2.trans_eq hu.symm) hs.1
      rw [he,N.zero]
      exact hx
    · have hc := C.compact.isClosed.preimage (N.integral x).continuous
      have hsub := closure_minimal (show Ico (0:ℝ) u ⊆ _ from hbefore) hc
      rw [closure_Ico hu.ne] at hsub
      exact hsub hs
  have hheight (s : ℝ) (hs : s ∈ Icc 0 u) : S.f (N.flow x s) = S.f x-s := by
    have he := N.level_of_stays hs.1 (fun v hv => N.tube_in (hstay v ⟨hv.1,hv.2.trans hs.2⟩))
    rw [nonlocalOldRegion_height (C.clear (hstay s hs)),nonlocalOldRegion_height (C.clear hx)] at he
    exact he
  have hLu : L ≤ u := by
    by_contra! hlt
    have huf := hheight u ⟨hu0,le_rfl⟩
    have hmid : S.f (N.flow x u) ∈ Ioo lo hi := by
      rw [huf]
      exact ⟨by linarith [show u < S.f x-lo from hlt],by linarith [hh.2]⟩
    obtain ⟨ρ,hρ,hρF⟩ := Metric.mem_nhds_iff.mp
      (C.forward_germ N (hstay u ⟨hu0,le_rfl⟩) hmid)
    let d := min (ρ/2) ((L-u)/2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hdρ : d < ρ := (min_le_left _ _).trans_lt (by linarith)
    have hdu : u+d ≤ L := by linarith [min_le_right (ρ/2) ((L-u)/2)]
    have he : u+d ∈ E := by
      refine ⟨⟨by linarith,hdu⟩,?_⟩
      intro s hs
      by_cases hs' : s ≤ u
      · exact hstay s ⟨hs.1,hs'⟩
      · have ht : s-u ∈ ball (0:ℝ) ρ := by
          rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
          linarith [hs.2]
        have ho := hρF ht (by linarith)
        rw [← N.add,show s-u+u=s by ring] at ho
        exact ho
    exact (not_lt_of_ge (le_csSup hE he)) (lt_add_of_pos_right _ hd)
  intro t ht
  have htu : t ∈ Icc 0 u := ⟨ht.1,ht.2.trans hLu⟩
  exact ⟨hstay t htu,hheight t htu⟩

end Poincare4D.B2S
