import B2SOriginalOldLocalFlow

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold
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
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}

private def oldZeroSlice (y : E5) : E5 := y - (y 0) • axis 1

private theorem oldZeroSlice_zero (y : E5) : oldZeroSlice y 0 = 0 := by simp [oldZeroSlice,axis]

private theorem oldZeroSlice_sub (y : E5) (t : ℝ) :
    oldZeroSlice (y - t • axis 1) = oldZeroSlice y := by
  have h : (y - t • axis 1) 0 = y 0 - t := by simp [axis]
  rw [oldZeroSlice,h,sub_smul]
  simp only [oldZeroSlice]
  abel

private theorem oldZeroSlice_add_of_zero {y : E5} (hy : y 0 = 0) (a : ℝ) :
    oldZeroSlice (y + a • axis 1) = y := by
  have h : (y + a • axis 1) 0 = a := by simp [hy,axis]
  rw [oldZeroSlice,h,add_sub_cancel_right]

/-- The flowbox reads the old level and the actual old normalized motion.
Its entire physical target stays away from the real boundary, collar and old chart cores. -/
structure OriginalOldFlowbox (S : MorseState D) (p : W U) where
  motion : OriginalOldLocalFlow S p
  chart : PartialDiffeomorph IE nativeModel E5 (W U) ∞
  source_zero : (0 : E5) ∈ chart.source
  center : chart 0 = p
  target_in : chart.target ⊆ motion.region
  height : ∀ y ∈ chart.source, S.f (chart y) = S.f p + y 0
  line : ∀ y ∈ chart.source, ∀ t : ℝ, y - t • axis 1 ∈ chart.source →
    chart (y - t • axis 1) = motion.flow (chart y) t

theorem exists_originalOldFlowbox (S : MorseState D) (p : W U)
    (hint : nativeModel.IsInteriorPoint p) (hclear : p ∈ oldBirthClear S)
    (hreg : ¬ IsCriticalPointAt nativeModel S.f p) : Nonempty (OriginalOldFlowbox S p) := by
  obtain ⟨G⟩ := exists_originalOldLocalFlow S hint hclear hreg
  obtain ⟨d,hd0,hdc,hdHeight⟩ := exists_native_regular_height_chart S p hint hreg
  let flow : ℝ × W U → W U := fun q => G.flow q.2 q.1
  have hflow : Continuous flow := G.smooth.continuous
  have hnear : flow ⁻¹' G.region ∈ 𝓝 ((0:ℝ),p) := by
    apply (G.open_region.preimage hflow).mem_nhds
    change G.flow p 0 ∈ G.region
    rw [G.zero]
    exact G.center_in
  rw [nhds_prod_eq] at hnear
  obtain ⟨A,hA,V,hV,hAV⟩ := Filter.mem_prod_iff.mp hnear
  obtain ⟨δ,hδ,hδA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨N,hNV,hNo,hpN⟩ := mem_nhds_iff.mp hV
  let I := Ioo (-δ) δ
  have hI : IsOpen I := isOpen_Ioo
  have h0I : (0:ℝ) ∈ I := ⟨neg_neg_of_pos hδ,hδ⟩
  have hflowN (t : ℝ) (ht : t ∈ I) (x : W U) (hx : x ∈ N) :
      G.flow x t ∈ G.region := by
    have hmem : t ∈ ball (0:ℝ) δ := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
      exact ht
    exact hAV (show (t,x) ∈ A ×ˢ V from ⟨hδA hmem,hNV hx⟩)
  have hlevel (t : ℝ) (ht : t ∈ I) (x : W U) (hx : x ∈ N) :
      S.f (G.flow x t) = S.f x - t := by
    apply G.level S
    intro s hs
    exact hflowN s (ordConnected_Ioo.uIcc_subset h0I ht hs) x hx

  let H : E5 → W U := fun y => G.flow (d (oldZeroSlice y)) (-(y 0))
  let A₀ : Set E5 := d.source ∩ d ⁻¹' N
  let A₁ : Set E5 := oldZeroSlice ⁻¹' A₀ ∩ (fun y : E5 => -(y 0)) ⁻¹' I
  have hcut : ContDiff ℝ ∞ oldZeroSlice :=
    contDiff_id.sub ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) 0).smul contDiff_const)
  have htime : ContDiff ℝ ∞ (fun y : E5 => -(y 0)) :=
    (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) 0).neg
  have hA₀ : IsOpen A₀ := d.toOpenPartialHomeomorph.isOpen_inter_preimage hNo
  have hA₁ : IsOpen A₁ := (hA₀.preimage hcut.continuous).inter (hI.preimage htime.continuous)
  have hcut0 : oldZeroSlice 0 = 0 := by simp [oldZeroSlice]
  have hA₁zero : (0:E5) ∈ A₁ := by
    refine ⟨?_,?_⟩
    · change oldZeroSlice 0 ∈ A₀
      rw [hcut0]
      exact ⟨hd0,by change d 0 ∈ N; rwa [hdc]⟩
    · simpa using h0I
  have hH0 : H 0 = p := by simp [H,hcut0,G.zero,hdc]
  have hHs : ContMDiffOn IE nativeModel ∞ H A₁ := by
    have hs : ContMDiffOn IE nativeModel ∞ (fun y : E5 => d (oldZeroSlice y)) A₁ :=
      d.contMDiffOn.comp hcut.contMDiff.contMDiffOn (fun _ hy => hy.1.1)
    exact G.smooth.comp_contMDiffOn (htime.contMDiff.contMDiffOn.prodMk hs)
  have hHeight (y : E5) (hy : y ∈ A₁) : S.f (H y) = S.f p + y 0 := by
    have hh := hlevel (-(y 0)) hy.2 (d (oldZeroSlice y)) hy.1.2
    change S.f (H y) = _ at hh
    rw [hdHeight _ hy.1.1,oldZeroSlice_zero,add_zero,sub_neg_eq_add] at hh
    exact hh
  have hHregion (y : E5) (hy : y ∈ A₁) : H y ∈ G.region :=
    hflowN _ hy.2 _ hy.1.2

  let u : W U → ℝ := fun x => S.f x - S.f p
  let R : W U → W U := fun x => G.flow x (u x)
  let J : W U → E5 := fun x => d.symm (R x) + (u x) • axis 1
  have hu : ContMDiff nativeModel IR ∞ u := S.smooth.sub contMDiff_const
  have hR : ContMDiff nativeModel nativeModel ∞ R := G.smooth.comp (hu.prodMk contMDiff_id)
  have hu0 : u p = 0 := sub_self _
  have hR0 : R p = p := by change G.flow p (u p) = p; rw [hu0,G.zero]
  let O : Set (W U) := (N ∩ u ⁻¹' I) ∩ R ⁻¹' d.target
  have hO : IsOpen O := (hNo.inter (hI.preimage hu.continuous)).inter
    (d.open_target.preimage hR.continuous)
  have hOp : p ∈ O := ⟨⟨hpN,show u p ∈ I by rwa [hu0]⟩,
    show R p ∈ d.target by rw [hR0,← hdc]; exact d.map_source hd0⟩
  have hJs : ContMDiffOn nativeModel IE ∞ J O := by
    exact (d.contMDiffOn_invFun.comp hR.contMDiffOn (fun _ hx => hx.2)).add
      ((hu.smul contMDiff_const).contMDiffOn)
  have hJH (y : E5) (hy : y ∈ A₁) : J (H y) = y := by
    have huH : u (H y) = y 0 := by
      change S.f (H y)-S.f p = y 0
      rw [hHeight y hy]
      ring
    have hRH : R (H y) = d (oldZeroSlice y) := by
      change G.flow (G.flow (d (oldZeroSlice y)) (-(y 0))) (u (H y)) = _
      rw [huH,← G.add,add_neg_cancel,G.zero]
    change d.symm (R (H y)) + u (H y) • axis 1 = y
    rw [hRH,huH]
    have he : d.symm.toPartialEquiv (d (oldZeroSlice y)) = oldZeroSlice y := d.left_inv hy.1.1
    rw [he,oldZeroSlice,sub_add_cancel]
  have hHJ (x : W U) (hx : x ∈ O) : H (J x) = x := by
    have hs : S.f (R x) = S.f p := by
      change S.f (G.flow x (u x)) = S.f p
      rw [hlevel _ hx.1.2 _ hx.1.1]
      dsimp only [u]
      ring
    have hdback := d.map_target hx.2
    have hcoord : d.symm (R x) 0 = 0 := by
      have hh := hdHeight _ hdback
      rw [d.right_inv hx.2,hs] at hh
      change S.f p = S.f p + d.symm.toPartialEquiv (R x) 0 at hh
      linarith
    have hJ0 : J x 0 = u x := by
      change d.symm.toPartialEquiv (R x) 0 + ((u x) • axis 1) 0 = u x
      rw [hcoord]
      simp [axis]
    have hJC : oldZeroSlice (J x) = d.symm (R x) := oldZeroSlice_add_of_zero hcoord _
    change G.flow (d (oldZeroSlice (J x))) (-(J x 0)) = x
    rw [hJC,hJ0]
    have he : d (d.symm.toPartialEquiv (R x)) = R x := d.right_inv hx.2
    rw [he]
    change G.flow (G.flow x (u x)) (-(u x)) = x
    rw [← G.add,neg_add_cancel,G.zero]

  let A₂ : Set E5 := A₁ ∩ H ⁻¹' O
  let T : Set (W U) := O ∩ J ⁻¹' A₁
  have hA₂ : IsOpen A₂ := hHs.continuousOn.isOpen_inter_preimage hA₁ hO
  have hT : IsOpen T := hJs.continuousOn.isOpen_inter_preimage hO hA₁
  let e : PartialDiffeomorph IE nativeModel E5 (W U) ∞ :=
    { toPartialEquiv :=
      { toFun := H
        invFun := J
        source := A₂
        target := T
        map_source' := by
          intro y hy
          exact ⟨hy.2,show J (H y) ∈ A₁ by rw [hJH y hy.1]; exact hy.1⟩
        map_target' := by
          intro x hx
          exact ⟨hx.2,show H (J x) ∈ O by rw [hHJ x hx.1]; exact hx.1⟩
        left_inv' := fun _ hy => hJH _ hy.1
        right_inv' := fun _ hx => hHJ _ hx.1 }
      open_source := hA₂
      open_target := hT
      contMDiffOn_toFun := hHs.mono inter_subset_left
      contMDiffOn_invFun := hJs.mono inter_subset_left }
  have he0 : (0:E5) ∈ e.source := ⟨hA₁zero,show H 0 ∈ O by rwa [hH0]⟩
  refine ⟨⟨G,e,he0,hH0,?_,fun y hy => hHeight y hy.1,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := e.toPartialEquiv.image_source_eq_target.symm.subset hx
    exact hHregion y hy.1
  · intro y _ t _
    change G.flow (d (oldZeroSlice (y - t • axis 1))) (-((y - t • axis 1) 0)) =
      G.flow (G.flow (d (oldZeroSlice y)) (-(y 0))) t
    have ht : (y - t • axis 1) 0 = y 0 - t := by simp [axis]
    rw [oldZeroSlice_sub,ht,← G.add]
    congr 1
    ring

omit [T2Space P] in
theorem OriginalOldFlowbox.vertical (Q : OriginalOldFlowbox S p)
    {y : E5} (hy : y ∈ Q.chart.source) :
    mfderiv IE fiveModel (modelChange U ∘ Q.chart) y (-axis 1) = originalOldUnit S (Q.chart y) := by
  let e := Q.chart
  let v : ℝ → E5 := fun t => y - t • axis 1
  have hv : HasDerivAt v (-axis 1) 0 := by
    have h := (hasDerivAt_const (0:ℝ) y).sub ((hasDerivAt_id (0:ℝ)).smul_const (axis 1))
    change HasDerivAt v (0 - (1:ℝ) • axis 1) 0 at h
    simpa only [one_smul,zero_sub] using h
  have hv0 : v 0 = y := by simp [v]
  have he : MDifferentiableAt IE fiveModel (modelChange U ∘ e) y :=
    (((modelChange U).contMDiff (e y)).mdifferentiableAt (by simp)).comp _
      ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  have he' := he.hasMFDerivAt
  rw [← hv0] at he'
  have hd := he'.comp 0 hv.hasFDerivAt.hasMFDerivAt
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ e.source :=
    hv.continuousAt.eventually_mem (e.open_source.mem_nhds (hv0.symm ▸ hy))
  have hEq : (fun t => Q.motion.flow (e y) t) =ᶠ[𝓝 (0:ℝ)]
      ((modelChange U ∘ e) ∘ v) := by
    filter_upwards [hnear] with t ht
    exact (Q.line y hy t ht).symm
  have hderiv := (Q.motion.integral (e y) 0).congr_of_eventuallyEq hEq.symm
  have hl := congrArg (fun m : ℝ →L[ℝ] E5 => m 1) (hd.mfderiv.symm.trans hderiv.mfderiv)
  rw [hv0] at hl
  change mfderiv IE fiveModel (modelChange U ∘ e) y ((1:ℝ) • (-axis 1)) =
    (1:ℝ) • Q.motion.field (Q.motion.flow (e y) 0) at hl
  rw [one_smul,one_smul,Q.motion.zero,Q.motion.field_eq _ (Q.target_in (e.map_source hy))] at hl
  exact hl

end Poincare4D.B2S
