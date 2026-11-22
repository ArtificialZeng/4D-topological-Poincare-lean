import H2KMarkFootprintObstruction
import H2KMarkSlabMiddle
import DifferentialGeometry.Topology.Manifold.LocalExtrema

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : Fact ((0:ℝ) < 2) := ⟨by norm_num⟩

private theorem mark_width_interior {a : WidthTwo} (h₀ : 0 < (a:ℝ)) (h₂ : (a:ℝ) < 2) :
    (𝓡∂ 1).IsInteriorPoint a := by
  rw [(𝓡∂ 1).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ a) (mem_chart_source _ a)]
  let e := chartAt (EuclideanHalfSpace 1) a
  have ha : a ∈ e.source := mem_chart_source _ _
  apply e.mem_interior_extend_target (e.map_source ha)
  change extChartAt (𝓡∂ 1) a a ∈ interior (range (𝓡∂ 1))
  rw [interior_range_modelWithCornersEuclideanHalfSpace,extChartAt,Icc_chartedSpaceChartAt_of_le_top h₂]
  change 0 < (a:ℝ)-0
  simpa only [sub_zero]

def awayDepthOfFit (O : AnchoredOutput seed) (D : SharpFittedPatches (canonicalWindows O) 0) : WidthTwo :=
  ⟨D.b,⟨D.b_pos.le,D.b_le.trans (by norm_num)⟩⟩

def awaySlabOfFit (O : AnchoredOutput seed) (D : SharpFittedPatches (canonicalWindows O) 0) : Set (W U) :=
  (boundaryCollar U).map '' (D.yAway ×ˢ Icc collarZero (awayDepthOfFit O D))

theorem awaySlabOfFit_at_designedFit (O : AnchoredOutput seed) :
    awaySlabOfFit O (designedFit O 0) = (slabTriad O 0 .yAway).carrier := by
  have h : awayDepthOfFit O (designedFit O 0) = shortDepth O 0 := by
    apply Subtype.ext
    change (designedFit O 0).b = 2*((designedFit O 0).b/2)
    ring
  change (boundaryCollar U).map '' ((designedFit O 0).yAway ×ˢ Icc collarZero (awayDepthOfFit O (designedFit O 0))) =
    (boundaryCollar U).map '' ((designedFit O 0).yAway ×ˢ Icc collarZero (shortDepth O 0))
  rw [h]

/-- The room outside the pushed chamber cannot repair a singular away
base. At an interior height the product has the same obstruction. -/
theorem zero_fit_allows_singular_away_slab (O : AnchoredOutput seed) :
    ∃ D : SharpFittedPatches (canonicalWindows O) 0,
      ∃ x ∈ frontier (awaySlabOfFit O D), x ∉ cylinderBoundary U ∧
        ∀ F : W U → ℝ, ContMDiffAt nativeModel 𝓘(ℝ) ∞ F x → F x = 0 →
          (∀ᶠ y in 𝓝 x, y ∈ awaySlabOfFit O D → 0 ≤ F y) → mvfderiv nativeModel F x = 0 := by
  obtain ⟨D,z,hzf,hstop⟩ := zero_fit_allows_singular_away_base O
  let K := boundaryCollar U
  let d := awayDepthOfFit O D
  have hz := D.yAway_compact.isClosed.frontier_subset hzf
  have hlow : lowerSide (canonicalWindows O) 0 = .bottom := by
    rw [lowerSide,first_zero_of_e1R2 (canonical_selection O)]
    decide
  have hzs := D.yAway_side hz
  rw [hlow] at hzs
  change z ∈ range (Sum.inl : P → P ⊕ U) at hzs
  obtain ⟨p,rfl⟩ := hzs
  have hd : 0 < (d:ℝ) := D.b_pos
  have hd₂ : (d:ℝ) < 2 := lt_of_le_of_lt D.b_le (by norm_num)
  let a : WidthTwo := ⟨(d:ℝ)/2,⟨by linarith,by linarith⟩⟩
  have ha0 : 0 < (a:ℝ) := half_pos hd
  have had : a < d := half_lt_self hd
  have ha₂ : (a:ℝ) < 2 := (show (a:ℝ) < (d:ℝ) from had).trans hd₂
  let x := bottomStrip U (p,a)
  have hx : x = K.map (Sum.inl p,a) := rfl
  have hxC : x ∈ awaySlabOfFit O D :=
    hx.symm ▸ mem_image_of_mem _ ⟨hz,a.property.1,had.le⟩
  have hxI : x ∉ interior (awaySlabOfFit O D) := by
    intro hi
    apply hzf.2
    apply mem_interior_iff_mem_nhds.2
    have hc : Continuous (fun q : P ⊕ U => K.map (q,a)) :=
      K.map.continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hc.continuousAt.eventually (isOpen_interior.mem_nhds (hx ▸ hi))] with q hq
    obtain ⟨u,hu,he⟩ := interior_subset hq
    have he' := K.embedding.injective he
    have hEq : u.1 = q := congrArg Prod.fst he'
    exact hEq ▸ hu.1
  have hxp : x ∉ cylinderBoundary U := by
    intro h
    have he := (physicalDepth_zero_iff x).2 h
    change ((a:ℝ)/8)*(1-(a:ℝ)/8) = 0 at he
    exact (mul_pos (by linarith : 0 < (a:ℝ)/8) (by linarith : 0 < 1-(a:ℝ)/8)).ne' he
  refine ⟨D,x,⟨subset_closure hxC,hxI⟩,hxp,?_⟩
  intro F hF h0 hS
  let I := 𝓘(ℝ,Euclidean4)
  let J := (𝓡∂ 1)
  let G := F ∘ bottomStrip U
  let G₁ := fun q : P ⊕ U => F (K.map (q,a))
  let G₂ := fun t : WidthTwo => G (p,t)
  have hsm₁ : ContMDiff I nativeModel ∞ (fun q : P ⊕ U => K.map (q,a)) :=
    (boundaryCollar_smooth U).comp (contMDiff_id.prodMk contMDiff_const)
  have hF' : ContMDiffAt nativeModel 𝓘(ℝ) ∞ F (K.map (Sum.inl p,a)) := hx ▸ hF
  have hφ₁ : ContMDiffAt I 𝓘(ℝ) ∞ G₁ (Sum.inl p) := hF'.comp (Sum.inl p) (hsm₁ _)
  have hz₁ : mvfderiv I G₁ (Sum.inl p) = 0 := by
    have ho : F (K.map (Sum.inl p,a)) = 0 := hx ▸ h0
    have hS' : ∀ᶠ y in 𝓝 (K.map (Sum.inl p,a)), y ∈ awaySlabOfFit O D → 0 ≤ F y := hx ▸ hS
    apply hstop G₁ hφ₁ ho
    filter_upwards [hsm₁.continuous.continuousAt.eventually hS'] with q hq hmem
    exact hq (mem_image_of_mem _ ⟨hmem,a.property.1,had.le⟩)
  have hG : MDifferentiableAt (I.prod J) 𝓘(ℝ) G (p,a) :=
    (hF.comp _ (bottomStrip_smooth U _)).mdifferentiableAt (by simp)
  have hzL : mvfderiv I (fun q : P => G (q,a)) p = 0 := by
    change mvfderiv I (G₁ ∘ (Sum.inl : P → P ⊕ U)) p = 0
    rw [mvfderiv_comp p (hφ₁.mdifferentiableAt (by simp))
      ((ContMDiff.inl : ContMDiff I I ∞ (Sum.inl : P → P ⊕ U)).mdifferentiableAt (by simp)), hz₁]
    rfl
  have hzR : mvfderiv J G₂ a = 0 := by
    apply IsLocalMin.mvfderiv_eq_zero _ (mark_width_interior ha0 ha₂)
    have hc : Continuous (fun t : WidthTwo => bottomStrip U (p,t)) :=
      (bottomStrip_smooth U).continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hc.continuousAt.eventually hS, isOpen_Iio.mem_nhds had] with t ht htd
    change F x ≤ G₂ t
    rw [h0]
    exact ht ⟨(Sum.inl p,t),⟨hz,t.property.1,htd.le⟩,rfl⟩
  have hzero : mvfderiv (I.prod J) G (p,a) = 0 := by
    let L : ShellE →L[ℝ] ℝ := mvfderiv (I.prod J) G (p,a)
    have hl : L.comp (ContinuousLinearMap.inl ℝ Euclidean4 (EuclideanSpace ℝ (Fin 1))) = 0 := by
      have hj : MDifferentiableAt I (I.prod J) (fun q : P => (q,a)) p :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have h := mvfderiv_comp p hG hj
      rw [mfderiv_prod_left] at h
      exact h.symm.trans hzL
    have hr : L.comp (ContinuousLinearMap.inr ℝ Euclidean4 (EuclideanSpace ℝ (Fin 1))) = 0 := by
      have hj : MDifferentiableAt J (I.prod J) (fun t : WidthTwo => (p,t)) a :=
        mdifferentiableAt_const.prodMk mdifferentiableAt_id
      have h := mvfderiv_comp a hG hj
      rw [mfderiv_prod_right] at h
      exact h.symm.trans hzR
    apply ContinuousLinearMap.ext
    intro v
    let w : ShellE := v
    have h₁ : L (w.1,0) = 0 := congrArg (fun M : Euclidean4 →L[ℝ] ℝ => M w.1) hl
    have h₂ : L (0,w.2) = 0 := congrArg (fun M : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => M w.2) hr
    change L w = 0
    calc
      L w = L ((w.1,0)+(0,w.2)) := by simp
      _ = L (w.1,0) + L (0,w.2) := L.map_add _ _
      _ = 0 := by rw [h₁,h₂,zero_add]
  let M := mfderiv (I.prod J) nativeModel (bottomStrip U) (p,a)
  have hsurj : Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ ShellE = Module.finrank ℝ ShellE by rfl)).1
      ((bottomStrip_split U (p,a)).mfderiv_injective)
  change (mvfderiv (I.prod J) (F ∘ bottomStrip U) (p,a)) = 0 at hzero
  rw [mvfderiv_comp (p,a) (hF.mdifferentiableAt (by simp))
    ((bottomStrip_smooth U).mdifferentiableAt (by simp))] at hzero
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨q,rfl⟩ := hsurj v
  exact congrArg (fun L : ShellE →L[ℝ] ℝ => L q) hzero

end Poincare4D.H2K
