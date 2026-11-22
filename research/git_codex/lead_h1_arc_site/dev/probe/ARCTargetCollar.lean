import ARCSeedAxis
import ARCStratumSeedCharts
import ARCLevelStraightening
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

private theorem axis_in_stratum (w : W U) (hw : w ∈ arcStratum U A.placement)
    (z : W U) (hz : ∀ s : Side, z ∈ sideSet U s ↔ w ∈ sideSet U s) :
    z ∈ arcStratum U A.placement := by
  cases hp : A.placement with
  | interior =>
    rw [hp] at hw
    change w ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P)) at hw
    change z ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P))
    rintro (hb | ht)
    · exact hw (Or.inl ((hz .bottom).mp hb))
    · exact hw (Or.inr ((hz .top).mp ht))
  | half s =>
    rw [hp] at hw
    exact (hz s).mpr hw
  | mixed s => exact (A.not_mixed s hp).elim

/-- Turn the actual negative-time target collar into a product chart. The
chart uses c − ρ as its last coordinate, and its zero transverse axis
coincides with the supplied axis in the original time parameter. -/
theorem target_collar_of_stratum_chart {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (h3 : 3 ≤ n) (hn : Module.finrank ℝ E = n + 1)
    (N : NeatFrontier U X) (A : ArcRequest X)
    (q : St A) (hq : q.val = A.target) (d : NativeStratumChart A E) (hqd : q ∈ d.chart.source)
    {T : Set (W U)} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (C : HCLevelCollars N T ε₀)
    (hqT : A.target ∈ T) :
    ∃ B : TargetCollar N A,
      (∀ s ∈ Ioo (-B.ε) (5*B.ε), (B.axis s).val = C.fflow (A.target,-s)) ∧
      (∀ w ∈ B.chart.source, w.val ∈ A.support ∧ (B.chart w).2 = N.c - N.ρ w.val) := by
  let γ : ℝ → W U := fun s => C.fflow (A.target,-s)
  let I := Ioo (-ε₀) ε₀
  have hI0 : (0:ℝ) ∈ I := ⟨by linarith,hε₀⟩
  have hI : IsOpen I := isOpen_Ioo
  have hneg (s : ℝ) (hs : s ∈ I) : -s ∈ I := by
    constructor <;> linarith [hs.1,hs.2]
  have hγ0 : γ 0 = A.target := by simpa [γ] using C.fflow_zero A.target hqT
  have hγs : ContMDiffOn 𝓘(ℝ) nativeModel ∞ γ I := by
    have hpair : ContMDiff 𝓘(ℝ) (nativeModel.prod 𝓘(ℝ)) ∞
        (fun t : ℝ => (A.target,-t)) := contMDiff_const.prodMk contDiff_neg.contMDiff
    exact C.fflow_smooth.comp hpair.contMDiffOn (fun t ht => ⟨hqT,hneg t ht⟩)
  have hlevel := request_target_height N A
  have hγlevel (s : ℝ) (hs : s ∈ I) : N.ρ (γ s) = N.c-s := by
    simpa [γ,hlevel,sub_eq_add_neg] using C.fflow_level A.target hqT (-s) (hneg s hs)
  have hγout (s : ℝ) (hs : s ∈ Ioo 0 ε₀) : γ s ∉ X := by
    have hmem : s ∈ I := ⟨by linarith [hs.1],hs.2⟩
    exact collar_negative_exterior N C hqT hlevel (hneg s hmem) (by linarith [hs.1])
  have hγside (s : ℝ) (hs : s ∈ I) (side : Side) :
      γ s ∈ sideSet U side ↔ A.target ∈ sideSet U side :=
    C.fflow_strata A.target hqT (-s) (hneg s hs) side
  have hγSt (s : ℝ) (hs : s ∈ I) : γ s ∈ arcStratum U A.placement :=
    axis_in_stratum A.target (hq ▸ q.property) (γ s) (hγside s hs)
  let κ : ℝ → St A := fun s => if hs : s ∈ I then ⟨γ s,hγSt s hs⟩ else q
  have hκeq (s : ℝ) (hs : s ∈ I) : (κ s).val = γ s := by simp [κ,hs]
  have hκ0 : κ 0 = q := Subtype.ext ((hκeq 0 hI0).trans (hγ0.trans hq.symm))
  have hκs : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (fun s => (κ s).val) I :=
    hγs.congr hκeq
  have hκc : ContinuousAt κ 0 := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (hκs.contMDiffAt (hI.mem_nhds hI0)).continuousAt
  have hJ₁ : κ ⁻¹' d.chart.source ∈ 𝓝 (0:ℝ) :=
    hκc.preimage_mem_nhds (d.chart.open_source.mem_nhds (hκ0.symm ▸ hqd))
  have hJ₂ : κ ⁻¹' (Subtype.val ⁻¹' A.support) ∈ 𝓝 (0:ℝ) := by
    apply hκc.preimage_mem_nhds
    apply (A.open_support.preimage continuous_subtype_val).mem_nhds
    change (κ 0).val ∈ A.support
    rw [hκ0,hq]
    exact A.in_support ⟨1,A.path.target⟩
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hI.mem_nhds hI0) (inter_mem hJ₁ hJ₂))
  let J := ball (0:ℝ) r
  let a : ℝ → E := d.chart ∘ κ
  let g : E → ℝ := fun z => N.c - N.ρ (d.chart.symm z).val
  have hg : ContDiffOn ℝ ∞ g d.chart.target :=
    contDiffOn_const.sub (contMDiffOn_iff_contDiffOn.mp
      (N.smooth.comp_contMDiffOn d.inverse_smooth))
  have ha : ContDiffOn ℝ ∞ a J :=
    d.curve_smooth ℝ κ J (hκs.mono (fun s hs => (hrSub hs).1))
      (fun s hs => (hrSub hs).2.1)
  let S := d.chart.target ∩ (fun z => (d.chart.symm z).val) ⁻¹' A.support
  have hS : IsOpen S := d.inverse_smooth.continuousOn.isOpen_inter_preimage
    d.chart.open_target A.open_support
  have haT : MapsTo a J S := by
    intro s hs
    have hs' := hrSub hs
    refine ⟨d.chart.map_source hs'.2.1,?_⟩
    change (d.chart.symm (d.chart (κ s))).val ∈ A.support
    rw [d.chart.left_inv hs'.2.1]
    exact hs'.2.2
  have hga : ∀ s ∈ J, g (a s) = s := by
    intro s hs
    change N.c - N.ρ (d.chart.symm (d.chart (κ s))).val = s
    rw [d.chart.left_inv (hrSub hs).2.1,hκeq s (hrSub hs).1,hγlevel s (hrSub hs).1]
    ring
  obtain ⟨e,heT,he0,hecenter,hes,heis,helevel,heaxis⟩ :=
    ARC.level_product_chart_via_straightening n hn hS (hg.mono inter_subset_left) isOpen_ball
      (mem_ball_self hr) ha haT hga
  let f := d.chart.trans e
  have hfaxis : ∀ᶠ s in 𝓝 (0:ℝ), s ∈ J ∧ κ s ∈ f.source ∧ f (κ s) = (0,s) := by
    filter_upwards [ball_mem_nhds (0:ℝ) hr,heaxis] with s hs hs'
    exact ⟨hs,⟨(hrSub hs).2.1,hs'.1⟩,hs'.2⟩
  obtain ⟨r',hr',hr'Sub⟩ := Metric.mem_nhds_iff.mp hfaxis
  let ε := r'/6
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall (s : ℝ) (hs : s ∈ Ioo (-ε) (5*ε)) : s ∈ ball (0:ℝ) r' := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> dsimp [ε] at hs <;> linarith [hs.1,hs.2]
  have hfmem (s : ℝ) (hs : s ∈ Ioo (-ε) (5*ε)) :
      ((0,s) : EuclideanSpace ℝ (Fin n) × ℝ) ∈ f.target := by
    have h := hr'Sub (hsmall s hs)
    rw [← h.2.2]
    exact f.map_source h.2.1
  have hfinv (s : ℝ) (hs : s ∈ Ioo (-ε) (5*ε)) : f.symm (0,s) = κ s := by
    have h := hr'Sub (hsmall s hs)
    rw [← h.2.2,f.left_inv h.2.1]
  have hfs : ∀ (c : Disk 1 → St A),
      ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c) →
      ContDiffOn ℝ ∞ (f ∘ c) (c ⁻¹' f.source) := by
    intro c hc
    exact hes.comp
      (d.curve_smooth (Disk 1) c _ hc.contMDiffOn (fun t ht => ht.1))
      (fun t ht => ht.2)
  have hfi : ContMDiffOn 𝓘(ℝ,EuclideanSpace ℝ (Fin n) × ℝ) nativeModel ∞
      (fun z => (f.symm z).val) f.target :=
    d.inverse_smooth.comp ((heis.mono (fun _ hz => hz.1)).contMDiffOn) (fun _ hz => hz.2)
  have hlev (s : ℝ) (hs : s ∈ Icc 0 (4*ε)) :
      N.ρ (f.symm (0,s)).val = N.c-s := by
    have hs' : s ∈ Ioo (-ε) (5*ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hJ' := (hr'Sub (hsmall s hs')).1
    rw [hfinv s hs',hκeq s (hrSub hJ').1]
    exact hγlevel s (hrSub hJ').1
  let B : TargetCollar N A := {
    dim := n
    three_le := h3
    chart := f
    ε := ε
    positive := hε
    axis_in := hfmem
    center := by
      rw [hfinv 0 ⟨by linarith,by positivity⟩,hκ0,hq]
    level := hlev
    exterior := by
      intro s hs
      have hs' : s ∈ Ioo (-ε) (5*ε) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
      have hJ' := (hr'Sub (hsmall s hs')).1
      rw [hfinv s hs',hκeq s (hrSub hJ').1]
      exact hγout s ⟨hs.1,(hrSub hJ').1.2⟩
    support := by
      intro s hs
      have hs' : s ∈ Ioo (-ε) (5*ε) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
      rw [hfinv s hs']
      exact (hrSub (hr'Sub (hsmall s hs')).1).2.2
    smooth_inverse := hfi
    smooth_coordinate := hfs }
  refine ⟨B,?_,?_⟩
  · intro s hs
    change (f.symm (0,s)).val = _
    rw [hfinv s hs,hκeq s (hrSub (hr'Sub (hsmall s hs)).1).1]
  · intro w hw
    have hdw : w ∈ d.chart.source := hw.1
    have hew : d.chart w ∈ e.source := hw.2
    have hwSup : (d.chart.symm (d.chart w)).val ∈ A.support := (heT hew).2
    have hwLevel := helevel (d.chart w) hew
    change (f w).2 = N.c - N.ρ (d.chart.symm (d.chart w)).val at hwLevel
    rw [d.chart.left_inv hdw] at hwSup hwLevel
    exact ⟨hwSup,hwLevel⟩
end Poincare4D.H1.Handle.H1I2.ARCTransport
