import NativeSeparatedTubes

/-!
Actual open thickening of the index-one trajectory families on the original
physical-boundary `CappedCylinder U`. Ports of reference
`EqualIndexPosition.lean:1077–1105,1135–1200`. No reference boundaryless flow
accessor, stage existence certificate, or global all-pairs conclusion is used.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.PairTubeControl
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- A compact original left model sphere admits a whole model tube contained
in the prescribed open neighborhood, with its width produced internally. -/
theorem exists_leftTube_subset_open (D : GradientLikeStrip fiveModel g a b crit)
    (q : CappedCylinder (U:Set P)) (hq : q∈crit) {ε : ℝ} (hε : 0<ε)
    {W : Set (Fin 5→ℝ)} (hW : IsOpen W)
    (hSW : (D.chart q hq).leftModelSphere ε ⊆ W) :
    ∃ δ, 0<δ ∧ D.leftTube q hq ε δ ⊆ W := by
  obtain ⟨η,hη,hth⟩ :=
    ((D.chart q hq).isCompact_leftModelSphere ε).exists_thickening_subset_open hW hSW
  set δ := min 1 (η^2*ε/(2*ε+1)) with hδ
  have hδpos : 0<δ := lt_min one_pos (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδ2 : δ≤η^2*ε/(2*ε+1) := min_le_right _ _
  have hkey : δ+δ^2/(2*ε)<η^2 := by
    have h1 : δ^2≤δ := by nlinarith
    have h2 : δ*(2*ε+1)≤η^2*ε := by
      rw [le_div_iff₀ (by positivity)] at hδ2
      exact hδ2
    have h3 : δ+δ^2/(2*ε)≤δ+δ/(2*ε) := by gcongr
    have h4 : δ+δ/(2*ε)=δ*(2*ε+1)/(2*ε) := by field_simp
    have h5 : δ*(2*ε+1)/(2*ε)≤η^2/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h6 : 0<η^2 := by positivity
    linarith
  refine ⟨δ,hδpos,fun y hy=>?_⟩
  obtain ⟨y₀,hy₀,hyy₀⟩ :=
    (D.chart q hq).exists_near_leftModelSphere hε hδpos.le hy.1 hy.2
  have hdist : dist y y₀<η := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (morseNorm_piNorm_le (y-y₀)) ?_
    exact lt_of_pow_lt_pow_left₀ 2 hη.le (hyy₀.trans_lt hkey)
  exact hth (Metric.mem_thickening_iff.2 ⟨y₀,hy₀,hdist⟩)

/-- Closed original half-chart-ball obstacle; no smooth boundary assumption. -/
def halfBalls (D : GradientLikeStrip fiveModel g a b crit) : Set (CappedCylinder (U:Set P)) :=
  ⋃ m : {m : CappedCylinder (U:Set P) // m∈crit},
    (D.chart m.1 m.2).χ '' {z | morseNorm 5 z≤(D.chart m.1 m.2).r₀/2}

theorem isClosed_halfBalls (D : GradientLikeStrip fiveModel g a b crit) :
    IsClosed (halfBalls D) :=
  (isCompact_iUnion fun m : {m : CappedCylinder (U:Set P) // m∈crit} =>
    (D.chart m.1 m.2).isCompact_image_le
      (by linarith [D.r₀_lt_R' m.1 m.2,(D.chart m.1 m.2).hr₀])).isClosed

omit [T2Space P] in
theorem mem_halfBalls_iff (D : GradientLikeStrip fiveModel g a b crit)
    {x : CappedCylinder (U:Set P)} :
    x∈halfBalls D ↔ ∃ m hm,
      x∈(D.chart m hm).χ '' {z | morseNorm 5 z≤(D.chart m hm).r₀/2} := by
  simp only [halfBalls,mem_iUnion]
  exact ⟨fun ⟨m,h⟩=>⟨m.1,m.2,h⟩,fun ⟨m,hm,h⟩=>⟨⟨m,hm⟩,h⟩⟩

/-- Actual finite-stage sphere separation and small-ball arm avoidance
produce a WHOLE positive-width tube, uniformly avoiding the closed half-ball
union throughout the complete compact travel interval. The sphere/arm inputs
are exactly the geometric outputs of the finite stage, not the desired tube
avoidance conclusion. -/
theorem exists_pair_tube
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {crit₁ : Finset (CappedCylinder (U:Set P))} {ε : ℝ} (hε : 0<ε)
    (hgap : ∀ p (_hp : p∈crit) q (_hq : q∈crit),g p<g q → g p+40*ε<g q)
    (hinj : Set.InjOn g (crit : Set (CappedCylinder (U:Set P))))
    (hmid : ∀ m,m∈crit → ∀ p∈crit₁,∀ q∈crit₁,g p<g m → g m<g q → m∈crit₁)
    (hR : ∀ m hm,m∈crit₁ → 2*ε≤(D.chart m hm).R^2)
    (hr₀ : ∀ m hm,(D.chart m hm).r₀^2<ε/2)
    {q q' : CappedCylinder (U:Set P)} (hq : q∈crit) (hq' : q'∈crit)
    (hq₁ : q∈crit₁) (hq'₁ : q'∈crit₁) (hlt : g q<g q')
    (hdisj : Disjoint (F.rightSphere q hq ε (g q+33*ε))
      (F.leftSphere q' hq' ε (g q+33*ε)))
    (harm : ∀ m hm,m∈crit₁ → g m<g q' →
      ∀ x∈(D.chart q' hq').χ '' (D.chart q' hq').leftModelSphere ε,
      ∀ s,0≤s → F.flow s x∉D.smallBall m hm) :
    ∃ δ₀,0<δ₀ ∧ ∀ δ,0<δ → δ≤δ₀ →
      Disjoint
        (F.flow (g q+ε-(g q+33*ε)) '' ((D.chart q hq).χ '' D.rightTube q hq ε δ))
        (F.flow (g q'-ε-(g q+33*ε)) '' ((D.chart q' hq').χ '' D.leftTube q' hq' ε δ)) ∧
      ∀ y∈D.leftTube q' hq' ε δ,∀ s∈Icc 0 (g q'-ε-(g q+33*ε)),
        F.flow s ((D.chart q' hq').χ y)∉halfBalls D := by
  have hgapqq := hgap q hq q' hq' hlt
  obtain ⟨δ₁,hδ₁,hdisj₁⟩ := F.exists_tube_disjoint q hq q' hq' hε
    (hR q hq hq₁) (hR q' hq' hq'₁) hdisj
  set T := g q'-ε-(g q+33*ε) with hT
  have hT0 : 0≤T := by rw [hT]; linarith
  set d := D.chart q' hq' with hd
  set W : Set (Fin 5→ℝ) := {y | y∈Metric.ball (0 : Fin 5→ℝ) d.R' ∧
    ∀ s∈Icc 0 T,F.flow s (d.χ y)∉halfBalls D} with hW
  have hK := isClosed_halfBalls D
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro y₀ ⟨hy₀b,hy₀⟩
    have hχc : ContinuousAt d.χ y₀ :=
      d.χ.continuousOn.continuousAt (d.χ.open_source.mem_nhds (d.hball hy₀b))
    have hG : ∀ s,ContinuousAt
        (fun z : (Fin 5→ℝ)×ℝ=>F.flow z.2 (d.χ z.1)) (y₀,s) := by
      intro s
      exact F.smooth.continuous.continuousAt.comp
        (continuousAt_snd.prodMk (hχc.comp continuousAt_fst))
    have hev : ∀ s∈Icc 0 T,∀ᶠ z : (Fin 5→ℝ)×ℝ in 𝓝 (y₀,s),
        F.flow z.2 (d.χ z.1)∉halfBalls D := fun s hs=>
      (hG s).eventually_mem (hK.isOpen_compl.mem_nhds (hy₀ s hs))
    have h1 := isCompact_Icc.eventually_forall_of_forall_eventually
      (P:=fun (y : Fin 5→ℝ) (s : ℝ)=>F.flow s (d.χ y)∉halfBalls D) hev
    filter_upwards [h1,Metric.isOpen_ball.mem_nhds hy₀b] with y hy hyb
    exact ⟨hyb,hy⟩
  have hlev : ∀ m hm x,
      x∈(D.chart m hm).χ '' {z | morseNorm 5 z≤(D.chart m hm).r₀/2} →
      g x∈Icc (g m-ε/16) (g m+ε/16) := by
    intro m hm x hx
    obtain ⟨z,hz,rfl⟩ := hx
    have hz' : morseNorm 5 z≤(D.chart m hm).R := by
      exact hz.trans (by linarith [D.r₀_lt_R m hm,(D.chart m hm).hr₀])
    rw [(D.chart m hm).hnorm z hz',morseNormalForm_split]
    have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart m hm).hk z
    have h1 := sq_nonneg ‖negPart (D.chart m hm).hk z‖
    have h2 := sq_nonneg ‖posPart (D.chart m hm).hk z‖
    have h3 : morseNorm 5 z^2≤((D.chart m hm).r₀/2)^2 :=
      pow_le_pow_left₀ (ModelField.morseNorm_nonneg z) hz 2
    have h4 : ((D.chart m hm).r₀/2)^2=(D.chart m hm).r₀^2/4 := by ring
    rw [h4] at h3
    constructor <;> linarith [hr₀ m hm]
  have hSW : d.leftModelSphere ε⊆W := by
    intro y hy
    refine ⟨d.mem_ball_of_le (d.morseNorm_le_R_of_mem_leftModelSphere (hR q' hq' hq'₁) hy),
      fun s hs hmem=>?_⟩
    obtain ⟨m,hm,hmem⟩ := (mem_halfBalls_iff D).1 hmem
    have hfx : g (d.χ y)=g q'-ε := d.f_chart_of_mem_leftModelSphere (hR q' hq' hq'₁) hy
    have hlevels := hlev m hm _ hmem
    have hup : g (F.flow s (d.χ y))≤g q'-ε := by
      simpa only [hfx] using F.f_flow_le hg (d.χ y) hs.1
    have hlow : g q+33*ε≤g (F.flow s (d.χ y)) := by
      have := F.sub_le_f_flow hg (d.χ y) hs.1
      rw [hfx] at this
      linarith [hs.2]
    by_cases hm₁ : m∈crit₁ ∧ g m<g q'
    · apply harm m hm hm₁.1 hm₁.2 (d.χ y) ⟨y,hy,rfl⟩ s hs.1
      exact image_mono (fun z (hz : morseNorm 5 z≤_)=>
        show morseNorm 5 z<_ by linarith [(D.chart m hm).hr₀]) hmem
    · rcases lt_or_ge (g m) (g q') with h|h
      · have hm₁' : m∉crit₁ := fun h'=>hm₁ ⟨h',h⟩
        rcases lt_trichotomy (g m) (g q) with h'|h'|h'
        · linarith [(hgap m hm q hq h'),hlevels.2]
        · exact hm₁' (hinj hm hq h' ▸ hq₁)
        · exact hm₁' (hmid m hm q hq₁ q' hq'₁ h' h)
      · linarith [hlevels.1]
  obtain ⟨δ₂,hδ₂,hδ₂W⟩ := exists_leftTube_subset_open D q' hq' hε hWo hSW
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun δ hδ hδle=>⟨?_,fun y hy s hs=>?_⟩⟩
  · have hRT : D.rightTube q hq ε δ⊆D.rightTube q hq ε δ₁ :=
      fun z hz=>⟨hz.1,hz.2.trans (hδle.trans (min_le_left _ _))⟩
    have hLT : D.leftTube q' hq' ε δ⊆D.leftTube q' hq' ε δ₁ :=
      fun z hz=>⟨hz.1,hz.2.trans (hδle.trans (min_le_left _ _))⟩
    exact hdisj₁.mono (image_mono (image_mono hRT)) (image_mono (image_mono hLT))
  · exact (hδ₂W ⟨hy.1,hy.2.trans (hδle.trans (min_le_right _ _))⟩).2 s hs

end Poincare4D.NativeRelativeCriticalSwap.PairTubeControl
