import R10FFramingGaugeR44

/-!
T4 (Part 2): Same-track Whitney framing preservation on a single `ReturnedChartR3` /
`TowerTube`, using `TowerTube.frame_eq`, `ReturnedHandle.exact_return_frame`, and
`ReturnedHandle.transport_eq`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval

namespace Poincare4D.R10F.R44

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45
open FiniteBranchingPlumbingTower ReferenceWhitneyIsotopy

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q : LevelTree}

theorem seamProbeParam_cut_lt (F : ThreadingContract.ActualFramedTower R S₀ Q)
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) (z : GaugeCircle (rootR Q)) :
    F.framed.cut < ‖(ThreadingContract.compactInOpen Q r hr.2 (seamProbeParam hr.1 z)).1.val‖ := by
  change F.framed.cut < ‖z.val‖
  rw [mem_sphere_zero_iff_norm.mp z.property]
  exact F.framed.cut_lt

/-- Canonical positive-normal probe of a framed tower's attaching collar,
independent of any threading choice. -/
def sourceFrameProbe (F : ThreadingContract.ActualFramedTower R S₀ Q)
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) :
    C(GaugeCircle (rootR Q), S₀) :=
  ⟨fun z => F.framed.frame ⟨ThreadingContract.compactInOpen Q r hr.2 (seamProbeParam hr.1 z),
      seamProbeParam_cut_lt F r hr z⟩,
    F.framed.frame.continuous.comp
      (((ThreadingContract.compactInOpen Q r hr.2).continuous.comp
        ((continuous_subtype_val.subtype_mk
          (fun z : GaugeCircle (rootR Q) => (innerPoint z).property)).prodMk
          continuous_const)).subtype_mk _)⟩

/-- On the source tower, `sourceFrameProbe` reads the native frame extension. -/
theorem sourceFrameProbe_eq_native (F : ThreadingContract.ActualFramedTower R S₀ Q)
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius) (z : GaugeCircle (rootR Q)) :
    sourceFrameProbe F r hr z = F.frameExtension (z.val, normalProbe r) := by
  let x := seamProbeParam hr.1 z
  have hx : F.framed.cut < ‖(x.1 : ℂ)‖ := by
    change F.framed.cut < ‖z.val‖
    rw [mem_sphere_zero_iff_norm.mp z.property]
    exact F.framed.cut_lt
  let y : ThreadingContract.OpenCollar Q F.framed.cut :=
    ⟨ThreadingContract.compactInOpen Q r hr.2 x, hx⟩
  exact (F.frame_agree y).symm

variable {ρ : ThreadingRequestR3 R S₀ S₁ Q}

/-- On any returned chart, the seam probe equals the native target frame extension
(matching Row 11's `returned_seam_probe_native`). -/
theorem returned_seam_probe_native (c : ReturnedChartR3 ρ) (z : GaugeCircle (rootR Q)) :
    seamProbe c.returned.chart ρ.radius_ok.1 z =
      ρ.targetFrame.frameExtension (z.val, normalProbe ρ.radius) := by
  let x := seamProbeParam ρ.radius_ok.1 z
  have hx : ρ.targetFrame.framed.cut < ‖(x.1 : ℂ)‖ := by
    change ρ.targetFrame.framed.cut < ‖z.val‖
    rw [mem_sphere_zero_iff_norm.mp z.property]
    exact ρ.targetFrame.framed.cut_lt
  let y : ThreadingContract.OpenCollar Q ρ.targetFrame.framed.cut :=
    ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 x, hx⟩
  exact (c.returned.exact_return_frame x hx).trans (ρ.targetFrame.frame_agree y).symm

/-- On the source side, the chosen compact chart agrees with `sourceFrameProbe`
on the attaching circle. -/
theorem chosen_seam_probe_eq_source (c : ReturnedChartR3 ρ) (z : GaugeCircle (rootR Q)) :
    seamProbe c.chosen.compactChart ρ.radius_ok.1 z =
      sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z := by
  let x := seamProbeParam ρ.radius_ok.1 z
  have hx : ρ.sourceFrame.framed.cut < ‖(x.1 : ℂ)‖ := by
    change ρ.sourceFrame.framed.cut < ‖z.val‖
    rw [mem_sphere_zero_iff_norm.mp z.property]
    exact ρ.sourceFrame.framed.cut_lt
  let y : ThreadingContract.OpenCollar Q ρ.sourceFrame.framed.cut :=
    ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 x, hx⟩
  exact (c.chosen.restrict_eq x).trans (c.chosen.exact_frame y)

theorem sourceFrameProbe_mem_tube (c : ReturnedChartR3 ρ) (z : GaugeCircle (rootR Q)) :
    sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z ∈ c.tube.source := by
  rw [← chosen_seam_probe_eq_source c z]
  exact c.returned.contained (mem_range_self (seamProbeParam ρ.radius_ok.1 z))

/-- The returned seam probe is literally the same-track `c.tube.terminal`-image
of the source tower's attaching framing probe. -/
theorem returned_seam_probe_same_track (c : ReturnedChartR3 ρ) (z : GaugeCircle (rootR Q)) :
    seamProbe c.returned.chart ρ.radius_ok.1 z =
      (c.tube.terminal ⟨sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z,
        sourceFrameProbe_mem_tube c z⟩).val := by
  let x := seamProbeParam ρ.radius_ok.1 z
  refine (c.returned.transport_eq x).trans ?_
  exact congrArg (fun p => (c.tube.terminal p).val) (Subtype.ext (chosen_seam_probe_eq_source c z))

/-- Explicitly on the Morse flow track of `ρ.flow`. -/
theorem returned_seam_on_same_track (c : ReturnedChartR3 ρ) (z : GaugeCircle (rootR Q)) :
    (seamProbe c.returned.chart ρ.radius_ok.1 z).val =
      ρ.flow.map (c.tube.duration ⟨sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z,
        sourceFrameProbe_mem_tube c z⟩)
        (sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z).val := by
  let x := seamProbeParam ρ.radius_ok.1 z
  have htrack := ThreadingContract.returned_on_same_track c.returned x
  have hEq : c.chosen.compactChart x = sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z :=
    chosen_seam_probe_eq_source c z
  refine htrack.trans ?_
  have hsub : (⟨c.chosen.compactChart x, c.returned.contained (mem_range_self x)⟩ : c.tube.source) =
      ⟨sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z, sourceFrameProbe_mem_tube c z⟩ :=
    Subtype.ext hEq
  rw [hsub, hEq]

/-- Direct `TowerTube.frame_eq` statement on the attaching seam probe: every
`TowerTube ρ` carries `sourceFrameProbe ρ.sourceFrame` to `sourceFrameProbe ρ.targetFrame`. -/
theorem towerTube_frame_probe_same_track (τ : TowerTube ρ) (z : GaugeCircle (rootR Q))
    (hmem : sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z ∈ τ.tube.source) :
    (τ.tube.terminal ⟨sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z, hmem⟩).val =
      sourceFrameProbe ρ.targetFrame ρ.radius ρ.radius_ok z := by
  let x := seamProbeParam ρ.radius_ok.1 z
  have hxt : ρ.targetFrame.framed.cut < ‖(x.1 : ℂ)‖ := by
    change ρ.targetFrame.framed.cut < ‖z.val‖
    rw [mem_sphere_zero_iff_norm.mp z.property]; exact ρ.targetFrame.framed.cut_lt
  exact τ.frame_eq ⟨ThreadingContract.compactInOpen Q ρ.radius ρ.radius_ok.2 x, hxt⟩ hmem

/-- Upstream source-tower Whitney framing comparison (produced by H3d at the
source tower's attaching circle before threading). -/
structure SourceTowerFramingRead (F : ThreadingContract.ActualFramedTower R S₀ Q)
    (r : ℝ) (hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius)
    (g₀ : C(disk (2 * rootR Q), S₀)) (D₀ A₀ : Set S₀) where
  outer : OuterWhitneyRay (rootR Q) r g₀ D₀ A₀
  tube : OpenPartialHomeomorph (ℂ × ℂ) S₀
  center_read : ∀ z : annulus (rootR Q), (z.val, 0) ∈ tube.source ∧
    tube (z.val, 0) = g₀ (annulusInDisk z)
  seam_in : ∀ z, sourceFrameProbe F r hr z ∈ tube.target
  outer_in : ∀ z, outer.sample z ∈ tube.target
  seam_base : ∀ z, (tube.symm (sourceFrameProbe F r hr z)).1 = z.val
  outer_base : ∀ z, (tube.symm (outer.sample z)).1 = 2 * z.val
  seam_nonzero : ∀ z, (tube.symm (sourceFrameProbe F r hr z)).2 ≠ 0
  outer_nonzero : ∀ z, (tube.symm (outer.sample z)).2 ≠ 0

def SourceTowerFramingRead.seamGauge {F : ThreadingContract.ActualFramedTower R S₀ Q}
    {r : ℝ} {hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius}
    {g₀ : C(disk (2 * rootR Q), S₀)} {D₀ A₀ : Set S₀}
    (K : SourceTowerFramingRead F r hr g₀ D₀ A₀) : C(GaugeCircle (rootR Q), Circle) :=
  normalizePhase (normalValue K.tube (sourceFrameProbe F r hr) K.seam_in) K.seam_nonzero

def SourceTowerFramingRead.outerGauge {F : ThreadingContract.ActualFramedTower R S₀ Q}
    {r : ℝ} {hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius}
    {g₀ : C(disk (2 * rootR Q), S₀)} {D₀ A₀ : Set S₀}
    (K : SourceTowerFramingRead F r hr g₀ D₀ A₀) : C(GaugeCircle (rootR Q), Circle) :=
  normalizePhase (normalValue K.tube K.outer.sample K.outer_in) K.outer_nonzero

def SourceTowerFramingRead.defect {F : ThreadingContract.ActualFramedTower R S₀ Q}
    {r : ℝ} {hr : 0 < r ∧ r < GlobalSelfPlumbing.normalRadius}
    {g₀ : C(disk (2 * rootR Q), S₀)} {D₀ A₀ : Set S₀}
    (K : SourceTowerFramingRead F r hr g₀ D₀ A₀) : ℤ :=
  gaugeWinding (FiniteKinkPorts.outerRadius_pos _) K.outerGauge -
    gaugeWinding (FiniteKinkPorts.outerRadius_pos _) K.seamGauge

/-- Same-track transport compatibility: `c.tube.terminal` carries the source
outer Whitney ray and annular normal chart to the fixed target read `K₁`.
The seam ray is NOT assumed to match — its transport is proved from `c.returned`. -/
structure SameTrackFramingTransport (c : ReturnedChartR3 ρ)
    {g₀ : C(disk (2 * rootR Q), S₀)} {D₀ A₀ : Set S₀}
    {g₁ : C(disk (2 * rootR Q), S₁)} {D₁ A₁ : Set S₁}
    (K₀ : SourceTowerFramingRead ρ.sourceFrame ρ.radius ρ.radius_ok g₀ D₀ A₀)
    (K₁ : RelativePhaseRead (rootR Q) ρ.radius c.returned.chart g₁ D₁ A₁) : Prop where
  outer_in_tube : ∀ z, K₀.outer.sample z ∈ c.tube.source
  outer_transport : ∀ z,
    (c.tube.terminal ⟨K₀.outer.sample z, outer_in_tube z⟩).val = K₁.outer.sample z
  chart_transport : ∀ (p : S₀) (hp : p ∈ c.tube.source),
    p ∈ K₀.tube.target → (c.tube.terminal ⟨p, hp⟩).val ∈ K₁.tube.target ∧
      K₁.tube.symm (c.tube.terminal ⟨p, hp⟩).val = K₀.tube.symm p

/-- Same-track return preserves both the seam gauge and outer gauge pointwise. -/
theorem same_track_preserves_gauges (c : ReturnedChartR3 ρ)
    {g₀ : C(disk (2 * rootR Q), S₀)} {D₀ A₀ : Set S₀}
    {g₁ : C(disk (2 * rootR Q), S₁)} {D₁ A₁ : Set S₁}
    (K₀ : SourceTowerFramingRead ρ.sourceFrame ρ.radius ρ.radius_ok g₀ D₀ A₀)
    (K₁ : RelativePhaseRead (rootR Q) ρ.radius c.returned.chart g₁ D₁ A₁)
    (hT : SameTrackFramingTransport c K₀ K₁) :
    K₁.seamGauge = K₀.seamGauge ∧ K₁.outerGauge = K₀.outerGauge := by
  constructor
  · apply ContinuousMap.ext; intro z; apply Subtype.ext
    have hval : (K₁.tube.symm (seamProbe c.returned.chart K₁.radius_pos z)).2 =
        (K₀.tube.symm (sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z)).2 := by
      have hseam : seamProbe c.returned.chart K₁.radius_pos z =
          (c.tube.terminal ⟨sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z,
            sourceFrameProbe_mem_tube c z⟩).val := returned_seam_probe_same_track c z
      rw [hseam]
      exact congrArg Prod.snd (hT.chart_transport _ (sourceFrameProbe_mem_tube c z) (K₀.seam_in z)).2
    change (K₁.tube.symm (seamProbe c.returned.chart K₁.radius_pos z)).2 /
        ((‖(K₁.tube.symm (seamProbe c.returned.chart K₁.radius_pos z)).2‖ : ℝ) : ℂ) =
      (K₀.tube.symm (sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z)).2 /
        ((‖(K₀.tube.symm (sourceFrameProbe ρ.sourceFrame ρ.radius ρ.radius_ok z)).2‖ : ℝ) : ℂ)
    rw [hval]
  · apply ContinuousMap.ext; intro z; apply Subtype.ext
    have hval : (K₁.tube.symm (K₁.outer.sample z)).2 = (K₀.tube.symm (K₀.outer.sample z)).2 := by
      rw [← hT.outer_transport z]
      exact congrArg Prod.snd (hT.chart_transport _ (hT.outer_in_tube z) (K₀.outer_in z)).2
    change (K₁.tube.symm (K₁.outer.sample z)).2 /
        ((‖(K₁.tube.symm (K₁.outer.sample z)).2‖ : ℝ) : ℂ) =
      (K₀.tube.symm (K₀.outer.sample z)).2 /
        ((‖(K₀.tube.symm (K₀.outer.sample z)).2‖ : ℝ) : ℂ)
    rw [hval]

/-- T4 MAIN SINGLE-REQUEST THEOREM: same-track return preserves the integer
Whitney framing defect identically, and in particular carries `defect = 0` from
the source tower to the returned handle. -/
theorem same_track_preserves_defect (c : ReturnedChartR3 ρ)
    {g₀ : C(disk (2 * rootR Q), S₀)} {D₀ A₀ : Set S₀}
    {g₁ : C(disk (2 * rootR Q), S₁)} {D₁ A₁ : Set S₁}
    (K₀ : SourceTowerFramingRead ρ.sourceFrame ρ.radius ρ.radius_ok g₀ D₀ A₀)
    (K₁ : RelativePhaseRead (rootR Q) ρ.radius c.returned.chart g₁ D₁ A₁)
    (hT : SameTrackFramingTransport c K₀ K₁) :
    K₁.defect (FiniteKinkPorts.outerRadius_pos _) = K₀.defect := by
  obtain ⟨hs, ho⟩ := same_track_preserves_gauges c K₀ K₁ hT
  unfold RelativePhaseRead.defect SourceTowerFramingRead.defect
  rw [hs, ho]
  rfl

theorem same_track_preserves_defect_zero (c : ReturnedChartR3 ρ)
    {g₀ : C(disk (2 * rootR Q), S₀)} {D₀ A₀ : Set S₀}
    {g₁ : C(disk (2 * rootR Q), S₁)} {D₁ A₁ : Set S₁}
    (K₀ : SourceTowerFramingRead ρ.sourceFrame ρ.radius ρ.radius_ok g₀ D₀ A₀)
    (K₁ : RelativePhaseRead (rootR Q) ρ.radius c.returned.chart g₁ D₁ A₁)
    (hT : SameTrackFramingTransport c K₀ K₁) (h0 : K₀.defect = 0) :
    K₁.defect (FiniteKinkPorts.outerRadius_pos _) = 0 :=
  (same_track_preserves_defect c K₀ K₁ hT).trans h0

end Poincare4D.R10F.R44
