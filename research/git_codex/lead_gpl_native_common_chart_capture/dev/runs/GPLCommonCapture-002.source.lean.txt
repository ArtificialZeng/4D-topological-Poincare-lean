import GPLCommonCaptureStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

private theorem capture_neighborhood (W : Window D S) (x : M.Space) :
    ∃ U : Set M.Space, IsOpen U ∧ x ∈ U ∧
      (∀ i ∈ W.captureIndices x,
        U ⊆ (M.charts.chart (D.atlas.anchor (W.piece i).slot)).source) ∧
      (∀ a ∈ W.window, M.into (f a) ∈ U →
        ∃ i : ↥(W.captureIndices x), a ∈ interior (W.piece i.val).compactSet) := by
  classical
  let : T2Space M.Space := D.ambient_t2
  let V : Set A := ⋃ i : ↥(W.captureIndices x), interior (W.piece i.val).compactSet
  let bad := (M.into ∘ f) '' (W.window \ V)
  let old : ↥(W.captureIndices x) → Set M.Space :=
    fun i => (M.charts.chart (D.atlas.anchor (W.piece i.val).slot)).source
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_interior
  have hbad : IsClosed bad :=
    ((W.compact.inter_right hV.isClosed_compl).image
      (M.into.continuous.comp f.continuous)).isClosed
  have hxV (a : A) (ha : a ∈ W.window) (he : M.into (f a) = x) : a ∈ V := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (W.cover ha)
    have his : i ∈ W.captureIndices x := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hi, he⟩
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hi⟩
  have hxold (i : ↥(W.captureIndices x)) : x ∈ old i := by
    obtain ⟨a, _, ha, he⟩ := (Finset.mem_filter.mp i.property).2
    let p := W.piece i.val
    let u := S.source.chart p.center
    have hc : a ∈ p.compactSet := interior_subset ha
    have him := p.image_in_chart (u a) (p.parameter_cover ⟨a, hc, rfl⟩)
    rwa [u.left_inv (p.in_source hc), he] at him
  refine ⟨badᶜ ∩ ⋂ i, old i,
    hbad.isOpen_compl.inter (isOpen_iInter_of_finite fun i => (M.charts.chart _).open_source),
    ⟨?_, mem_iInter.mpr hxold⟩, ?_, ?_⟩
  · rintro ⟨a, ha, he⟩
    exact ha.2 (hxV a ha.1 he)
  · intro i hi y hy
    exact mem_iInter.mp hy.2 ⟨i, hi⟩
  · intro a ha hy
    by_contra h
    exact hy.1 ⟨a, ⟨ha, fun hv => h (mem_iUnion.mp hv)⟩, rfl⟩

private theorem capture_ball_of_open {U : Set M.Space} (hU : IsOpen U) {x : M.Space}
    (hx : x ∈ U) {b : ℝ} (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ 2 * η < b ∧ D.captureBall x (2 * η) ⊆ U := by
  let : MetricSpace M.Space := D.metric
  have hmetric : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace U := by
    rw [D.compatible]
    exact hU
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hmetric x hx
  let η := min (r / 4) (b / 4)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηr : η ≤ r / 4 := min_le_left _ _
  have hηb : η ≤ b / 4 := min_le_right _ _
  refine ⟨η, hη, by linarith, ?_⟩
  intro y hy
  have hd : D.metric.dist y x ≤ 2 * η := hy
  exact hrU (mem_ball.mpr (by change D.metric.dist y x < r; linarith))

private theorem capture_ball_closed (x : M.Space) (r : ℝ) :
    IsClosed (D.captureBall x r) := by
  have h : @IsClosed M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (D.captureBall x r) := by
    let : MetricSpace M.Space := D.metric
    exact Metric.isClosed_closedBall
  rwa [D.compatible] at h

/-- Restrict the original source piece and take the genuine smooth transition on
an open parameter domain. The construction also applies if the restriction is empty. -/
private theorem restrict_piece (W : Window D S) (i : Fin W.count)
    (j : Fin D.atlas.count) {L : Set M.Space} (hL : IsClosed L)
    (hwindow : (M.into ∘ f) ⁻¹' L ⊆ W.window)
    (hchart : L ⊆ (M.charts.chart (D.atlas.anchor j)).source) :
    ∃ q : Piece D S, q.center = (W.piece i).center ∧ q.slot = j ∧
      q.compactSet = (W.window ∩ (W.piece i).compactSet) ∩ (M.into ∘ f) ⁻¹' L := by
  let p := W.piece i
  let K := (W.window ∩ p.compactSet) ∩ (M.into ∘ f) ⁻¹' L
  let u := S.source.chart p.center
  let old := M.charts.chart (D.atlas.anchor p.slot)
  let common := M.charts.chart (D.atlas.anchor j)
  let read : ℂ → M.Space := M.into ∘ f ∘ u.symm
  let transition := old.symm.trans common
  let U := p.parameterOpen ∩ p.extension ⁻¹' transition.source
  let F := common ∘ old.symm ∘ p.extension
  have hKset : K = p.compactSet ∩ (M.into ∘ f) ⁻¹' L := by
    ext a
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hwindow h.2, h.1⟩, h.2⟩⟩
  have hK : IsCompact K := by
    rw [hKset]
    exact p.compact.inter_right (hL.preimage (M.into.continuous.comp f.continuous))
  have hKu : K ⊆ u.source := fun _ h => p.in_source h.1.2
  have huK : IsCompact (u '' K) := hK.image_of_continuousOn (u.continuousOn.mono hKu)
  have hU : IsOpen U :=
    p.open_parameter.inter (transition.open_source.preimage p.smooth_extension.continuous)
  have huU : u '' K ⊆ U := by
    rintro z ⟨a, ha, rfl⟩
    have hz := p.parameter_cover ⟨a, ha.1.2, rfl⟩
    have ho : read (u a) ∈ old.source := p.image_in_chart _ hz
    have hc : read (u a) ∈ common.source := by
      change M.into (f (u.symm (u a))) ∈ common.source
      rw [u.left_inv (hKu ha)]
      exact hchart ha.2
    have he : p.extension (u a) = old (read (u a)) := p.coordinates hz
    refine ⟨hz, ?_⟩
    change p.extension (u a) ∈ old.target ∧ old.symm (p.extension (u a)) ∈ common.source
    rw [he, old.left_inv ho]
    exact ⟨old.map_source ho, hc⟩
  have hread (z : ℂ) (hz : z ∈ U) :
      p.extension z = old (read z) ∧ read z ∈ old.source ∧ read z ∈ common.source := by
    have he : p.extension z = old (read z) := p.coordinates hz.1
    have ho : read z ∈ old.source := p.image_in_chart z hz.1
    have hc : old.symm (p.extension z) ∈ common.source := hz.2.2
    rw [he, old.left_inv ho] at hc
    exact ⟨he, ho, hc⟩
  have hsmooth : ContDiffOn ℝ ∞ F U := by
    intro z hz
    obtain ⟨he, ho, hc⟩ := hread z hz
    have ht := transition_smooth_at M.charts (D.atlas.anchor p.slot) (D.atlas.anchor j)
      (read z) ho hc
    rw [← he] at ht
    exact (ht.comp z p.smooth_extension.contDiffAt).contDiffWithinAt
  obtain ⟨G, hG, heq⟩ := extend_near_compact huK hU huU F hsmooth
  let O := U ∩ interior {z | G z = F z}
  have hO : IsOpen O := hU.inter isOpen_interior
  have huO : u '' K ⊆ O := fun z hz =>
    ⟨huU hz, mem_interior_iff_mem_nhds.mpr (heq z hz)⟩
  refine ⟨{
    center := p.center
    compactSet := K
    compact := hK
    in_source := hKu
    slot := j
    parameterOpen := O
    open_parameter := hO
    in_target := fun _ hz => p.in_target hz.1.1
    parameter_cover := huO
    image_in_chart := fun z hz => (hread z hz.1).2.2
    extension := G
    smooth_extension := hG
    coordinates := ?_
  }, rfl, rfl, rfl⟩
  intro z hz
  obtain ⟨he, ho, _⟩ := hread z hz.1
  have hGF : z ∈ {w | G w = F w} := interior_subset hz.2
  change G z = common (read z)
  rw [hGF]
  change common (old.symm (p.extension z)) = common (read z)
  rw [he, old.left_inv ho]

private theorem capture_window (W : Window D S) (x : M.Space) (η : ℝ)
    (j : Fin D.atlas.count) (U : Set M.Space)
    (hU : D.captureBall x (2 * η) ⊆ U)
    (hold : ∀ i ∈ W.captureIndices x,
      U ⊆ (M.charts.chart (D.atlas.anchor (W.piece i).slot)).source)
    (hcover : ∀ a ∈ W.window, M.into (f a) ∈ U →
      ∃ i : ↥(W.captureIndices x), a ∈ interior (W.piece i.val).compactSet)
    (hwindow : (M.into ∘ f) ⁻¹' D.captureBall x (2 * η) ⊆ W.window)
    (hchart : D.captureBall x (2 * η) ⊆ (M.charts.chart (D.atlas.anchor j)).source) :
    Nonempty (WindowCapture W x η j) := by
  choose q hcenter hj hK using fun i : ↥(W.captureIndices x) =>
    restrict_piece W i.val j (capture_ball_closed (D := D) x _) hwindow hchart
  refine ⟨⟨q, hcenter, hj, hK, fun i hi => hU.trans (hold i hi), ?_⟩⟩
  intro a ha hball
  obtain ⟨i, hi⟩ := hcover a ha (hU hball)
  refine ⟨i, hi, ?_⟩
  rw [hK]
  exact ⟨⟨ha, interior_subset hi⟩, hball⟩

/-- Capture every preimage of the outer ball in both original windows. -/
theorem commonCapture_holds (P : Problem D S T) (x : M.Space) :
    commonCaptureTarget P x := by
  intro hx hfirst hsecond
  obtain ⟨a₀, _, ha₀⟩ := hfirst
  obtain ⟨b₀, _, hb₀⟩ := hsecond
  obtain ⟨j, hj⟩ := D.atlas.cover x (P.region_regular hx.1)
  obtain ⟨V, hV, hxV, hVold, hVcover⟩ := capture_neighborhood P.first x
  obtain ⟨W, hW, hxW, hWold, hWcover⟩ := capture_neighborhood P.second x
  let chart := M.charts.chart (D.atlas.anchor j)
  let U := ((P.region \ P.fixedSet) ∩ chart.source) ∩ (V ∩ W)
  have hU : IsOpen U :=
    ((P.open_region.sdiff P.closed_fixedSet).inter chart.open_source).inter (hV.inter hW)
  have hxU : x ∈ U := ⟨⟨hx, hj⟩, hxV, hxW⟩
  obtain ⟨η, hη, hbuf, hball⟩ := capture_ball_of_open (D := D) hU hxU P.buffer_pos
  have hchart : D.captureBall x (2 * η) ⊆ chart.source := fun _ hy => (hball hy).1.2
  have hs : (M.into ∘ f) ⁻¹' D.captureBall x (2 * η) ⊆ P.first.window := by
    intro a ha
    by_contra h
    have hsep := P.separated a b₀ (Or.inl h)
    rw [hb₀] at hsep
    exact (not_le_of_gt hbuf) (hsep.trans ha)
  have ht : (M.into ∘ g) ⁻¹' D.captureBall x (2 * η) ⊆ P.second.window := by
    intro b hb
    by_contra h
    have hsep := P.separated a₀ b (Or.inr h)
    rw [ha₀] at hsep
    let : MetricSpace M.Space := D.metric
    change P.buffer ≤ dist x (M.into (g b)) at hsep
    rw [dist_comm] at hsep
    exact (not_le_of_gt hbuf) (hsep.trans hb)
  obtain ⟨first⟩ := capture_window P.first x η j V (fun _ h => (hball h).2.1)
    hVold hVcover hs hchart
  obtain ⟨second⟩ := capture_window P.second x η j W (fun _ h => (hball h).2.2)
    hWold hWcover ht hchart
  exact ⟨⟨j, η, hη, (fun _ h => (hball h).1.1), hchart, first, second⟩⟩

private theorem WindowCapture.coordinate_at {W : Window D S} {x : M.Space} {η : ℝ}
    {j : Fin D.atlas.count} (C : WindowCapture W x η j)
    (i : ↥(W.captureIndices x)) {a : A} (ha : a ∈ (C.piece i).compactSet) :
    (C.piece i).extension ((S.source.chart (W.piece i.val).center) a) =
      (M.charts.chart (D.atlas.anchor j)) (M.into (f a)) := by
  let p := C.piece i
  let u := S.source.chart p.center
  have h := p.coordinates (p.parameter_cover ⟨a, ha, rfl⟩)
  change p.extension (u a) =
    (M.charts.chart (D.atlas.anchor p.slot)) (M.into (f (u.symm (u a)))) at h
  rw [u.left_inv (p.in_source ha)] at h
  change (C.piece i).extension ((S.source.chart (C.piece i).center) a) =
    (M.charts.chart (D.atlas.anchor (C.piece i).slot)) (M.into (f a)) at h
  rwa [C.same_center i, C.common_slot i] at h

/-- Any actual new common endpoint at the stated displacement uses the same
captured branch families. The triangle inequality puts the old endpoint in the outer ball. -/
theorem captureEndpoint_holds {P : Problem D S T} {x : M.Space} (C : CommonCapture P x) :
    captureEndpointTarget C := by
  intro a b y hy hsmall hmove
  let : MetricSpace M.Space := D.metric
  change dist y x < C.η at hsmall
  change dist y (M.into (f a)) < min (P.buffer / 2) C.η at hmove
  rw [dist_comm] at hmove
  have hbuf := hmove.trans_le (min_le_left _ _)
  have heta := hmove.trans_le (min_le_right _ _)
  have hsep : ¬(a ∉ P.first.window ∨ b ∉ P.second.window) := by
    intro hout
    have h := P.separated a b hout
    rw [← hy] at h
    change P.buffer ≤ dist (M.into (f a)) y at h
    linarith [P.buffer_pos]
  have ha : a ∈ P.first.window := by
    by_contra h
    exact hsep (Or.inl h)
  have hb : b ∈ P.second.window := by
    by_contra h
    exact hsep (Or.inr h)
  have hba : M.into (f a) ∈ D.captureBall x (2 * C.η) := by
    change dist (M.into (f a)) x ≤ 2 * C.η
    linarith [dist_triangle (M.into (f a)) y x]
  have hbb : M.into (g b) ∈ D.captureBall x (2 * C.η) := by
    rw [← hy]
    change dist y x ≤ 2 * C.η
    linarith [C.positive]
  obtain ⟨i, _, hi⟩ := C.first.covers a ha hba
  obtain ⟨k, _, hk⟩ := C.second.covers b hb hbb
  exact ⟨ha, hb, i, k, hi, hk, C.first.coordinate_at i hi,
    hy.symm ▸ C.second.coordinate_at k hk⟩

end Poincare4D.GPL.Global
