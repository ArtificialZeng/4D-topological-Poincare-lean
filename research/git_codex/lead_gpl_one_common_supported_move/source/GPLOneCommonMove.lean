import GPLSharedSard

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {x : M.Space}

private theorem exists_chart_move_radius (C : CommonCapture P x)
    (hx : x ∈ P.region \ P.fixedSet) :
    ∃ r : ℝ, 0 < r ∧ closedBall (C.chart x) (4 * r) ⊆ C.chart.target ∧
      C.moveSupport r ⊆ (P.region \ P.fixedSet) ∩ {y | D.metric.dist y x < C.η} := by
  let e := C.chart
  let V : Set M.Space := {y | D.metric.dist y x < C.η}
  have hxV : x ∈ V := by
    let : MetricSpace M.Space := D.metric
    exact mem_ball_self C.positive
  have hV : IsOpen V := by
    have h : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace V := by
      let : MetricSpace M.Space := D.metric
      exact isOpen_ball
    rwa [D.compatible] at h
  have hxe : x ∈ e.source := C.ball_chart (by
    let : MetricSpace M.Space := D.metric
    exact mem_closedBall_self (by linarith [C.positive] : 0 ≤ 2 * C.η))
  have ht := e.map_source hxe
  let U : Set M.Space := (P.region \ P.fixedSet) ∩ V
  have hU : IsOpen U := (P.open_region.sdiff P.closed_fixedSet).inter hV
  have hU' : U ∈ nhds (e.symm (e x)) := by
    rw [e.left_inv hxe]
    exact hU.mem_nhds ⟨hx, hxV⟩
  have hpre : e.symm ⁻¹' U ∈ nhds (e x) := e.symm.continuousAt ht hU'
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds ht) hpre)
  have hsub : closedBall (e x) (4 * (δ / 8)) ⊆ e.target ∩ e.symm ⁻¹' U := by
    intro z hz
    apply hδW
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  refine ⟨δ / 8, by linarith, fun z hz => (hsub hz).1, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact (hsub hz).2

private theorem stored_chart_modulus {Z : Type*} (m : MetricSpace Z)
    (τ : TopologicalSpace Z) (hm : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = τ)
    (e : @OpenPartialHomeomorph Z E τ inferInstance) {K : Set E}
    (hK : IsCompact K) (ht : K ⊆ e.target) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ w ∈ K, dist z w < δ →
      m.dist (e.symm z) (e.symm w) < d := by
  subst τ
  let : MetricSpace Z := m
  exact chart_inverse_modulus e hK ht hd

private theorem pasted_read {q : M.Space} {K : Set E} {h : ℝ → E ≃ₜ E}
    (B : PastedFamily M q K h) (t : ℝ) {y : M.Space}
    (hy : y ∈ (M.charts.chart q).source) :
    (M.charts.chart q) (B.H t y) = h t ((M.charts.chart q) y) := by
  let e := M.charts.chart q
  have ht := (invariant_of_fixed_compl (h t) B.target_support (B.local_fixed t) (e y)).mp
    (e.map_source hy)
  rw [B.marking t y hy, e.right_inv ht]

private theorem pasted_metric_small {q : M.Space} {K : Set E} {h : ℝ → E ≃ₜ E}
    (B : PastedFamily M q K h) {d δ : ℝ} (hd : 0 < d)
    (hmod : ∀ z ∈ K, ∀ w ∈ K, dist z w < δ →
      D.metric.dist ((M.charts.chart q).symm z) ((M.charts.chart q).symm w) < d)
    (hsmall : ∀ t z, dist (h t z) z < δ) :
    ∀ t y, D.metric.dist (B.H t y) y < d ∧ D.metric.dist ((B.H t).symm y) y < d := by
  let e := M.charts.chart q
  let : MetricSpace M.Space := D.metric
  have forward (t : ℝ) (y : M.Space) : dist (B.H t y) y < d := by
    by_cases hy : y ∈ e.symm '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      have ht := B.target_support hz
      have hin := (invariant_of_fixed_compl (h t) (Subset.rfl : K ⊆ K)
        (B.local_fixed t) z).mp hz
      rw [B.marking t _ (e.map_target ht), e.right_inv ht]
      exact hmod _ hin _ hz (hsmall t z)
    · simpa only [(B.fixed t y hy).1, dist_self] using hd
  intro t y
  refine ⟨forward t y, ?_⟩
  change dist ((B.H t).symm y) y < d
  rw [dist_comm]
  simpa only [Homeomorph.apply_symm_apply] using forward t ((B.H t).symm y)

private theorem actual_active_pairs (C : CommonCapture P x) {r : ℝ} (hr : 0 < r)
    (hR : C.moveSupport r ⊆ (P.region \ P.fixedSet) ∩ {y | D.metric.dist y x < C.η})
    {ρ : E → ℝ} (hρ : Cutoff ρ (closedBall (C.chart x) (2 * r)) (ball (C.chart x) (4 * r)))
    {v : E} (hvr : ‖v‖ < r) {h : ℝ → E ≃ₜ E}
    (B : PastedFamily M (D.atlas.anchor C.slot) (closedBall (C.chart x) (4 * r)) h)
    (hform : ∀ z, h 1 z = z + ρ z • v) (hmove : ∀ z, dist (h 1 z) z ≤ ‖v‖)
    (k : X ≃ₜ X) (hk : ∀ t' : X, M.into (k t') = B.H 1 (M.into t'))
    (hsmall : ∀ y, D.metric.dist (B.H 1 y) y < min (P.buffer / 2) C.η)
    (hreg : ∀ (i : ↥(P.first.captureIndices x)) (j : ↥(P.second.captureIndices x)) z w,
      0 < ρ ((C.first.piece i).extension z) →
      movedSheet (C.first.piece i).extension (ρ ∘ (C.first.piece i).extension) v z =
        (C.second.piece j).extension w →
      SheetTransverse (movedSheet (C.first.piece i).extension (ρ ∘ (C.first.piece i).extension) v)
        (C.second.piece j).extension z w) :
    ActiveCapturedPairs C r ρ v k := by
  intro a b hab hy
  let e := C.chart
  let y := M.into (g b)
  let old := M.into (f a)
  have hmark : B.H 1 old = y := by
    rw [← hk]
    exact congrArg M.into hab
  have hyS : y ∈ e.source := hy.1
  have hyK : y ∈ C.moveSupport r := by
    refine ⟨e y, ?_, e.left_inv hyS⟩
    exact (ball_subset_closedBall (x := e x) (ε := 4 * r))
      (ball_subset_ball (by linarith : r ≤ 4 * r) hy.2)
  have holdS : old ∈ e.source := by
    apply (invariant_of_fixed_compl (B.H 1) B.support_chart (fun z hz => (B.fixed 1 z hz).1) old).mpr
    rwa [hmark]
  have hcoords : e y = h 1 (e old) := by
    rw [← hmark]
    exact pasted_read B 1 holdS
  have holdM : e old ∈ closedBall (e x) (2 * r) := by
    have hdy : dist (e y) (e x) < r := hy.2
    have hdo : dist (e old) (e y) ≤ ‖v‖ := by rw [dist_comm, hcoords]; exact hmove _
    apply mem_closedBall.mpr
    linarith [dist_triangle (e old) (e y) (e x)]
  have hyη : D.metric.dist y x < C.η := (hR hyK).2
  have hm : D.metric.dist y old < min (P.buffer / 2) C.η := hmark ▸ hsmall old
  obtain ⟨ha, hb, i, j, hai, hbj, hF, hG⟩ := captureEndpoint_holds C a b y rfl hyη hm
  let p := C.first.piece i
  let q := C.second.piece j
  let u := S.source.chart p.center
  let w := T.source.chart q.center
  let F := movedSheet p.extension (ρ ∘ p.extension) v
  have haF : p.extension (u a) = e old := by
    simpa only [u, p, e, old, CommonCapture.chart, C.first.same_center i] using hF
  have hbG : q.extension (w b) = e y := by
    simpa only [w, q, e, CommonCapture.chart, C.second.same_center j] using hG
  have hρa : ρ (p.extension (u a)) = 1 := by
    rw [haF]
    exact hρ.2.2.2.1 holdM
  have hFG : F (u a) = q.extension (w b) := by
    rw [hbG, hcoords, hform]
    change p.extension (u a) + ρ (p.extension (u a)) • v = _
    rw [haF]
  have htr : SheetTransverse F q.extension (u a) (w b) :=
    hreg i j (u a) (w b) (by rw [hρa]; exact zero_lt_one) hFG
  refine ⟨ha, hb, i, j, hai, hbj, hρa, hFG, htr, ?_, ?_⟩
  · have hu := p.parameter_cover ⟨a, hai, rfl⟩
    filter_upwards [p.open_parameter.mem_nhds hu] with z hz
    let o := M.into (f (u.symm z))
    have ho : o ∈ e.source := by
      simpa only [o, u, p, e, CommonCapture.chart, C.first.common_slot i] using p.image_in_chart z hz
    have hFo : p.extension z = e o := by
      have hz' := p.coordinates hz
      change p.extension z = (M.charts.chart (D.atlas.anchor p.slot)) o at hz'
      simpa only [p, e, CommonCapture.chart, C.first.common_slot i] using hz'
    change p.extension z + ρ (p.extension z) • v = e (M.into (k (f (u.symm z))))
    rw [hk]
    change p.extension z + ρ (p.extension z) • v = e (B.H 1 o)
    have hpast : e (B.H 1 o) = h 1 (e o) := pasted_read B 1 ho
    rw [hpast, hform, hFo]
  · have hw := q.parameter_cover ⟨b, hbj, rfl⟩
    filter_upwards [q.open_parameter.mem_nhds hw] with z hz
    have hz' := q.coordinates hz
    change q.extension z = (M.charts.chart (D.atlas.anchor q.slot)) (M.into (g (w.symm z))) at hz'
    change q.extension z = e (M.into (g (w.symm z)))
    simpa only [q, e, CommonCapture.chart, C.second.common_slot j] using hz'

/-- One actual supported Sard move, starting from the original GPL problem. -/
theorem oneCommonMove_holds (P : Problem D S T) (x : M.Space) (ε : ℝ) :
    oneCommonMoveTarget P x ε := by
  intro hx ha hb hε
  obtain ⟨C⟩ := commonCapture_holds P x hx ha hb
  obtain ⟨r, hr, ht, hR⟩ := exists_chart_move_radius C hx
  let e := C.chart
  let K := closedBall (e x) (4 * r)
  let : T2Space M.Space := D.ambient_t2
  have hK : IsCompact K := isCompact_closedBall _ _
  have hd : 0 < min C.η (min (P.buffer / 2) ε) :=
    lt_min C.positive (lt_min (half_pos P.buffer_pos) hε)
  obtain ⟨δ, hδ, hmod⟩ := stored_chart_modulus D.metric M.topology D.compatible e hK ht hd
  obtain ⟨ρ, L, hρ, hL, _⟩ := exists_neighbourhood_cutoff (e x) (2 * r) (4 * r)
    (by linarith) (by linarith)
  have hlip : 0 < 1 / ((L : ℝ) + 1) := by positivity
  obtain ⟨v, hv, hreg⟩ := exists_small_shared_cutoff
    (fun i => (C.first.piece i).extension) (fun j => (C.second.piece j).extension) ρ
    (fun i => (C.first.piece i).smooth_extension) (fun j => (C.second.piece j).smooth_extension)
    hρ.1 (lt_min hlip (lt_min hδ (lt_min hr hε)))
  have hvL := hv.trans_le (min_le_left _ _)
  have hvδε := hv.trans_le (min_le_right _ _)
  have hvδ := hvδε.trans_le (min_le_left _ _)
  have hvre := hvδε.trans_le (min_le_right _ _)
  have hvr := hvre.trans_le (min_le_left _ _)
  have hve := hvre.trans_le (min_le_right _ _)
  obtain ⟨h, hform, hs, hsi, h0, h1, hfixed, hdist⟩ :=
    native_supported_isotopy hρ L hL v hvL
  obtain ⟨B⟩ := exists_pasted_family M (D.atlas.anchor C.slot) hK ht h hs hsi
    (fun t z hz => (hfixed t z (fun hh => hz (ball_subset_closedBall hh))).1)
  have hRange : e.symm '' K ⊆ range M.into :=
    fun _ hz => P.region_in_range (hR hz).1.1
  obtain ⟨k, hk, hkj, hkji⟩ := exists_joint_native_lift M B.H hRange
    (fun t y hy => (B.fixed t y hy).1) B.joint B.joint_inverse
  obtain ⟨I, hI⟩ := transport_immersion M S B.H B.smooth B.smooth_inverse 1 (k 1) (hk 1)
    (B.regular 1)
  have hsmall := pasted_metric_small B hd hmod (fun t z => (hdist t z).1.trans_lt hvδ)
  have hchart : x ∈ e.source := C.ball_chart (by
    let : MetricSpace M.Space := D.metric
    exact mem_closedBall_self (by linarith [C.positive] : 0 ≤ 2 * C.η))
  have hN : IsOpen (C.moveNeighborhood r) :=
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hinit : ∀ t ≤ 0, B.H t = Homeomorph.refl M.Space :=
    fun t ht' => B.identity_of_local t (h0 t ht')
  have hterm : ∀ t, 1 ≤ t → B.H t = B.H 1 := fun t ht' => B.eq_of_local_eq t 1 (h1 t ht')
  refine ⟨C, ⟨{
    r := r
    radius_pos := hr
    neighborhood_open := hN
    center_mem := ⟨hchart, mem_ball_self hr⟩
    support_region := hR
    ρ := ρ
    cutoff := hρ
    v := v
    coordinate_size := hvre
    localFamily := h
    formula := hform
    pasted := B
    lift := k
    marking := hk
    lift_joint := hkj
    lift_joint_inverse := hkji
    initial := hinit
    terminal := hterm
    lift_initial := fun t ht' => native_identity_of_ambient_identity M hk (hinit t ht')
    lift_terminal := fun t ht' => native_eq_of_ambient_eq M hk (hterm t ht')
    small := hsmall
    chart_small := B.chart_small D C.slot (fun t z => (hdist t z).1.trans_lt hve)
    chart_small_inverse := B.symm.chart_small D C.slot (fun t z => (hdist t z).2.trans_lt hve)
    immersion := I
    same_source := hI
    active := actual_active_pairs C hr hR hρ hvr B
      (fun z => by rw [hform, Real.smoothTransition.one_of_one_le le_rfl, one_smul])
      (fun z => (hdist 1 z).1) (k 1) (hk 1) (fun y => ?_) hreg
  }⟩⟩
  exact lt_min ((hsmall 1 y).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    ((hsmall 1 y).1.trans_le (min_le_left _ _))

end Poincare4D.GPL.Global
