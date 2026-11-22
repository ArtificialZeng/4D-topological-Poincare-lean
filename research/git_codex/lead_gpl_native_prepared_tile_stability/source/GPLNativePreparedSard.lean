import GPLNativeTileTransfer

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

-- These metric and active-pair arguments specialize the pinned one-step
-- proof to the member of the fixed family chosen after stability.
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

/-- Each tile's open chart domain contains the full product with the same
stability ball used to select the Sard vector. -/
theorem PreparedTile.native_read_domain_on_stable_ball (I : PreparedTile S T D)
    (V : SupportedVariation P) (δ : ℝ)
    (hstable : ∀ v : E, ‖v‖ < δ → v ∈ V.parameters ∧ I.preserves V v) :
    let u := S.source.chart I.first.center
    let c := M.charts.chart (D.atlas.anchor I.first.slot)
    ∃ O : Set (E × ℂ), IsOpen O ∧
      ball (0 : E) δ ×ˢ (Prod.fst '' I.pairs) ⊆ O ∧
      ContDiffOn ℝ ∞ (fun vz : E × ℂ =>
        c (M.into (moved (V.lift vz.1) f (u.symm vz.2)))) O := by
  obtain ⟨O, hopen, _, _, hdomain, hsmooth⟩ := I.native_read_domain V
  refine ⟨O, hopen, ?_, hsmooth⟩
  rintro ⟨v, z⟩ ⟨hv, hz⟩
  obtain ⟨a, ha, rfl⟩ := hz
  have hv' := hstable v (mem_ball_zero_iff.mp hv)
  exact hdomain v hv'.1 a.1 ⟨a, ha, rfl⟩ ((hv'.2 a ha).1)

/-- Use the actual C¹ radius before taking the one shared Sard vector from
the fixed family. The very same ambient and native move is then refreshed. -/
theorem nativePreparedSard_holds (P : Problem D S T) {n : ℕ}
    (I : Fin n → PreparedTile S T D) (x : M.Space) (ε : ℝ) :
    nativePreparedSardTarget P I x ε := by
  intro hx ha hb hε
  obtain ⟨γ, hγ, hγmargin⟩ := firstChartMargin_holds P
  let α := min ε γ
  have hα : 0 < α := lt_min hε hγ
  have hm : FirstChartMargin P α := fun i a ha' y hy =>
    hγmargin i a ha' y (hy.trans_le (min_le_right _ _))
  obtain ⟨C⟩ := commonCapture_holds P x hx ha hb
  obtain ⟨F⟩ := fixedSardFamily_holds P x C hx
  obtain ⟨δ, hδ, hstable⟩ := finite_prepared_tiles_c1 I F.variation
  let e := C.chart
  let K := closedBall (e x) (4 * F.r)
  let d := min C.η (min (P.buffer / 2) α)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hd : 0 < d := lt_min C.positive (lt_min (half_pos P.buffer_pos) hα)
  obtain ⟨μ, hμ, hmod⟩ := stored_chart_modulus D.metric M.topology D.compatible e hK
    (F.pasted 0).target_support hd
  obtain ⟨v, hv, hreg⟩ := exists_small_shared_cutoff
    (fun i => (C.first.piece i).extension) (fun j => (C.second.piece j).extension) F.ρ
    (fun i => (C.first.piece i).smooth_extension) (fun j => (C.second.piece j).smooth_extension)
    F.cutoff.1 (lt_min hδ (lt_min hμ (lt_min F.r_pos hα)))
  have hvδ := hv.trans_le (min_le_left _ _)
  have htail := hv.trans_le (min_le_right _ _)
  have hvμ := htail.trans_le (min_le_left _ _)
  have hvra := htail.trans_le (min_le_right _ _)
  have hvr := hvra.trans_le (min_le_left _ _)
  have hvα := hvra.trans_le (min_le_right _ _)
  have hpres := hstable v hvδ
  let B := F.pasted v
  let k := F.lift v
  have hform (t : ℝ) (z : E) :
      F.localMove v t z = z + F.ρ z • (Real.smoothTransition t • v) := by
    rw [F.formula, F.vector_eq v hpres.1]
  have hdist (t : ℝ) (z : E) :
      dist (F.localMove v t z) z ≤ ‖v‖ ∧ dist ((F.localMove v t).symm z) z ≤ ‖v‖ := by
    simpa only [F.vector_eq v hpres.1] using F.local_small v t z
  have hsmall := pasted_metric_small B hd hmod (fun t z => (hdist t z).1.trans_lt hvμ)
  have hinit : ∀ t ≤ 0, B.H t = Homeomorph.refl M.Space :=
    fun t ht => B.identity_of_local t (F.local_initial v t ht)
  have hterm : ∀ t, 1 ≤ t → B.H t = B.H 1 :=
    fun t ht => B.eq_of_local_eq t 1 (F.local_terminal v t ht)
  obtain ⟨J, hJ⟩ := transport_immersion M S B.H B.smooth B.smooth_inverse 1 (k 1)
    (F.marking v 1) (B.regular 1)
  have hchart : x ∈ e.source := C.ball_chart (by
    let : MetricSpace M.Space := D.metric
    exact mem_closedBall_self (by linarith [C.positive] : 0 ≤ 2 * C.η))
  have hN : IsOpen (C.moveNeighborhood F.r) :=
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hsmall' (y : M.Space) : D.metric.dist (B.H 1 y) y < min (P.buffer / 2) C.η :=
    lt_min ((hsmall 1 y).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      ((hsmall 1 y).1.trans_le (min_le_left _ _))
  let W : OneCommonMove C α := {
    r := F.r
    radius_pos := F.r_pos
    neighborhood_open := hN
    center_mem := ⟨hchart, mem_ball_self F.r_pos⟩
    support_region := F.support_region
    ρ := F.ρ
    cutoff := F.cutoff
    v := v
    coordinate_size := hvra
    localFamily := F.localMove v
    formula := hform
    pasted := B
    lift := k
    marking := F.marking v
    lift_joint := F.lift_joint v
    lift_joint_inverse := F.lift_inverse v
    initial := hinit
    terminal := hterm
    lift_initial := fun t ht => native_identity_of_ambient_identity M (F.marking v) (hinit t ht)
    lift_terminal := fun t ht => native_eq_of_ambient_eq M (F.marking v) (hterm t ht)
    small := hsmall
    chart_small := B.chart_small D C.slot (fun t z => (hdist t z).1.trans_lt hvα)
    chart_small_inverse := B.symm.chart_small D C.slot (fun t z => (hdist t z).2.trans_lt hvα)
    immersion := J
    same_source := hJ
    active := actual_active_pairs C F.r_pos F.support_region F.cutoff hvr B
      (fun z => by rw [hform, Real.smoothTransition.one_of_one_le le_rfl, one_smul])
      (fun z => (hdist 1 z).1) (k 1) (F.marking v 1) hsmall' hreg
  }
  have htile (i : Fin n) : (I i).nativePreserves W.immersion := by
    have h := (I i).native_of_preserves F.variation v (hpres.2 i)
    rw [F.lift_terminal v] at h
    exact h J hJ
  exact ⟨α, hα, min_le_left _ _, hm, C, F, δ, hδ, hstable, W,
    hvδ, rfl, rfl, rfl, rfl, W.refresh hm, htile, W.transverseAt⟩

/-- The refreshed prepared open can be enlarged by the actual new transverse
neighborhood of this same move. -/
theorem OneCommonMove.prepared_open_with_new_neighborhood (C : CommonCapture P x)
    {α : ℝ} (W : OneCommonMove C α) (R : RefreshedProblem P W.immersion) :
    ∃ U : Set M.Space, IsOpen U ∧ P.fixedSet ∪ C.moveNeighborhood W.r ⊆ U ∧
      ∀ a b, M.into (moved (W.lift 1) f a) ∈ U →
        moved (W.lift 1) f a = g b → TransverseAt W.immersion T a b := by
  obtain ⟨U, hU, hfixed, htrans⟩ := R.problem.prepared
  rw [R.fixedSet] at hfixed
  refine ⟨U ∪ C.moveNeighborhood W.r, hU.union W.neighborhood_open,
    union_subset_union hfixed Subset.rfl, ?_⟩
  intro a b hy hab
  rcases hy with hy | hy
  · exact htrans a b hy hab
  · apply W.transverseAt a b hab
    rwa [← hab]

/-- All time slices of the concrete family fix the literal native points
outside its single compact support. -/
theorem FixedSardFamily.lift_fixed (C : CommonCapture P x) (F : FixedSardFamily C)
    (v : E) (t : ℝ) (y : X) (hy : M.into y ∉ C.moveSupport F.r) : F.lift v t y = y := by
  apply M.embedding.injective
  exact (F.marking v t y).trans (((F.pasted v).fixed t (M.into y) hy).1)

end Poincare4D.GPL.Global
