import GPLFixedCapturePlan

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {x : M.Space}

/-- Restrict an actual current piece to a compact subset and change only its
ambient chart. Coordinates extend from an honest open parameter domain. -/
theorem rechart_compact_piece (p : Piece D S) (j : Fin D.atlas.count) {K : Set A}
    (hK : IsCompact K) (hsub : K ⊆ p.compactSet)
    (hchart : ∀ a ∈ K, M.into (f a) ∈ (M.charts.chart (D.atlas.anchor j)).source) :
    ∃ q : Piece D S, q.center = p.center ∧ q.slot = j ∧ q.compactSet = K := by
  let u := S.source.chart p.center
  let old := M.charts.chart (D.atlas.anchor p.slot)
  let common := M.charts.chart (D.atlas.anchor j)
  let read : ℂ → M.Space := M.into ∘ f ∘ u.symm
  let transition := old.symm.trans common
  let U := p.parameterOpen ∩ p.extension ⁻¹' transition.source
  let F := common ∘ old.symm ∘ p.extension
  have hKu : K ⊆ u.source := hsub.trans p.in_source
  have huK : IsCompact (u '' K) := hK.image_of_continuousOn (u.continuousOn.mono hKu)
  have hU : IsOpen U :=
    p.open_parameter.inter (transition.open_source.preimage p.smooth_extension.continuous)
  have huU : u '' K ⊆ U := by
    rintro z ⟨a, ha, rfl⟩
    have hz := p.parameter_cover ⟨a, hsub ha, rfl⟩
    have ho : read (u a) ∈ old.source := p.image_in_chart _ hz
    have hc : read (u a) ∈ common.source := by
      change M.into (f (u.symm (u a))) ∈ common.source
      rw [u.left_inv (hKu ha)]
      exact hchart a ha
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

/-- Rebuild the immutable original common-chart subpieces from the actual
current designated pieces. The marking is cumulative and no current point over
the old centre is required. -/
theorem fixedWindowRefresh_holds (P : Problem D S T) (x : M.Space) (C : CommonCapture P x)
    (L : FixedChartPlan C) (Q : Problem D S' T) (R : MarkedWindowRefresh P Q) :
    fixedWindowRefreshTarget P x C L Q R := by
  intro hmove
  have hcompact_original (i : ↥(P.first.captureIndices x)) {a : A}
      (ha : a ∈ (C.first.piece i).compactSet) :
      a ∈ (P.first.piece i.val).compactSet ∧ M.into (f a) ∈ D.captureBall x (2 * C.η) := by
    rw [C.first.restricted] at ha
    exact ⟨ha.1.2, ha.2⟩
  have hcurrent (a : A) : D.metric.dist (M.into (f' a)) (M.into (f a)) < L.δ := by
    rw [R.point a]
    exact hmove _
  have hex (i : ↥(P.first.captureIndices x)) :
      ∃ p : Piece D S', p.center = (C.first.piece i).center ∧ p.slot = C.slot ∧
        p.compactSet = (C.first.piece i).compactSet := by
    let p := Q.first.piece (Fin.cast R.geometry.first_count.symm i.val)
    obtain ⟨hK, hc, _⟩ := R.geometry.first_pieces i.val
    have hsub : (C.first.piece i).compactSet ⊆ p.compactSet := by
      change (C.first.piece i).compactSet ⊆ (Q.first.piece _).compactSet
      rw [hK]
      exact fun _ ha => (hcompact_original i ha).1
    have hchart (a : A) (ha : a ∈ (C.first.piece i).compactSet) :
        M.into (f' a) ∈ C.chart.source :=
      L.common_margin _ (hcompact_original i ha).2 _ (hcurrent a)
    obtain ⟨q, hq, hs, hqK⟩ := rechart_compact_piece p C.slot (C.first.piece i).compact hsub hchart
    exact ⟨q, hq.trans (hc.trans (C.first.same_center i).symm), hs, hqK⟩
  choose pieces hcenter hslot hK using hex
  refine ⟨{
    geometry := R.geometry
    first := pieces
    first_compact := hK
    first_center := hcenter
    first_slot := hslot
    covers_first := ?_
    covers_second := ?_
    near_pair := ?_
  }⟩
  · intro a ha hy
    let : MetricSpace M.Space := D.metric
    have ha₀ : a ∈ P.first.window := by rwa [R.geometry.first_window] at ha
    have h₁ : dist (M.into (f a)) (M.into (f' a)) < L.δ := by
      rw [dist_comm]
      exact hcurrent a
    have h₂ : dist (M.into (f' a)) x ≤ C.η := hy
    have hlarge : M.into (f a) ∈ D.captureBall x (2 * C.η) := by
      change dist (M.into (f a)) x ≤ 2 * C.η
      linarith [dist_triangle (M.into (f a)) (M.into (f' a)) x, L.δ_half, C.positive]
    obtain ⟨i, hi, hcap⟩ := C.first.covers a ha₀ hlarge
    refine ⟨i, ?_, ?_⟩
    · rw [(R.geometry.first_pieces i.val).1]
      exact hi
    · rwa [hK]
  · intro b hb hy
    have hb₀ : b ∈ P.second.window := by rwa [R.geometry.second] at hb
    have hlarge : M.into (g b) ∈ D.captureBall x (2 * C.η) := by
      change D.metric.dist (M.into (g b)) x ≤ 2 * C.η
      have h : D.metric.dist (M.into (g b)) x ≤ C.η := hy
      linarith [C.positive]
    obtain ⟨j, _, hj⟩ := C.second.covers b hb₀ hlarge
    exact ⟨j, hj⟩
  · intro a b hy hd
    let : MetricSpace M.Space := D.metric
    let y := M.into (g b)
    let z := M.into (f' a)
    let o := M.into (f a)
    have h₁ : dist y z < L.δ := hd
    have h₂ : dist z o < L.δ := hcurrent a
    have hyη : dist y x < C.η / 2 := L.support_inner (L.middle_outer (L.inner_middle hy))
    have hzy : dist z y = dist y z := dist_comm _ _
    have hoz : dist o z = dist z o := dist_comm _ _
    have hnot : ¬ (a ∉ P.first.window ∨ b ∉ P.second.window) := by
      intro hout
      have hsep : P.buffer ≤ dist o y := P.separated a b hout
      linarith [dist_triangle o z y, L.δ_buffer, P.buffer_pos]
    have ha₀ : a ∈ P.first.window := by
      by_contra h
      exact hnot (Or.inl h)
    have hb₀ : b ∈ P.second.window := by
      by_contra h
      exact hnot (Or.inr h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [R.geometry.first_window]
    · rwa [R.geometry.second]
    · change dist z x ≤ C.η
      linarith [dist_triangle z y x, L.δ_half]
    · change dist y x ≤ C.η
      linarith [C.positive]

end Poincare4D.GPL.Global
