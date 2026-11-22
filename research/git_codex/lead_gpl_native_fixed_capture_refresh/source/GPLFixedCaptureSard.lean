import GPLFixedWindowRefresh

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {x : M.Space} {C : CommonCapture P x}
  {L : FixedChartPlan C}

/-- The one-shared-vector selection operates on the immutable indices with
their actual current extensions. -/
def FixedWindowCapture.SardReady (F : FixedWindowCapture L Q) (ρ : E → ℝ) (v : E) : Prop :=
  ∀ (i : ↥(P.first.captureIndices x)) (j : ↥(P.second.captureIndices x)) z w,
    0 < ρ ((F.first i).extension z) →
    movedSheet (F.first i).extension (ρ ∘ (F.first i).extension) v z =
      (C.second.piece j).extension w →
    SheetTransverse (movedSheet (F.first i).extension (ρ ∘ (F.first i).extension) v)
      (C.second.piece j).extension z w

theorem FixedWindowCapture.exists_shared_sard (F : FixedWindowCapture L Q) (ρ : E → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ F.SardReady ρ v :=
  exists_small_shared_cutoff
    (fun i => (F.first i).extension) (fun j => (C.second.piece j).extension) ρ
    (fun i => (F.first i).smooth_extension) (fun j => (C.second.piece j).smooth_extension) hρ hε

private theorem piece_read_at {A : Type*} [TopologicalSpace A] {f : C(A, X)}
    {S : ImmersedSurface M f} (p : Piece D S) (a : A) (ha : a ∈ p.compactSet) :
    p.extension (S.source.chart p.center a) =
      (M.charts.chart (D.atlas.anchor p.slot)) (M.into (f a)) := by
  let u := S.source.chart p.center
  have h := p.coordinates (p.parameter_cover ⟨a, ha, rfl⟩)
  change p.extension (u a) =
      (M.charts.chart (D.atlas.anchor p.slot)) (M.into (f (u.symm (u a)))) at h
  rwa [u.left_inv (p.in_source ha)] at h

/-- In the fixed neighborhood every actual current or proposed new hit is
captured, irrespective of incidence at the original centre. -/
theorem FixedWindowCapture.covers_near (F : FixedWindowCapture L Q) (a : A) (b : B)
    (hy : M.into (g b) ∈ L.inner)
    (hd : D.metric.dist (M.into (g b)) (M.into (f' a)) < L.δ) :
    a ∈ Q.first.window ∧ b ∈ Q.second.window ∧
    ∃ (i : ↥(P.first.captureIndices x)) (j : ↥(P.second.captureIndices x)),
      a ∈ (F.first i).compactSet ∧ b ∈ (C.second.piece j).compactSet := by
  obtain ⟨ha, hb, hoa, hob⟩ := F.near_pair a b hy hd
  obtain ⟨i, _, hi⟩ := F.covers_first a ha hoa
  obtain ⟨j, hj⟩ := F.covers_second b hb hob
  exact ⟨ha, hb, i, j, hi, hj⟩

/-- Consume the actual fixed-chart cutoff formula at a true new incidence.
The result is rank and both literal coordinate germs on the original indices. -/
theorem FixedWindowCapture.active_after_lift (F : FixedWindowCapture L Q)
    {ρ : E → ℝ} (hρ : Cutoff ρ (closedBall (C.chart x) (2 * L.r))
      (ball (C.chart x) (4 * L.r))) {v : E} (hsard : F.SardReady ρ v)
    {h : ℝ → E ≃ₜ E}
    (B₀ : PastedFamily M (D.atlas.anchor C.slot) (closedBall (C.chart x) (4 * L.r)) h)
    (hformula : ∀ z, h 1 z = z + ρ z • v)
    (k : X ≃ₜ X) (hmark : ∀ y, M.into (k y) = B₀.H 1 (M.into y))
    (a : A) (b : B) (hab : moved k f' a = g b) (hy : M.into (g b) ∈ L.inner)
    (hd : D.metric.dist (M.into (moved k f' a)) (M.into (f' a)) < L.δ) :
    ∃ (i : ↥(P.first.captureIndices x)) (j : ↥(P.second.captureIndices x)),
      let p := F.first i
      let q := C.second.piece j
      let u := S'.source.chart p.center
      let w := T.source.chart q.center
      let A₀ := movedSheet p.extension (ρ ∘ p.extension) v
      a ∈ p.compactSet ∧ b ∈ q.compactSet ∧
      ρ (p.extension (u a)) = 1 ∧ SheetTransverse A₀ q.extension (u a) (w b) ∧
      A₀ =ᶠ[nhds (u a)] C.chart ∘ M.into ∘ moved k f' ∘ u.symm ∧
      q.extension =ᶠ[nhds (w b)] C.chart ∘ M.into ∘ g ∘ w.symm := by
  rw [hab] at hd
  obtain ⟨_, _, i, j, ha, hb⟩ := F.covers_near a b hy hd
  let p := F.first i
  let q := C.second.piece j
  let u := S'.source.chart p.center
  let w := T.source.chart q.center
  let e := C.chart
  have hread (y : X) (hY : M.into y ∈ e.source) :
      e (M.into (k y)) = h 1 (e (M.into y)) := by
    have htarget := (invariant_of_fixed_compl (h 1) B₀.target_support (B₀.local_fixed 1)
      (e (M.into y))).mp (e.map_source hY)
    rw [hmark]
    change (M.charts.chart (D.atlas.anchor C.slot)) (B₀.H 1 (M.into y)) =
      h 1 ((M.charts.chart (D.atlas.anchor C.slot)) (M.into y))
    rw [B₀.marking 1 _ hY]
    exact e.right_inv htarget
  have hmid := L.near_middle hy hd
  obtain ⟨z, hz, hzold⟩ := hmid
  have ht : z ∈ e.target := L.target (closedBall_subset_closedBall (by linarith [L.positive]) hz)
  have hold : M.into (f' a) ∈ e.source := hzold ▸ e.map_target ht
  have hzo : e (M.into (f' a)) = z := by rw [← hzold, e.right_inv ht]
  have hF : p.extension (u a) = e (M.into (f' a)) := by
    have he := piece_read_at p a ha
    change p.extension (u a) = (M.charts.chart (D.atlas.anchor p.slot)) (M.into (f' a)) at he
    rwa [show p.slot = C.slot from F.first_slot i] at he
  have hG : q.extension (w b) = e (M.into (g b)) := by
    have he := piece_read_at q b hb
    change q.extension (w b) = (M.charts.chart (D.atlas.anchor q.slot)) (M.into (g b)) at he
    rwa [show q.slot = C.slot from C.second.common_slot j] at he
  have hone : ρ (p.extension (u a)) = 1 := by
    rw [hF, hzo]
    exact hρ.2.2.2.1 hz
  have hh : e (M.into (g b)) = h 1 (e (M.into (f' a))) := by
    rw [← hab]
    exact hread (f' a) hold
  have hinc : movedSheet p.extension (ρ ∘ p.extension) v (u a) = q.extension (w b) := by
    rw [hG, hh, hformula]
    change p.extension (u a) + ρ (p.extension (u a)) • v = _
    rw [hF]
  refine ⟨i, j, ha, hb, hone, hsard i j (u a) (w b) (by rw [hone]; exact zero_lt_one) hinc,
    ?_, ?_⟩
  · have hp := p.parameter_cover ⟨a, ha, rfl⟩
    filter_upwards [p.open_parameter.mem_nhds hp] with z hz
    let y := f' (u.symm z)
    have ho : M.into y ∈ e.source := by
      have hi := p.image_in_chart z hz
      change M.into y ∈ (M.charts.chart (D.atlas.anchor p.slot)).source at hi
      rwa [show p.slot = C.slot from F.first_slot i] at hi
    have he : p.extension z = e (M.into y) := by
      have hi := p.coordinates hz
      change p.extension z = (M.charts.chart (D.atlas.anchor p.slot)) (M.into y) at hi
      rwa [show p.slot = C.slot from F.first_slot i] at hi
    change p.extension z + ρ (p.extension z) • v = e (M.into (k y))
    rw [he, hread y ho, hformula]
  · have hq := q.parameter_cover ⟨b, hb, rfl⟩
    filter_upwards [q.open_parameter.mem_nhds hq] with z hz
    have he := q.coordinates hz
    change q.extension z = (M.charts.chart (D.atlas.anchor q.slot))
      (M.into (g (w.symm z))) at he
    change q.extension z = e (M.into (g (w.symm z)))
    rwa [show q.slot = C.slot from C.second.common_slot j] at he

end Poincare4D.GPL.Global
