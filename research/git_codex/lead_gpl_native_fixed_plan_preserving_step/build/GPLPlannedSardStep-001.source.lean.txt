import GPLPlannedSardFamily
import GPLPlannedTileTransfer

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' f'' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {S'' : ImmersedSurface M f''}
  {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {U : Problem D S'' T}
  {x : M.Space} {C : CommonCapture P x}

private theorem stored_chart_modulus {Z : Type*} (m : MetricSpace Z)
    (τ : TopologicalSpace Z) (hm : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = τ)
    (e : @OpenPartialHomeomorph Z E τ inferInstance) {K : Set E}
    (hK : IsCompact K) (ht : K ⊆ e.target) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ w ∈ K, dist z w < δ →
      m.dist (e.symm z) (e.symm w) < d := by
  subst τ
  let : MetricSpace Z := m
  exact chart_inverse_modulus e hK ht hd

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

/-- Original state for the predetermined induction. -/
def CumulativeWindowState.initial (P : Problem D S T) : CumulativeWindowState P P where
  mark := {
    geometry := ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    H := Homeomorph.refl M.Space
    lift := Homeomorph.refl X
    literal := by ext a; rfl
    marking := fun _ => rfl
  }
  support := ∅
  compact := isCompact_empty
  allowed := empty_subset _
  fixed := fun _ _ => ⟨rfl, rfl⟩

/-- Preserve all earlier supports and the original source and window data
under literal composition of the marked ambient and native maps. -/
def CumulativeWindowState.append (R : CumulativeWindowState P Q)
    (J : MarkedWindowRefresh Q U) (K : Set M.Space) (hK : IsCompact K)
    (hallow : K ⊆ Q.region \ Q.fixedSet)
    (hfix : ∀ y ∉ K, J.H y = y ∧ J.H.symm y = y) :
    CumulativeWindowState P U where
  mark := R.mark.trans J
  support := R.support ∪ K
  compact := R.compact.union hK
  allowed := by
    intro y hy
    rcases hy with hy | hy
    · exact R.allowed hy
    · have h := hallow hy
      rwa [R.mark.geometry.region, R.mark.geometry.fixed] at h
  fixed := by
    intro y hy
    have h₀ := R.fixed y (fun h => hy (Or.inl h))
    have h₁ := hfix y (fun h => hy (Or.inr h))
    change J.H (R.mark.H y) = y ∧ R.mark.H.symm (J.H.symm y) = y
    rw [h₀.1, h₁.1, h₁.2, h₀.2]
    exact ⟨rfl, rfl⟩

/-- The cumulative displacement budget is the previous numerical bound plus
the strict budget of this actual composed movement. -/
theorem marked_append_small (R : MarkedWindowRefresh P Q) (J : MarkedWindowRefresh Q U)
    {b τ : ℝ} (hbefore : ∀ y, D.metric.dist (R.H y) y ≤ b)
    (hnew : ∀ y, D.metric.dist (J.H y) y < τ) :
    ∀ y, D.metric.dist ((R.trans J).H y) y < b + τ := by
  let : MetricSpace M.Space := D.metric
  intro y
  change dist (J.H (R.H y)) y < b + τ
  have h₁ : dist (J.H (R.H y)) (R.H y) < τ := hnew (R.H y)
  have h₂ : dist (R.H y) y ≤ b := hbefore y
  linarith [dist_triangle (J.H (R.H y)) (R.H y) y]

/-- A strict all-point estimate gives a uniform numerical budget because the
actual cumulative map is fixed outside its compact support. -/
theorem CumulativeWindowState.uniform_budget (R : CumulativeWindowState P Q)
    {δ : ℝ} (hδ : 0 < δ) (hmove : ∀ y, D.metric.dist (R.mark.H y) y < δ) :
    ∃ b, 0 ≤ b ∧ b < δ ∧ ∀ y, D.metric.dist (R.mark.H y) y ≤ b := by
  let : MetricSpace M.Space := D.metric
  have hK : @IsCompact M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace R.support := by
    rw [D.compatible]
    exact R.compact
  have hH : @Continuous M.Space M.Space
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace R.mark.H := by
    rw [D.compatible]
    exact R.mark.H.continuous
  let : TopologicalSpace M.Space := D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hc : Continuous (fun y : M.Space => dist (R.mark.H y) y) := hH.dist continuous_id
  by_cases hnon : R.support.Nonempty
  · obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hnon hc.continuousOn
    refine ⟨dist (R.mark.H y) y, dist_nonneg, hmove y, ?_⟩
    intro z
    by_cases hz : z ∈ R.support
    · exact hmax hz
    · change dist (R.mark.H z) z ≤ _
      rw [(R.fixed z hz).1, dist_self]
      exact dist_nonneg
  · refine ⟨0, le_rfl, hδ, ?_⟩
    intro z
    have hz : z ∉ R.support := fun hz => hnon ⟨z, hz⟩
    change dist (R.mark.H z) z ≤ 0
    rw [(R.fixed z hz).1, dist_self]

/-- Execute one actual step in the prescribed original chart. Old tiles
control the shared-vector choice before applying Sard. -/
theorem plannedSardStep_holds (P : Problem D S T) (x : M.Space) (C : CommonCapture P x)
    (L : FixedChartPlan C) (Q : Problem D S' T) (R : CumulativeWindowState P Q)
    {n : ℕ} (I : Fin n → PreparedTile S' T D) (b ε : ℝ) :
    plannedSardStepTarget P x C L Q R I b ε := by
  intro hb hbδ hbefore hε
  obtain ⟨F⟩ := fixedWindowRefresh_holds P x C L Q R.mark
    (fun y => (hbefore y).trans_lt hbδ)
  let G := plannedSardSeed L Q R.mark.geometry
  obtain ⟨δ, hδ, hstable⟩ := finite_prepared_tiles_c1 I G.variation
  obtain ⟨γ, hγ, hmargin⟩ := firstChartMargin_holds Q
  let τ := min ε (min ((L.δ - b) / 2) (min γ (Q.buffer / 2)))
  have hτ : 0 < τ :=
    lt_min hε (lt_min (by linarith) (lt_min hγ (half_pos Q.buffer_pos)))
  have hτε : τ ≤ ε := min_le_left _ _
  have hτgap : τ ≤ (L.δ - b) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτmargin : τ ≤ min γ (Q.buffer / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hτδ : τ ≤ L.δ := by linarith [L.δ_pos]
  have hbudget : b + τ ≤ L.δ := by linarith
  let e := C.chart
  let K := closedBall (e x) (4 * L.r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨μ, hμ, hmod⟩ := stored_chart_modulus D.metric M.topology D.compatible e hK L.target hτ
  obtain ⟨v, hv, hSard⟩ := F.exists_shared_sard G.ρ G.cutoff.1 (lt_min hδ (lt_min hμ hε))
  have hvδ := hv.trans_le (min_le_left _ _)
  have hvμ := (hv.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hvε := (hv.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hpres := hstable v hvδ
  let B := G.pasted v
  let k := G.lift v 1
  have hvEq := G.vector_eq v hpres.1
  have hdist (t : ℝ) (z : E) :
      dist (G.localMove v t z) z ≤ ‖v‖ ∧ dist ((G.localMove v t).symm z) z ≤ ‖v‖ := by
    simpa only [hvEq] using G.local_small v t z
  have hform (z : E) : G.localMove v 1 z = z + G.ρ z • v := by
    rw [G.formula, hvEq, Real.smoothTransition.one_of_one_le le_rfl, one_smul]
  have hsmall := pasted_metric_small B hτ hmod (fun t z => (hdist t z).1.trans_lt hvμ)
  have hallow : L.outer ⊆ Q.region \ Q.fixedSet := by
    rw [R.mark.geometry.region, R.mark.geometry.fixed]
    exact L.outer_region
  obtain ⟨J, hJ⟩ := transport_immersion M S' B.H B.smooth B.smooth_inverse 1 k
    (G.marking v 1) (B.regular 1)
  obtain ⟨V⟩ := supportedProblemRefresh_holds Q J B.H L.outer γ hJ L.compact_outer hallow
    (B.fixed 1) (G.marking v 1) B.smooth hmargin
    (fun y => (hsmall 1 y).1.trans_le hτmargin)
  let next := MarkedWindowRefresh.ofRefreshed V (B.H 1) (G.marking v 1)
  let cum := R.append next L.outer L.compact_outer hallow (B.fixed 1)
  have hcum : ∀ y, D.metric.dist (cum.mark.H y) y < b + τ :=
    marked_append_small R.mark next hbefore (fun y => (hsmall 1 y).1)
  have hcumInv (y : M.Space) : D.metric.dist (cum.mark.H.symm y) y < b + τ := by
    let : MetricSpace M.Space := D.metric
    change dist (cum.mark.H.symm y) y < b + τ
    rw [dist_comm]
    simpa only [Homeomorph.apply_symm_apply] using hcum (cum.mark.H.symm y)
  have hlift : G.variation.lift v = k := G.lift_terminal v
  choose tiles hpair hsecond hcenter hslot hcompact using fun i =>
    (I i).refresh_after_marked J hJ B.H B.smooth (G.marking v 1)
      G.variation v hlift (hpres.2 i)
  refine ⟨{
    capture := F
    family := G
    stabilityRadius := δ
    stabilityPositive := hδ
    stability := hstable
    v := v
    vector_small := hvδ
    sard := hSard
    stepBudget := τ
    step_pos := hτ
    step_requested := hτε
    cumulative_budget := hbudget
    small := hsmall
    chart_small := B.chart_small D C.slot (fun t z => (hdist t z).1.trans_lt hvε)
    chart_small_inverse := B.symm.chart_small D C.slot (fun t z => (hdist t z).2.trans_lt hvε)
    immersion := J
    refreshed := V
    cumulative := cum
    exact_update := rfl
    support_union := rfl
    cumulative_small := hcum
    cumulative_inverse_small := hcumInv
    tiles := tiles
    tiles_same := fun i => ⟨hpair i, hsecond i, hcenter i, hslot i, hcompact i⟩
    native_inner := ?_
  }⟩
  intro a b hab hy
  have hd : D.metric.dist (M.into (moved k f' a)) (M.into (f' a)) < L.δ := by
    change D.metric.dist (M.into (k (f' a))) (M.into (f' a)) < L.δ
    rw [G.marking v 1]
    exact (hsmall 1 _).1.trans_le hτδ
  obtain ⟨i, j, ha, hb, _, htr, hF, hG⟩ :=
    F.active_after_lift G.cutoff hSard B hform k (G.marking v 1) a b hab hy hd
  let p := F.first i
  let q := C.second.piece j
  have hp : Differentiable ℝ p.extension := p.smooth_extension.differentiable (by simp)
  have hρ : Differentiable ℝ (G.ρ ∘ p.extension) := (G.cutoff.1.comp p.smooth_extension).differentiable (by simp)
  exact native_transverse_of_common_germs J hJ p q a b ha hb (D.atlas.anchor C.slot)
    hab hy.1 _ _ (movedSheet_differentiable hp hρ v _)
    (q.smooth_extension.differentiable (by simp) _) hF hG htr

theorem plannedSardStep_from_strict (L : FixedChartPlan C) (R : CumulativeWindowState P Q)
    {n : ℕ} (I : Fin n → PreparedTile S' T D) {ε : ℝ} (hε : 0 < ε)
    (hmove : ∀ y, D.metric.dist (R.mark.H y) y < L.δ) :
    ∃ b, 0 ≤ b ∧ b < L.δ ∧ Nonempty (PlannedSardStep L R I b ε) := by
  obtain ⟨b, hb, hbδ, hbefore⟩ := R.uniform_budget L.δ_pos hmove
  exact ⟨b, hb, hbδ, plannedSardStep_holds P x C L Q R I b ε hb hbδ hbefore hε⟩

end Poincare4D.GPL.Global
