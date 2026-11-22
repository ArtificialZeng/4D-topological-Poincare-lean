import GPLCompactTileStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

theorem original_near_windows (P : Problem D S T) (a : A) (b : B)
    (h : D.metric.dist (M.into (f a)) (M.into (g b)) < P.buffer) :
    a ∈ P.first.window ∧ b ∈ P.second.window := by
  constructor
  · by_contra h'
    exact (not_le_of_gt h) (P.separated a b (Or.inl h'))
  · by_contra h'
    exact (not_le_of_gt h) (P.separated a b (Or.inr h'))

/-- A compact set inside a union of opens can be covered by the interiors of
compact cores attached to those very opens. -/
theorem compact_cores_subcover {ι : Type*} (D : Geometry M) {Y : Set M.Space}
    (hY : IsCompact Y) (O : ι → Set M.Space) (hO : ∀ i, IsOpen (O i))
    (hYO : Y ⊆ ⋃ i, O i) :
    ∃ K : ι → Set M.Space, (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ O i) ∧
      Y ⊆ ⋃ i, interior (K i) := by
  classical
  have hball (y : ↥Y) : ∃ (i : ι) (U V : Set M.Space),
      IsOpen U ∧ y.val ∈ U ∧ IsCompact V ∧ U ⊆ V ∧ V ⊆ O i := by
    obtain ⟨i, hy⟩ := mem_iUnion.mp (hYO y.property)
    let : MetricSpace M.Space := D.metric
    have ho : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (O i) := by
      rw [D.compatible]
      exact hO i
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho y.val hy
    let U : Set M.Space := ball y.val (r / 2)
    let V := D.captureBall y.val (r / 2)
    have hU : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace U :=
      isOpen_ball
    rw [D.compatible] at hU
    refine ⟨i, U, V, hU, mem_ball_self (half_pos hr), D.compact_balls _ _, ball_subset_closedBall, ?_⟩
    intro z hz
    have h : dist z y.val ≤ r / 2 := hz
    exact hsub (mem_ball.mpr (by linarith))
  choose i U V hU hcent hV hUV hVO using hball
  have hcover : Y ⊆ ⋃ y : ↥Y, U y := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hcent _⟩
  obtain ⟨s, hs⟩ := hY.elim_finite_subcover U hU hcover
  let K (j : ι) := ⋃ y : {z : ↥s // i z.val = j}, V y.val.val
  refine ⟨K, fun j => isCompact_iUnion (fun y => hV y.val.val), ?_, ?_⟩
  · intro j z hz
    obtain ⟨y, hy⟩ := mem_iUnion.mp hz
    have hh := hVO y.val.val hy
    rwa [y.property] at hh
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hs hz)
    refine mem_iUnion.mpr ⟨i y, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset ((hU y).mem_nhds hzy)
    intro z' hz'
    exact mem_iUnion.mpr ⟨⟨⟨y, hy⟩, rfl⟩, hUV y hz'⟩

/-- A positive distance gap on the compact window pairs outside an open
set that contains the stationary endpoints of all original incidences. -/
theorem original_open_gap (P : Problem D S T) (V : Set M.Space) (hV : IsOpen V)
    (hcover : ∀ a b, a ∈ P.first.window → b ∈ P.second.window →
      f a = g b → M.into (g b) ∈ V) :
    ∃ δ > 0, δ ≤ P.buffer ∧ ∀ a b,
      D.metric.dist (M.into (f a)) (M.into (g b)) < δ → M.into (g b) ∈ V := by
  let W := P.first.window ×ˢ P.second.window
  let p₁ : A × B → M.Space := fun p => M.into (f p.1)
  let p₂ : A × B → M.Space := fun p => M.into (g p.2)
  have hp₁ : Continuous p₁ := M.into.continuous.comp (f.continuous.comp continuous_fst)
  have hp₂ : Continuous p₂ := M.into.continuous.comp (g.continuous.comp continuous_snd)
  let Bad := W ∩ p₂ ⁻¹' Vᶜ
  have hBad : IsCompact Bad := (P.first.compact.prod P.second.compact).inter_right
    (hV.isClosed_compl.preimage hp₂)
  let d : A × B → ℝ := fun p => D.metric.dist (p₁ p) (p₂ p)
  have hpos (p : A × B) (hp : p ∈ Bad) : 0 < d p := by
    let : MetricSpace M.Space := D.metric
    change 0 < dist (p₁ p) (p₂ p)
    apply dist_pos.mpr
    intro he
    exact hp.2 (hcover p.1 p.2 hp.1.1 hp.1.2 (M.embedding.injective he))
  have hcont : Continuous d := by
    let : MetricSpace M.Space := D.metric
    have h₁ : @Continuous (A × B) M.Space inferInstance
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p₁ := by
      rw [D.compatible]
      exact hp₁
    have h₂ : @Continuous (A × B) M.Space inferInstance
        D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p₂ := by
      rw [D.compatible]
      exact hp₂
    let : TopologicalSpace M.Space := D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact h₁.dist h₂
  have hgap : ∃ q > 0, ∀ p ∈ Bad, q ≤ d p := by
    by_cases h : Bad.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hBad.exists_isMinOn h hcont.continuousOn
      exact ⟨d p, hpos p hp, fun _ h => hmin h⟩
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨q, hq, hbound⟩ := hgap
  refine ⟨min q P.buffer, lt_min hq P.buffer_pos, min_le_right _ _, ?_⟩
  intro a b hab
  by_contra h
  have hW := original_near_windows P a b (hab.trans_le (min_le_right _ _))
  exact (not_le_of_gt (hab.trans_le (min_le_left _ _))) (hbound (a,b) ⟨hW,h⟩)

/-- Shrink the given immutable cover, retaining a positive near-incidence gap. -/
theorem originalIncidenceCores_holds (P : Problem D S T) (K : OriginalIncidenceCover P) :
    originalIncidenceCoresTarget K := by
  let : T2Space M.Space := D.ambient_t2
  let W := P.first.window ×ˢ P.second.window
  let p₁ : A × B → M.Space := fun p => M.into (f p.1)
  let p₂ : A × B → M.Space := fun p => M.into (g p.2)
  have hp₁ : Continuous p₁ := M.into.continuous.comp (f.continuous.comp continuous_fst)
  have hp₂ : Continuous p₂ := M.into.continuous.comp (g.continuous.comp continuous_snd)
  let Y := p₂ '' (W ∩ {p | p₁ p = p₂ p})
  have hY : IsCompact Y := ((P.first.compact.prod P.second.compact).inter_right
    (isClosed_eq hp₁ hp₂)).image hp₂
  let O : Option (Fin K.n) → Set M.Space
    | none => K.preparedOpen
    | some i => (K.plan i).inner
  have hO : ∀ i, IsOpen (O i)
    | none => K.preparedOpen_isOpen
    | some i => (K.plan i).open_inner
  have hcover : Y ⊆ ⋃ i, O i := by
    rintro y ⟨⟨a,b⟩, ⟨_, he⟩, rfl⟩
    have hd : D.metric.dist (M.into (f a)) (M.into (g b)) < K.δ := by
      let : MetricSpace M.Space := D.metric
      change dist (M.into (f a)) (M.into (g b)) < K.δ
      change M.into (f a) = M.into (g b) at he
      rw [he, dist_self]
      exact K.positive
    rcases K.covers_near a b hd with h | ⟨i, hi⟩
    · exact mem_iUnion.mpr ⟨none, h⟩
    · exact mem_iUnion.mpr ⟨some i, hi⟩
  obtain ⟨C, hC, hCO, hCY⟩ := compact_cores_subcover D hY O hO hcover
  let V := ⋃ i, interior (C i)
  have hHit (a : A) (b : B) (ha : a ∈ P.first.window) (hb : b ∈ P.second.window)
      (he : f a = g b) : M.into (g b) ∈ V :=
    hCY ⟨(a,b), ⟨⟨ha,hb⟩, congrArg M.into he⟩, rfl⟩
  obtain ⟨e, he, _, hgap⟩ := original_open_gap P V (isOpen_iUnion (fun _ => isOpen_interior)) hHit
  let δ := min e K.δ
  refine ⟨⟨C none, hC none, (hC none).isClosed, hCO none, fun i => C (some i),
    fun i => hC (some i), fun i => (hC (some i)).isClosed, fun i => hCO (some i),
    δ, lt_min he K.positive, min_le_right _ _, ?_⟩⟩
  intro a b h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hgap a b (h.trans_le (min_le_left _ _)))
  cases i with
  | none => exact Or.inl (interior_subset hi)
  | some i => exact Or.inr ⟨i, interior_subset hi⟩

/-- A small actual cumulative hit lies in one of the closed original cores. -/
theorem OriginalIncidenceCores.localizes_hit
    {P : Problem D S T} {f' : C(A, X)} {S' : ImmersedSurface M f'} {Q : Problem D S' T}
    {K : OriginalIncidenceCover P} (cores : OriginalIncidenceCores K)
    (R : MarkedWindowRefresh P Q) (hmove : ∀ y, D.metric.dist (R.H y) y < cores.δ)
    (a : A) (b : B) (h : f' a = g b) :
    M.into (g b) ∈ cores.protectedCore ∨ ∃ i, M.into (g b) ∈ cores.core i := by
  apply cores.covers_near a b
  let : MetricSpace M.Space := D.metric
  have hy : R.H (M.into (f a)) = M.into (g b) :=
    (R.point a).symm.trans (congrArg M.into h)
  change dist (M.into (f a)) (M.into (g b)) < cores.δ
  rw [dist_comm, ← hy]
  exact hmove _

end Poincare4D.GPL.Global
