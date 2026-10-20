import ActualCompactEndCollar
import ActualOriginalNeatTube
import ActualFilledRegularTailIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualCompactMiddleAvoidance
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube WholeNeatTubeCompactControl
open ActualClosedTailCompactRegion ActualFilledRegularTailIdentity RetainedClosedComponents

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The closed sup-norm ball in the normal fibre `Fin 3 → ℝ`, i.e. the literal
closed ball occurring in `ClosedArcTubeDomain`. -/
abbrev closedBall_sup3 (c : Fin 3 → ℝ) (r : ℝ) : Set (Fin 3 → ℝ) :=
  Metric.closedBall c r

/-- Inclusion of the middle interval `Icc δ (1-δ)` into the unit interval,
preserving the real coordinate.  This is the literal `t`-inclusion of the
compact middle block. -/
def inclusion_t_to_Icc01 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (t : Icc δ (1 - δ)) : Icc (0 : ℝ) 1 :=
  ⟨t.1, ⟨le_trans hδ0.le t.2.1,
    le_trans t.2.2 (by linarith [hδ1])⟩⟩

/-- The middle-interval inclusion is continuous in the real coordinate. -/
@[fun_prop] theorem continuous_inclusion_t_to_Icc01 {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Continuous (inclusion_t_to_Icc01 hδ0 hδ1) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- **Middle avoidance from actual compactness.**  For a continuous whole map
`F` whose time-zero face is outside the literal original-stage retained set,
compactness of the parameter block produces one strictly positive, strictly
sub-unit time `e` so that the whole block is still outside the retained set.
The openness of the retained complement is the actual original-stage identity
`retained = (interior filledHull)ᶜ`, not a new smooth/closure hypothesis. -/
private theorem exists_scaled_time_avoiding_retained
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} (R : OriginalRealization U) (m : ℕ)
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : K × unitInterval → CappedCylinder (U : Set P))
    (hF : Continuous F)
    (hzero : ∀ z : K, F (z, 0) ∉ retainedSet R m) :
    ∃ e : unitInterval, 0 < (e : ℝ) ∧ (e : ℝ) < 1 ∧
      ∀ q : K × unitInterval, F (q.1, scaledTime e q.2) ∉ retainedSet R m := by
  classical
  let O : Set (CappedCylinder (U : Set P)) := (retainedSet R m)ᶜ
  have hO : IsOpen O := by
    dsimp only [O]
    rw [original_retained_eq_compl_interior_filledHull R m, compl_compl]
    exact isOpen_interior
  obtain ⟨e, he0, he1, heO⟩ :=
    exists_uniform_time_in_open F hF O hO (fun z => by
      simpa only [O, mem_compl_iff] using hzero z)
  exact ⟨e, he0, he1, fun q => by
    simpa only [O, mem_compl_iff] using heO q⟩

/-- **Bottom physical end.**  For the actual compact bottom collar attached to
the same original realization `R` and the same original regular level `m`,
there is one positive reduced time `e` (with `0 < e < 1`) such that the whole
compact middle block `Icc δ (1-δ) × closedBall_sup3 0 N.radius`, at every
`t`, every normal parameter `v`, and every `s ∈ [0,1]`, lands strictly outside
the literal retained set of `R` at level `m`.

No raw-height negativity and no desired avoidance certificate is assumed: the
deleted region is detected at the actual instant-push retained compact region.
At time zero this uses `C.zero` together with the actual field
`N.interior_outside`; the positive `δ` puts the whole block in the open
`t`-interval. -/
theorem exists_positive_scaled_time_avoiding_retained_bottom
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} (R : OriginalRealization U) (m : ℕ)
    {D : Set P} {p q : P} (T : RegularArcTube D p q)
    (N : NeatTube T R.bottom_function (R.inputs.level m)
      {x : P | bottom (U : Set P) x ∈ retainedSet R m})
    (C : BottomCompactCollar R N.map)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ e : unitInterval, 0 < (e : ℝ) ∧ (e : ℝ) < 1 ∧
      ∀ (t : Icc δ (1 - δ))
        (v : closedBall_sup3 (0 : Fin 3 → ℝ) N.radius) (s : unitInterval),
        C.map ((inclusion_t_to_Icc01 hδ0 hδ1 t, v), scaledTime e s) ∉
          retainedSet R m := by
  classical
  let i : Icc δ (1 - δ) × closedBall_sup3 (0 : Fin 3 → ℝ) N.radius →
      ClosedArcTubeDomain N.radius :=
    fun z => (inclusion_t_to_Icc01 hδ0 hδ1 z.1, z.2)
  have hi : Continuous i := by
    dsimp only [i]
    fun_prop
  let F : (Icc δ (1 - δ) × closedBall_sup3 (0 : Fin 3 → ℝ) N.radius) ×
      unitInterval → CappedCylinder (U : Set P) :=
    fun q => C.map (i q.1, q.2)
  have hF : Continuous F := by
    dsimp only [F]
    exact C.continuous.comp ((hi.comp continuous_fst).prodMk continuous_snd)
  have hzero : ∀ z : Icc δ (1 - δ) × closedBall_sup3 (0 : Fin 3 → ℝ) N.radius,
      F (z, 0) ∉ retainedSet R m := by
    intro z
    have h0 : 0 < ((i z).1 : ℝ) := lt_of_lt_of_le hδ0 z.1.2.1
    have h1 : ((i z).1 : ℝ) < 1 := lt_of_le_of_lt z.1.2.2 (by linarith)
    have hout : N.map (i z) ∉
        {x : P | bottom (U : Set P) x ∈ retainedSet R m} := by
      simpa only [ActualOriginalNeatTube.NeatTube.map] using
        N.interior_outside (i z) h0 h1
    have hface : F (z, 0) = bottom (U : Set P) (N.map (i z)) := by
      dsimp only [F]
      exact C.zero (i z)
    rw [hface]
    exact hout
  haveI : CompactSpace (Icc δ (1 - δ)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : CompactSpace (closedBall_sup3 (0 : Fin 3 → ℝ) N.radius) :=
    isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall _ _)
  obtain ⟨e, he0, he1, he⟩ := exists_scaled_time_avoiding_retained R m F hF hzero
  refine ⟨e, he0, he1, ?_⟩
  intro t v s
  simpa only [F, i] using he ((t, v), s)

/-- **Top physical end.**  The SAME statement at the actual top end, where the
whole tube and the compact collar live over the open `U` itself (so
`N.map : ClosedArcTubeDomain N.radius → U` and the collar consumed is
`TopCompactCollar R N.map`).  Time zero is `C.zero` followed by the actual
field `N.interior_outside`, using the top preimage of the retained set. -/
theorem exists_positive_scaled_time_avoiding_retained_top
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} (R : OriginalRealization U) (m : ℕ)
    {D : Set U} {p q : U} (T : RegularArcTube D p q)
    (N : NeatTube T R.top_function (R.inputs.level m)
      {x : U | top (U : Set P) x ∈ retainedSet R m})
    (C : TopCompactCollar R N.map)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ e : unitInterval, 0 < (e : ℝ) ∧ (e : ℝ) < 1 ∧
      ∀ (t : Icc δ (1 - δ))
        (v : closedBall_sup3 (0 : Fin 3 → ℝ) N.radius) (s : unitInterval),
        C.map ((inclusion_t_to_Icc01 hδ0 hδ1 t, v), scaledTime e s) ∉
          retainedSet R m := by
  classical
  let i : Icc δ (1 - δ) × closedBall_sup3 (0 : Fin 3 → ℝ) N.radius →
      ClosedArcTubeDomain N.radius :=
    fun z => (inclusion_t_to_Icc01 hδ0 hδ1 z.1, z.2)
  have hi : Continuous i := by
    dsimp only [i]
    fun_prop
  let F : (Icc δ (1 - δ) × closedBall_sup3 (0 : Fin 3 → ℝ) N.radius) ×
      unitInterval → CappedCylinder (U : Set P) :=
    fun q => C.map (i q.1, q.2)
  have hF : Continuous F := by
    dsimp only [F]
    exact C.continuous.comp ((hi.comp continuous_fst).prodMk continuous_snd)
  have hzero : ∀ z : Icc δ (1 - δ) × closedBall_sup3 (0 : Fin 3 → ℝ) N.radius,
      F (z, 0) ∉ retainedSet R m := by
    intro z
    have h0 : 0 < ((i z).1 : ℝ) := lt_of_lt_of_le hδ0 z.1.2.1
    have h1 : ((i z).1 : ℝ) < 1 := lt_of_le_of_lt z.1.2.2 (by linarith)
    have hout : N.map (i z) ∉ {x : U | top (U : Set P) x ∈ retainedSet R m} := by
      simpa only [ActualOriginalNeatTube.NeatTube.map] using
        N.interior_outside (i z) h0 h1
    have hface : F (z, 0) = top (U : Set P) (N.map (i z)) := by
      dsimp only [F]
      exact C.zero (i z)
    rw [hface]
    exact hout
  haveI : CompactSpace (Icc δ (1 - δ)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : CompactSpace (closedBall_sup3 (0 : Fin 3 → ℝ) N.radius) :=
    isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall _ _)
  obtain ⟨e, he0, he1, he⟩ := exists_scaled_time_avoiding_retained R m F hF hzero
  refine ⟨e, he0, he1, ?_⟩
  intro t v s
  simpa only [F, i] using he ((t, v), s)

end Poincare4D.ActualCompactMiddleAvoidance
