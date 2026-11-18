import B2SSweptClearanceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

omit [T2Space P] in
theorem originalFlow_joint_continuous (C : NativePair S) :
    Continuous (fun z : ℝ × W U => C.flow.flow z.1 z.2) :=
  C.flow.native_smooth.continuous

omit [T2Space P] in
theorem originalSweep_mono {L : ℝ} {B B' : Set (W U)} (h : B ⊆ B') :
    originalSweep C L B ⊆ originalSweep C L B' :=
  image_mono (prod_mono_right h)

omit [T2Space P] in
theorem originalSweep_compact (C : NativePair S) (L : ℝ) {B : Set (W U)} (hB : IsCompact B) :
    IsCompact (originalSweep C L B) :=
  (isCompact_Icc.prod hB).image (originalFlow_joint_continuous C)

omit [T2Space P] in
theorem subset_originalSweep {L : ℝ} (hL : 0 ≤ L) (B : Set (W U)) :
    B ⊆ originalSweep C L B := by
  intro x hx
  exact ⟨(0, x), ⟨⟨neg_nonpos.mpr hL, hL⟩, hx⟩, C.flow.initial x⟩

omit [T2Space P] in
/-- The exact original orbit closure is preserved by the actual time maps.
Surjectivity on that closure follows from the negative time map. -/
theorem crossing_flow_image_closure (X : OneCrossing C) (t : ℝ) :
    C.flow.flow t '' closure (range X.gamma) = closure (range X.gamma) := by
  have hmaps (s : ℝ) : C.flow.flow s '' range X.gamma ⊆ range X.gamma := by
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨s + r, X.orbit s r⟩
  have hclosed (s : ℝ) : C.flow.flow s '' closure (range X.gamma) ⊆ closure (range X.gamma) :=
    (image_closure_subset_closure_image (C.flow.continuous_flow s)).trans (closure_mono (hmaps s))
  apply Subset.antisymm (hclosed t)
  intro x hx
  exact ⟨C.flow.flow (-t) x, hclosed (-t) (mem_image_of_mem _ hx), C.flow.flow_flow_neg x t⟩

theorem crossing_flow_fixed_endpoints (C : NativePair S) (t : ℝ) :
    C.flow.flow t C.p = C.p ∧ C.flow.flow t C.q = C.q :=
  ⟨C.flow.flow_crit (by simp) t, C.flow.flow_crit (by simp) t⟩

/-- The whole closed orbit is physically interior. The Morse normal charts
give interior endpoints, and the original flow preserves the physical ends. -/
theorem crossing_closure_physical_interior (X : OneCrossing C) :
    ∀ x ∈ closure (range X.gamma), nativeModel.IsInteriorPoint x := by
  have hp : C.p ∈ ({C.p,C.q} : Finset (W U)) := by simp
  have hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  have hpI := NormalChartInterior.morseNormalChart_ball_interior (C.strip.chart C.p hp)
    (C.strip.chart C.p hp).p_mem_image_ball
  have hqI := NormalChartInterior.morseNormalChart_ball_interior (C.strip.chart C.q hq)
    (C.strip.chart C.q hq).p_mem_image_ball
  have hopen : IsOpen {x : W U | nativeModel.IsInteriorPoint x} :=
    nativeModel.isOpen_interior (n := ∞) (by simp)
  obtain ⟨u, hu⟩ := (X.lower_limit.eventually (hopen.mem_nhds hpI)).exists
  rw [crossing_closure_range X]
  rintro x (⟨t, rfl⟩ | h)
  · have he := X.orbit (t - u) u
    rw [sub_add_cancel] at he
    rw [he]
    exact (C.flow.flow_interior_iff (X.gamma u) (t - u)).mpr hu
  · rcases (show x = C.p ∨ x = C.q by simpa only [mem_insert_iff, mem_singleton_iff] using h) with he | he
    · exact he ▸ hpI
    · exact he ▸ hqI

/-- All points in one relatively compact open neighborhood stay in the exact
good room under every original time map over the whole compact interval. -/
theorem exists_originalSweptRoom (X : OneCrossing C) {L : ℝ} (hL : 0 ≤ L)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (OriginalSweptRoom X L) := by
  let A := closure (range X.gamma)
  let I := Icc (-L) L
  let G := originalCancellationRoom D ∩ {x : W U | nativeModel.IsInteriorPoint x}
  let Φ := fun z : ℝ × W U => C.flow.flow z.1 z.2
  have hG : IsOpen G := (isOpen_interior.sdiff isClosed_closure).inter
    (nativeModel.isOpen_interior (n := ∞) (by simp))
  have hpre : IsOpen (Φ ⁻¹' G) := hG.preimage (originalFlow_joint_continuous C)
  have hprod : I ×ˢ A ⊆ Φ ⁻¹' G := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    have hy : C.flow.flow t x ∈ A := by
      change C.flow.flow t x ∈ closure (range X.gamma)
      rw [← crossing_flow_image_closure X t]
      exact mem_image_of_mem _ hx
    exact ⟨hclear hy, crossing_closure_physical_interior X _ hy⟩
  obtain ⟨V, M, _, hM, hIV, hAM, hVM⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact I) (crossing_closure_compact X) hpre hprod
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨O, hO, hAO, hclM, hcomp⟩ :=
    exists_open_between_and_isCompact_closure (crossing_closure_compact X) hM hAM
  have hsweep : originalSweep C L (closure O) ⊆ G := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact hVM ⟨hIV ht, hclM hx⟩
  exact ⟨⟨hL, O, hO, hAO, hcomp, fun _ hx => (hsweep hx).1, fun _ hx => (hsweep hx).2⟩⟩

omit [T2Space P] in
/-- The returned support is the image of the actual compact time product. -/
theorem originalSweptRoom_support_compact {X : OneCrossing C} {L : ℝ} (R : OriginalSweptRoom X L) :
    IsCompact (originalSweep C L (closure R.O)) :=
  originalSweep_compact C L R.compact_closure

omit [T2Space P] in
theorem originalSweptRoom_closure_in {X : OneCrossing C} {L : ℝ} (R : OriginalSweptRoom X L) :
    closure R.O ⊆ originalCancellationRoom D :=
  (subset_originalSweep R.L_nonneg _).trans R.sweep_in

/-- Full-orbit clearance is necessary and sufficient for the stated geometric
room, since time zero is part of the sweep. -/
theorem originalSweptRoom_iff_clearance (X : OneCrossing C) {L : ℝ} (hL : 0 ≤ L) :
    Nonempty (OriginalSweptRoom X L) ↔ closure (range X.gamma) ⊆ originalCancellationRoom D := by
  constructor
  · rintro ⟨R⟩
    exact R.orbit_in.trans (subset_closure.trans (originalSweptRoom_closure_in R))
  · exact exists_originalSweptRoom X hL

theorem exists_stripWidth_sweptRoom (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    Nonempty (OriginalSweptRoom X (C.b - C.a)) :=
  exists_originalSweptRoom X
    (sub_nonneg.mpr ((C.window.2.1.trans C.window.2.2.1).trans C.window.2.2.2.1).le) hclear

omit [T2Space P] in
/-- The integrated obstruction gives the endpoint restriction for any literal
original pair removal. The finite room additionally controls the whole orbit. -/
theorem pairRemoval_endpoints_clear (h : PairRemoval C) :
    Disjoint ({C.p,C.q} : Set (W U)) (closure D.N) := by
  apply Set.disjoint_left.mpr
  intro x hx hxN
  rcases (show x = C.p ∨ x = C.q by simpa only [mem_insert_iff, mem_singleton_iff] using hx) with hp | hq
  · exact no_pairRemoval_of_closure C (Or.inl (hp ▸ hxN)) h
  · exact no_pairRemoval_of_closure C (Or.inr (hq ▸ hxN)) h

end Poincare4D.B2S
