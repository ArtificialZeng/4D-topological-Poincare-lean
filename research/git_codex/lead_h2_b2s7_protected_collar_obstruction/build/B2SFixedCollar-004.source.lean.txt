import B2SFixedCollarTarget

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
variable {Z : RelTriad U} {D : BoundaryData Z} {S T : MorseState D}

/-- The given compact witness supplies equality of germs on its open complement. -/
theorem changes_germs_off_support (h : Changes S T) :
    ∃ K : Set (W U), InteriorSupport Z D K ∧
      IsOpen Kᶜ ∧ D.N ⊆ Kᶜ ∧ ∀ x ∈ Kᶜ, T.f =ᶠ[𝓝 x] S.f := by
  obtain ⟨K, hK, heq, _⟩ := h
  have hopen : IsOpen Kᶜ := hK.1.isClosed.isOpen_compl
  exact ⟨K, hK, hopen, fun _ hx hk => (hK.2 hk).2 hx,
    fun x hx => eventuallyEq_of_mem (hopen.mem_nhds hx) heq⟩

/-- A separated compact support is sufficient for preservation of the germs on
an open neighborhood of the closed collar. -/
theorem germs_near_closure_of_separated_support {K : Set (W U)} (hK : IsCompact K)
    (hsep : Disjoint K (closure D.N)) (heq : EqOn T.f S.f Kᶜ) :
    ∃ O : Set (W U), IsOpen O ∧ closure D.N ⊆ O ∧ ∀ x ∈ O, T.f =ᶠ[𝓝 x] S.f := by
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  exact ⟨Kᶜ, hopen, fun _ hx hk => Set.disjoint_left.mp hsep hk hx,
    fun x hx => eventuallyEq_of_mem (hopen.mem_nhds hx) heq⟩

omit [T2Space P] in
/-- Smooth heights fixed on the prescribed open collar have identical bundled
derivatives over its closure. This uses continuity of both bundled derivatives
and openness of the original tangent-bundle projection. -/
theorem fixed_tangentMap_on_closure :
    EqOn (tangentMap nativeModel 𝓘(ℝ,ℝ) T.f) (tangentMap nativeModel 𝓘(ℝ,ℝ) S.f)
      (Bundle.TotalSpace.proj ⁻¹' closure D.N) := by
  let π : TangentBundle nativeModel (W U) → W U := Bundle.TotalSpace.proj
  let : T2Space (ModelProd ℝ ℝ) := by
    change T2Space (ℝ × ℝ)
    infer_instance
  let : T2Space (TangentBundle 𝓘(ℝ,ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.t2Space
  have hπ : IsOpenMap π := FiberBundle.isOpenMap_proj _ _
  have hclosed := isClosed_eq (T.smooth.continuous_tangentMap (by simp))
    (S.smooth.continuous_tangentMap (by simp))
  have he : π ⁻¹' D.N ⊆
      {v | tangentMap nativeModel 𝓘(ℝ,ℝ) T.f v = tangentMap nativeModel 𝓘(ℝ,ℝ) S.f v} := by
    rintro ⟨x, v⟩ hx
    have hxN : x ∈ D.N := hx
    have hh := tangentMapWithin_congr (I := nativeModel) (I' := 𝓘(ℝ,ℝ))
      (T.fixed.trans S.fixed.symm) (⟨x, v⟩ : TangentBundle nativeModel (W U)) hxN
    change tangentMap nativeModel 𝓘(ℝ,ℝ) T.f (⟨x, v⟩ : TangentBundle nativeModel (W U)) =
      tangentMap nativeModel 𝓘(ℝ,ℝ) S.f ⟨x, v⟩
    simpa only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen D.open_N hxN] using hh
  exact (hπ.preimage_closure_subset_closure_preimage).trans (closure_minimal he hclosed)

omit [T2Space P] in
/-- Critical-point membership cannot change on the closure of the collar. -/
theorem crit_iff_on_closure {x : W U} (hx : x ∈ closure D.N) :
    x ∈ Crit T ↔ x ∈ Crit S := by
  have hEq : (mfderiv nativeModel 𝓘(ℝ,ℝ) T.f x : TangentSpace nativeModel x →L[ℝ] ℝ) =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x : TangentSpace nativeModel x →L[ℝ] ℝ) := by
    ext v
    have hp := (fixed_tangentMap_on_closure (S := S) (T := T))
      (show (⟨x, v⟩ : TangentBundle nativeModel (W U)) ∈
        Bundle.TotalSpace.proj ⁻¹' closure D.N from hx)
    exact congrArg (fun y : TangentBundle 𝓘(ℝ,ℝ) ℝ => (y.2 : ℝ)) hp
  change (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x) ↔
    (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.f x)
  unfold IsCriticalPointAt
  rw [hEq]

omit [T2Space P] in
/-- The points where critical membership changes are compact and separated from
the closed collar, even for transitions supplied with a larger support witness. -/
theorem critical_changes_compact_separated :
    IsCompact ((Crit T \ Crit S) ∪ (Crit S \ Crit T)) ∧
      Disjoint ((Crit T \ Crit S) ∪ (Crit S \ Crit T)) (closure D.N) := by
  have hf : ((Crit T \ Crit S) ∪ (Crit S \ Crit T)).Finite :=
    (T.critical.subset sdiff_subset).union (S.critical.subset sdiff_subset)
  refine ⟨hf.isCompact, Set.disjoint_left.mpr ?_⟩
  intro x hx hN
  rcases hx with ⟨ht, hs⟩ | ⟨hs, ht⟩
  · exact hs ((crit_iff_on_closure (S := S) (T := T) hN).mp ht)
  · exact ht ((crit_iff_on_closure (S := S) (T := T) hN).mpr hs)

omit [T2Space P] in
/-- Endpoint contact with the closed collar rules out the literal output at
this original pair. -/
theorem no_pairRemoval_of_closure (C : NativePair S)
    (h : C.p ∈ closure D.N ∨ C.q ∈ closure D.N) : ¬ PairRemoval C := by
  rintro ⟨T, _, hcrit, _⟩
  rcases h with hp | hq
  · have ht := (crit_iff_on_closure (S := S) (T := T) hp).mpr C.pcrit
    rw [hcrit] at ht
    exact ht.2 (by simp)
  · have ht := (crit_iff_on_closure (S := S) (T := T) hq).mpr C.qcrit
    rw [hcrit] at ht
    exact ht.2 (by simp)

omit [T2Space P] in
theorem fixedCollarObstruction_holds : FixedCollarObstruction D :=
  fun _ C _ => no_pairRemoval_of_closure C

omit [T2Space P] in
theorem not_b2s7_of_protected_crossing (C : NativePair S) (X : OneCrossing C)
    (h : C.p ∈ closure D.N ∨ C.q ∈ closure D.N) : ¬ B2S7 D :=
  fun hB => no_pairRemoval_of_closure C h (hB S C X)

/-- A supplied compact set in the original physical interior, away from the
closed collar, has a relatively compact open neighborhood there. -/
theorem cancellationRoom_of_compact {K : Set (W U)} (hK : IsCompact K)
    (hinside : K ⊆ interior Z.carrier \ closure D.N)
    (hphysical : ∀ x ∈ K, nativeModel.IsInteriorPoint x) :
    CancellationRoom D K := by
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have hphys : IsOpen {x : W U | nativeModel.IsInteriorPoint x} :=
    nativeModel.isOpen_interior (n := ∞) (by simp)
  have hopen : IsOpen ((interior Z.carrier \ closure D.N) ∩
      {x : W U | nativeModel.IsInteriorPoint x}) :=
    (isOpen_interior.sdiff isClosed_closure).inter hphys
  obtain ⟨O, hO, hKO, hsub, hcompact⟩ :=
    exists_open_between_and_isCompact_closure hK hopen
      (fun x hx => ⟨hinside hx, hphysical x hx⟩)
  exact ⟨O, hO, hKO, hcompact, hsub⟩

end Poincare4D.B2S
