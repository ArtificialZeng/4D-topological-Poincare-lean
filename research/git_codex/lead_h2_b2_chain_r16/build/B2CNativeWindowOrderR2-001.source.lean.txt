import B2CRebuildState

noncomputable section
set_option autoImplicit false
open Set Function Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open CountableMorseSupplier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {D : BoundaryData Z}

omit [T2Space P] in
/-- An old normalized Morse chart already puts its critical center in
the native physical interior. -/
theorem state_critical_native_interior (S : MorseState D) {p : W U} (hp : p ∈ Crit S) :
    nativeModel.IsInteriorPoint p := by
  let d := S.chart p hp.1 hp.2
  let r := d.χ.restrOpen (ball (0 : E5) d.R') isOpen_ball
  let e : PartialDiffeomorph 𝓘(ℝ,E5) fiveModel E5 (W U) ∞ := {
    toPartialEquiv := r.toPartialEquiv
    open_source := r.open_source
    open_target := r.open_target
    contMDiffOn_toFun := d.hχ.mono (fun _ h => h.2)
    contMDiffOn_invFun := d.hχsymm.mono (fun x hx =>
      ⟨d.χ.symm x,hx.2,d.χ.right_inv hx.1⟩) }
  have hz : (0 : E5) ∈ e.source := ⟨d.hball d.zero_mem_ball,d.zero_mem_ball⟩
  have h5 : fiveModel.IsInteriorPoint (e 0) :=
    ((e.isLocalDiffeomorphAt _ _ _ hz).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  have he : e 0 = p := d.hχ0
  exact (((modelChange U).isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).mpr (he ▸ h5)

/-- The native theorem performs the adjacent swap whenever the actual
working window is admitted. The original data give sigma compactness
and physical interior of every critical center. -/
theorem adjacent_swap_in_admissible_window (hA : AdmissibleInput Z D)
    {S : MorseState D} (hS : InjOn S.f (Crit S)) {p q : W U}
    (hinv : (p,q) ∈ B2CInversions S)
    (hadj : ∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q))
    (Wn : B2CNativeOrderWindow S p q) :
    ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S ∧
      (∀ x ∈ Crit T, Index T x = Index S x) ∧ InjOn T.f (Crit T) ∧
      T.f q < T.f p ∧
      (∀ x ∈ Crit S, ∀ y ∈ Crit S, (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
        (T.f x < T.f y ↔ S.f x < S.f y)) := by
  let : SigmaCompactSpace (W U) :=
    ActualGlobalSpatialFamilyField.sigmaCompactSpace_of_compact_sublevels Wn.original.sublevels
  obtain ⟨M,hK⟩ := exists_native_height_move_with_physical hS hinv hadj Wn
  have hCrit (x : W U) (hx : x ∈ Crit S) : nativeModel.IsInteriorPoint x :=
    (ActualRelativeIndexOrdering.original_critical_interior Wn.original x hx.2).2
  obtain ⟨T,hST,he⟩ := rebuild_native_move_state hA M hK hCrit
  have hc : Crit T = Crit S := by
    ext x
    change (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x) ↔
      (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.f x)
    rw [he, M.crit]
  refine ⟨T,hST,hc,?_,?_,?_,?_⟩
  · intro x hx
    change morseIndex nativeModel T.f x = Index S x
    rw [he]
    exact M.index x (hc ▸ hx)
  · rw [he,hc]
    exact M.injective
  · rw [he]; exact M.swapped
  · rw [he]; exact M.other_comparisons

/-- On admissible inputs the native height and field steps are discharged.
The remaining two statements supply tied-height separation and geometry. -/
theorem b2s2_of_admissible_native_windows (hA : AdmissibleInput Z D)
    (split : B2CSplitCriticalHeights D) (win : B2CNativeWindowSupply D) : B2S2 D := by
  apply b2s2_of_split_and_adjacent D split
  intro S hS p q hinv hadj
  obtain ⟨Wn⟩ := win S hS p q hinv hadj
  exact adjacent_swap_in_admissible_window hA hS hinv hadj Wn

end Poincare4D.B2S
