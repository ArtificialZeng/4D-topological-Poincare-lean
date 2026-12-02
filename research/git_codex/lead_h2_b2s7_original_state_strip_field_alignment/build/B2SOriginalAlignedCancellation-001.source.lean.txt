import B2SOriginalCalibratedStateSplice
import B2SOriginalTransitDescent

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeRelativeCancelTransit

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C}
  {hp : C.p ∈ ({C.p,C.q} : Finset (W U))} {hq : C.q ∈ ({C.p,C.q} : Finset (W U))}
  {c : SourceData fiveModel S.f C.a C.b}

/-- Only this compact part of the bad sweep can alter the height. The two
actual transit collars already have the original height. -/
def originalCalibrationCore (k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq)
    (c : SourceData fiveModel S.f C.a C.b) : Set (W U) :=
  originalSweep C (C.b - C.a) (NativeCancelInteriorBadSet.badSet k) ∩
    S.f ⁻¹' Icc (C.a + c.η₀ / 2) (C.b - c.η₀ / 2)

structure OriginalAlignedCancellation (R : OriginalSweptRoom X (C.b - C.a))
    (k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq) (tr : Transit c) where
  state : MorseState D
  K : Set (W U)
  support : InteriorSupport Z D K
  in_sweep : K ⊆ originalSweep C (C.b - C.a) (closure R.O)
  physically_interior : ∀ x ∈ K, nativeModel.IsInteriorPoint x
  height : state.f = calibrated tr
  crit : Crit state = Crit S \ {C.p,C.q}
  index : ∀ x ∈ Crit state, Index state x = Index S x
  exterior_germs : ∀ x ∉ K, state.f =ᶠ[𝓝 x] S.f ∧ ∀ᶠ y in 𝓝 x, state.V y = S.V y
  transit_germ : ∀ x ∈ originalCalibrationCore k c, ∀ᶠ y in 𝓝 x, state.V y = k.field y

namespace OriginalAlignedCancellation

variable {R : OriginalSweptRoom X (C.b - C.a)}
  {k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq} {tr : Transit c}
  (J : OriginalAlignedCancellation R k tr)

theorem changes : Changes S J.state :=
  ⟨J.K,J.support,fun _ hx => ((J.exterior_germs _ hx).1).eq_of_nhds,
    fun x hx => ((J.exterior_germs x hx).2).self_of_nhds⟩

theorem protected_collar {x : W U} (hx : x ∈ closure D.N) :
    J.state.f =ᶠ[𝓝 x] S.f ∧ ∀ᶠ y in 𝓝 x, J.state.V y = S.V y :=
  J.exterior_germs x (fun hK => (R.sweep_in (J.in_sweep hK)).2 hx)

end OriginalAlignedCancellation

/-- Assemble the original cancellation state from the actual calibrated
transit. The only chart clearance is the separation of the compact inner
core from the old normalized charts at the surviving critical points. -/
theorem exists_originalAlignedCancellation
    {k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq} {tr : Transit c}
    {R : OriginalSweptRoom X (C.b - C.a)}
    (H : OriginalSweptCalibration R k tr) (hbad : NativeCancelInteriorBadSet.badSet k ⊆ R.O)
    (hfield : tr.cancellationField = k.field)
    (hfoot : Disjoint (originalCalibrationCore k c)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q}))) :
    Nonempty (OriginalAlignedCancellation R k tr) := by
  let E := originalCalibrationCore k c
  let T := originalSweep C (C.b - C.a) (closure R.O)
  let F := originalStateChartFootprint S (Crit S \ {C.p,C.q})
  let O := (interior T ∩ S.f ⁻¹' Ioo C.a C.b) \ F
  obtain ⟨K,hK,_,hKS,_,_,hLoc,_,_⟩ := H
  have hEc : IsCompact E := by
    rw [hK] at hKS
    exact hKS.1.inter_right (isClosed_Icc.preimage S.smooth.continuous)
  have hf : EqOn (calibrated tr) S.f Eᶜ := by
    intro x hx
    by_cases hh : x ∈ K
    · have hs : x ∈ originalSweep C (C.b - C.a) (NativeCancelInteriorBadSet.badSet k) := hK ▸ hh
      by_cases hlow : C.a + c.η₀ / 2 ≤ S.f x
      · have hhigh : C.b - c.η₀ / 2 < S.f x := lt_of_not_ge
          (fun hu => hx ⟨hs,⟨hlow,hu⟩⟩)
        exact original_calibrated_eq_of_high tr hhigh.le
      · exact original_calibrated_eq_of_low tr (le_of_not_ge hlow)
    · exact hLoc hh
  have hO : IsOpen O :=
    (isOpen_interior.inter (isOpen_Ioo.preimage S.smooth.continuous)).sdiff
      (originalStateChartFootprint_compact S _).isClosed
  have hE : E ⊆ O := by
    have hU : originalSweep C (C.b - C.a) R.O ⊆ interior T :=
      interior_maximal (originalSweep_mono subset_closure) (originalSweep_open C _ R.open_O)
    intro x hx
    have hl : C.a + c.η₀ / 2 ≤ S.f x := hx.2.1
    have hu : S.f x ≤ C.b - c.η₀ / 2 := hx.2.2
    have hm : S.f x ∈ Ioo C.a C.b := ⟨by linarith [c.η₀_pos], by linarith [c.η₀_pos]⟩
    exact ⟨⟨hU (originalSweep_mono hbad hx.1),hm⟩,
      fun hF => Set.disjoint_left.mp hfoot hx hF⟩
  have hOT : O ⊆ T := fun _ hx => interior_subset hx.1.1
  have hsafe : O ⊆ originalCancellationRoom D := hOT.trans R.sweep_in
  obtain ⟨J⟩ := exists_originalFieldSplice hEc hO hE
  have hcrit : originalHeightCrit (Z := Z) (calibrated tr) = Crit S \ {C.p,C.q} :=
    original_calibrated_critical_set tr X
  have hsurv : originalHeightCrit (Z := Z) (calibrated tr) ⊆ Crit S := by
    rw [hcrit]
    exact sdiff_subset
  have hJ : Disjoint J.changeSupport (originalStateChartFootprint S (originalHeightCrit (Z := Z) (calibrated tr))) := by
    rw [hcrit]
    exact Set.disjoint_left.mpr fun _ hx => (J.support_in hx).2
  have hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (calibrated tr) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := nativeModel) fiveCoordinates).mp (calibrated_contMDiff tr)
  have hdesc : ∀ x ∈ O, dfV fiveModel (calibrated tr) k.field x < 0 := by
    intro x hx
    rw [← hfield]
    exact original_calibrated_transit_negative tr hx.1.2
  let S' := originalCalibratedStateSplice J hEc.isClosed hf hsafe hg
    (original_calibrated_range tr) k.contMDiff_field hdesc hsurv hJ
  have hKT : J.changeSupport ⊆ T := J.support_in.trans hOT
  have hagree (x : W U) (hx : x ∉ J.changeSupport) : calibrated tr =ᶠ[𝓝 x] S.f :=
    eventuallyEq_of_mem (hEc.isClosed.isOpen_compl.mem_nhds
      (fun hh => hx (J.core_in_support hh))) hf
  have hp (x : W U) (hx : x ∈ Crit S') : x ∉ J.changeSupport :=
    originalHeight_survivor_notMem_splice J hsurv hJ hx
  have hi (x : W U) (hx : x ∈ Crit S') : Index S' x = Index S x :=
    MonotoneShift.morseIndex_congr_nhds (I := nativeModel) (hagree x (hp x hx))
  exact ⟨{
    state := S', K := J.changeSupport
    support := J.relative_support hsafe, in_sweep := hKT
    physically_interior := fun x hx => R.sweep_interior x (hKT hx)
    height := rfl, crit := hcrit, index := hi
    exterior_germs := fun x hx => ⟨hagree x hx,J.outer_germ S.V k.field hx⟩
    transit_germ := fun _ hx => J.inner_germ S.V k.field hx }⟩

/-- The literal state, modification, deletion, and index conclusions of the
original B2S7 consumer for this supplied transit and chart clearance. -/
theorem changes_of_originalSweptCalibration_spliced
    {k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq} {tr : Transit c}
    {R : OriginalSweptRoom X (C.b - C.a)}
    (H : OriginalSweptCalibration R k tr) (hbad : NativeCancelInteriorBadSet.badSet k ⊆ R.O)
    (hfield : tr.cancellationField = k.field)
    (hfoot : Disjoint (originalCalibrationCore k c)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q}))) :
    ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S \ {C.p,C.q} ∧
      (∀ x ∈ Crit T, Index T x = Index S x) ∧ T.f = calibrated tr := by
  obtain ⟨J⟩ := exists_originalAlignedCancellation H hbad hfield hfoot
  exact ⟨J.state,J.changes,J.crit,J.index,J.height⟩

/-- Apply the accepted localization theorem for the very same transit and
parameters, then build the original state with its supported field. -/
theorem original_state_of_chosen_swept_transit
    {k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq} {tr : Transit c}
    (R : OriginalSweptRoom X (C.b - C.a))
    (hbad : NativeCancelInteriorBadSet.badSet k ⊆ R.O)
    (hfield : tr.cancellationField = k.field)
    (hfoot : Disjoint (originalCalibrationCore k c)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q}))) :
    Nonempty (OriginalAlignedCancellation R k tr) :=
  exists_originalAlignedCancellation (sweptCalibration_of_badSet_subset k tr hfield R hbad)
    hbad hfield hfoot

end Poincare4D.B2S
