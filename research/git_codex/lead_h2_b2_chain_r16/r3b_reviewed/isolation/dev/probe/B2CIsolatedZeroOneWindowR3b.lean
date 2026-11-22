import B2CZeroOneOrbitRoomR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {S : AdmissibleState A}

/-- The two-arm witness selects a compact orbit tube in the room.
The frozen cancellation input and all its native section data follow. -/
theorem native_crossing_of_isolated_zero_one (I : B2CIsolatedZeroOneWindowR3b S) :
    ∃ C : NativePair S.val, C.p = I.p ∧ C.q = I.q ∧ Index S.val C.p = 0 ∧
      B2CActiveStripBand A S.val C.strip ∧ Nonempty (OneCrossing C) := by
  let hp : I.p ∈ ({I.p,I.q} : Finset (W U)) := by simp
  let hq : I.q ∈ ({I.p,I.q} : Finset (W U)) := by simp
  have hne : I.p ≠ I.q := fun h => (ne_of_lt I.window.2.1) (congrArg S.val.f h)
  obtain ⟨hp₀,hq₁,i,hIn,hOut⟩ := I.good
  let x := (I.strip.chart I.q hq).χ
    (NativeBridgeArmGeometry.armPt (I.strip.chart I.q hq) hq₁ I.ε i)
  let γ := fun t => I.flow.flow t x
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.val.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.val.smooth
  have hP : Tendsto γ atTop (𝓝 I.p) := indexZeroBasin_limitR3b I.flow hp hp₀ hIn
  have hQ : Tendsto γ atBot (𝓝 I.q) :=
    indexOne_arm_backward_limitR3b I.flow hf hq hq₁ I.ε_pos I.ε_model i
  have hCont : Continuous γ := (I.flow.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  let K := insert I.p (insert I.q (range γ))
  have hK : IsCompact K := compact_orbit_with_limitsR3b hCont hP hQ
  let C := I.nativePairWithTube K hK (isolated_zero_one_orbit_roomR3b I x hP hQ)
  have hc : Nonempty (OneCrossing C) := by
    letI : DecidableEq (W U) := Classical.decEq _
    apply oneCrossing_of_native_zero_one_good_pairR3b (C := C)
      I.ε_pos I.p_index I.ε_model I.good I.critical_exact
    intro y hyP hyQ z hz
    obtain ⟨t,rfl⟩ := hz
    obtain ⟨v,hv⟩ := zero_one_good_pair_unique_orbitR3b I.flow hf hp hq hne hp₀ hq₁
      I.ε_pos I.ε_model i hOut hyP hyQ
    change I.flow.flow t y ∈ K
    rw [hv,I.flow.add]
    exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self (v+t)))
  exact ⟨C,rfl,rfl,I.p_index,I.active,hc⟩

/-- The precise remaining supported selection. The compact tube and
its section geometry are outputs of the checked adapter. -/
def B2CSupportedZeroOneIsolationR3b (A : AdmissibleInputR3 D) : Prop :=
  Pi1Data Z → ∀ S : AdmissibleState A, Ordered S.val → 0 < countIndex S.val 0 →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Ordered T.val ∧
      (∀ k, countIndex T.val k = countIndex S.val k) ∧ Nonempty (B2CIsolatedZeroOneWindowR3b T)

theorem prepared_zero_one_of_supported_isolationR3b (supply : B2CSupportedZeroOneIsolationR3b A) :
    B2CPreparedZeroOneCrossingSupplyR3b A := by
  intro pi S ord pos
  obtain ⟨T,hT,ordT,counts,⟨I⟩⟩ := supply pi S ord pos
  obtain ⟨C,_,_,hp,H,X⟩ := native_crossing_of_isolated_zero_one I
  exact ⟨T,hT,ordT,counts,C,hp,H,X⟩

theorem b2s3R3b_of_supported_isolation (supply : B2CSupportedZeroOneIsolationR3b A) : B2S3R3b A :=
  b2s3R3b_of_prepared_zero_one_crossings (prepared_zero_one_of_supported_isolationR3b supply)

end Poincare4D.B2S.StandaloneR3b
