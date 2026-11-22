import B2CIsolatedZeroOneDataR3b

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

theorem isolated_zero_one_orbit_roomR3b (I : B2CIsolatedZeroOneWindowR3b S) (x : W U)
    (hP : Tendsto (fun t => I.flow.flow t x) atTop (𝓝 I.p))
    (hQ : Tendsto (fun t => I.flow.flow t x) atBot (𝓝 I.q)) :
    insert I.p (insert I.q (range (fun t => I.flow.flow t x))) ⊆ originalCancellationRoom D := by
  let γ := fun t => I.flow.flow t x
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.val.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.val.smooth
  have hs := I.flow.f_flow_antitone hf x
  have hGamma (t : ℝ) : S.val.f (γ t) ∈ Icc I.a I.b := by
    have hpT : S.val.f I.p ≤ S.val.f (γ t) :=
      le_of_tendsto (S.val.smooth.continuous.continuousAt.tendsto.comp hP)
        ((eventually_ge_atTop t).mono (fun s h => hs h))
    have hqT : S.val.f (γ t) ≤ S.val.f I.q :=
      ge_of_tendsto (S.val.smooth.continuous.continuousAt.tendsto.comp hQ)
        ((eventually_le_atBot t).mono (fun s h => hs h))
    exact ⟨I.window.1.le.trans hpT,hqT.trans I.window.2.2.le⟩
  have hCritRoom (y : W U) (hy : y ∈ Crit S.val) : y ∈ originalCancellationRoom D :=
    ⟨(S.val.critical_interior y hy.1 hy.2).1,
      disjoint_left.mp (critical_disjoint_closed_collarR2 A.toAdmissibleInput S.val) hy⟩
  have hO : IsOpen (originalCancellationRoom D) := isOpen_interior.sdiff isClosed_closure
  obtain ⟨s,hsRoom⟩ := (hP.eventually (hO.mem_nhds (hCritRoom I.p I.pcrit))).exists
  have hActive : Poincare4D.B2S.B2CActiveStripBand A.toPredecessor S.val I.strip :=
    ⟨I.active.a_in,I.active.b_in,I.active.fixed,I.active.defect_in⟩
  have hRoom (t : ℝ) : γ t ∈ originalCancellationRoom D := by
    have hShift : I.flow.flow (t-s) (γ s) = γ t := by
      change I.flow.flow (t-s) (I.flow.flow s x) = I.flow.flow t x
      rw [I.flow.add,add_sub_cancel]
    rw [← hShift]
    exact b2c_flow_preserves_active_room_local A.toPredecessor I.flow hActive
      (I.window.1.trans (I.window.2.1.trans I.window.2.2)) hsRoom (hGamma s)
      (hShift.symm ▸ hGamma t)
  rintro y (rfl | rfl | ⟨t,rfl⟩)
  · exact hCritRoom _ I.pcrit
  · exact hCritRoom _ I.qcrit
  · exact hRoom t

end Poincare4D.B2S.StandaloneR3b
