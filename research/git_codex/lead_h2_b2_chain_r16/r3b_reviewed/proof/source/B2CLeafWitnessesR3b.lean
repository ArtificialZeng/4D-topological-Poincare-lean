import B2CProductCancellationR3b
import B2CIntrinsicFlowRoomR3b
import B2CProductBandCounterexamplesR3
import B2SLiteralLocalBirth
import B2S5LiteralAssembly

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W productCapR2) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W productCapR2)
  infer_instance

theorem product_b2s1R3b_witness : B2S1R3b compactProductInputR3b :=
  ⟨productBandedSeedR3 (1/8) le_rfl (by norm_num)⟩

/-- Ordering is exercised on an actual state with an adjacent inversion
from two distinct births, as well as on the regular seed. -/
theorem product_ordering_exercisedR3b :
    ∃ S T : AdmissibleState compactProductInputR3b,
      (B2CInversions S.val).Nonempty ∧ ¬ Ordered S.val ∧
      Changes S.val T.val ∧ Ordered T.val ∧ Crit T.val = Crit S.val := by
  obtain ⟨S,hInj,p,q,hInv,hAdj⟩ := product_admissible_inversion_at_standard_bandR3
  obtain ⟨T,hChange,hOrdered,hCrit,_⟩ := product_b2s2R3b_holds S
  have hNot : ¬ Ordered S.val := by
    intro h
    exact (not_lt_of_gt hInv.2.2.1) (h q hInv.2.1 p hInv.1 hInv.2.2.2)
  exact ⟨S,T,⟨(p,q),hInv⟩,hNot,hChange,hOrdered,hCrit⟩

theorem product_intrinsic_inversion_flowR3b :
    ∃ (S : AdmissibleState compactProductInputR3b) (p q : W productCapR2)
      (J : B2CIntrinsicPairWindowR3b S p q) (G : B2CIntrinsicChartBackgroundR3b J)
      (E : B2CIntrinsicStripR3b G),
      (p,q) ∈ B2CInversions S.val ∧ Nonempty (B2CIntrinsicFlowR3b E) := by
  let : CompactSpace (W productCapR2) := ⟨productTriadR2.compact⟩
  obtain ⟨S,hInj,p,q,hInv,hAdj⟩ := product_admissible_inversion_at_standard_bandR3
  obtain ⟨J⟩ := exists_intrinsic_inversion_windowR3b (A := compactProductInputR3b) S hInj hInv hAdj
  have hPhys (x : W productCapR2) (hx : x ∈ J.carrierBand) :
      nativeModel.IsInteriorPoint x := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ nativeModel.boundary (W productCapR2)
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
    intro hb
    have hxN : x ∈ closure productBoundaryR2.N := subset_closure (productBoundaryR2.faces_in hb)
    exact (show x ∈ (∅ : Set (W productCapR2)) from J.protected_active_side hx hxN).elim
  obtain ⟨G⟩ := exists_intrinsic_chart_backgroundR3b J (intrinsicPhysicalEnds_of_interiorR3b J hPhys)
  obtain ⟨E⟩ := exists_intrinsic_stripR3b G
  exact ⟨S,p,q,J,G,E,hInv,exists_intrinsic_flowR3b E⟩

theorem local_birth_b2s4_exercisedR3b :
    Nonempty (LocalBirth (ball (0 : E5) 1)) :=
  literal_b2s4 (ball (0 : E5) 1) isOpen_ball (mem_ball_self zero_lt_one)

private def flatDiskInclusion : ℂ →L[ℝ] E4 :=
  (ContinuousLinearMap.id ℝ ℂ).prod 0

/-- The standard circle has a genuine smooth embedded disk in the
frozen disk interface, including its boundary immersion test. -/
def flatDiskInputR3b : DiskInput E4 where
  F := flatDiskInclusion
  smooth := flatDiskInclusion.contDiff.contMDiff
  boundary_embedding :=
    (isEmbedding_prodMkLeft (0 : ℂ)).comp IsEmbedding.subtypeVal
  boundary_immersion := by
    intro z _ v _ hv
    rw [mfderiv_eq_fderiv,flatDiskInclusion.hasFDerivAt.fderiv] at hv
    exact congrArg Prod.fst hv
  A := ∅
  closed := isClosed_empty
  V := univ
  open_V := isOpen_univ
  track_in := subset_univ _
  boundary_avoids := disjoint_empty _
  curve_cover := ⟨fun _ _ => 0,fun _ => contMDiff_const,by simp⟩

theorem disk_and_ambient_b2s5_exercisedR3b :
    ∃ R : RadialDisk flatDiskInputR3b, Nonempty (AmbientCircle flatDiskInputR3b) := by
  obtain ⟨R⟩ := b2s5_holds.1 E4 flatDiskInputR3b
  exact ⟨R,b2s5_holds.2 E4 flatDiskInputR3b R⟩

end Poincare4D.B2S.StandaloneR3b
