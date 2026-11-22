import B2CSanityR2

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {D : BoundaryData Z}

theorem state_base_mfderiv_on_closed_collar (S : MorseState D) {x : W U} (hx : x ∈ closure D.N) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) S.f x = mfderiv nativeModel 𝓘(ℝ,ℝ) D.base x := by
  let π : TangentBundle nativeModel (W U) → W U := Bundle.TotalSpace.proj
  let : T2Space (ModelProd ℝ ℝ) := by
    change T2Space (ℝ × ℝ)
    infer_instance
  let : T2Space (TangentBundle 𝓘(ℝ,ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.t2Space
  have hπ : IsOpenMap π := FiberBundle.isOpenMap_proj _ _
  have hclosed := isClosed_eq (S.smooth.continuous_tangentMap (by simp))
    (D.smooth.continuous_tangentMap (by simp))
  have he : π ⁻¹' D.N ⊆
      {v | tangentMap nativeModel 𝓘(ℝ,ℝ) S.f v = tangentMap nativeModel 𝓘(ℝ,ℝ) D.base v} := by
    rintro ⟨y,v⟩ hy
    have hyN : y ∈ D.N := hy
    have hh := tangentMapWithin_congr (I := nativeModel) (I' := 𝓘(ℝ,ℝ))
      S.fixed (⟨y,v⟩ : TangentBundle nativeModel (W U)) hyN
    change tangentMap nativeModel 𝓘(ℝ,ℝ) S.f (⟨y,v⟩ : TangentBundle nativeModel (W U)) =
      tangentMap nativeModel 𝓘(ℝ,ℝ) D.base ⟨y,v⟩
    simpa only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen D.open_N hyN] using hh
  have hall := (hπ.preimage_closure_subset_closure_preimage).trans (closure_minimal he hclosed)
  ext v
  exact congrArg (fun q : TangentBundle 𝓘(ℝ,ℝ) ℝ => (q.2 : ℝ))
    (hall (show (⟨x,v⟩ : TangentBundle nativeModel (W U)) ∈ π ⁻¹' closure D.N from hx))

/-- Admissibility makes every actual critical point clear of the closed collar.
The local cancellation signature also remains applicable to other collars. -/
theorem critical_disjoint_closed_collarR2 (hA : AdmissibleInput Z D) (S : MorseState D) :
    Disjoint (Crit S) (closure D.N) := by
  apply disjoint_left.mpr
  intro x hx hxN
  have hc := hx.2
  unfold IsCriticalPointAt at hc
  have hb := state_base_mfderiv_on_closed_collar S hxN
  rw [hc] at hb
  have hrate := hA.closed_collar_descent x ⟨hxN,hx.1⟩
  have he : toFiveField (toNativeField D.Vref) = D.Vref :=
    funext (toFiveField_toNativeField D.Vref)
  rw [← he, toFiveField_rate D.base D.smooth, ← hb] at hrate
  exact (lt_irrefl 0) hrate

/-- An admissible consumer only has to check the orbit and old-defect clearance.
The surviving-center input follows from its closed regular collar. -/
theorem crossingClearance_of_admissibleR2 (hA : AdmissibleInput Z D)
    {S : MorseState D} {C : NativePair S} (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D)
    (hOld : originalSweep C (C.b - C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D) :
    B2CCrossingClearance D X :=
  ⟨hclear,hOld,(critical_disjoint_closed_collarR2 hA S).mono_left sdiff_subset⟩

end Poincare4D.B2S
