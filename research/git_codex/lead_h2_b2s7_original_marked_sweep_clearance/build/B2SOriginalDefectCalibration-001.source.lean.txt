import B2SOriginalStripUnitDefect

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeCancelDynamicsTools

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField
variable (A : OriginalSupportedAscentField C K O L)

def actualCalibrationDefect : Set (W U) := A.changeSupport ∪ originalStripUnitDefect C

def defectCalibrationSweep : Set (W U) :=
  originalSweep C (C.b-C.a) A.actualCalibrationDefect

theorem defectCalibrationSweep_eq_union :
    A.defectCalibrationSweep = originalSweep C (C.b-C.a) A.changeSupport ∪
      originalSweep C (C.b-C.a) (originalStripUnitDefect C) :=
  originalSweep_union C _ _ _

section
variable [T2Space P]

theorem defectCalibrationSweep_compact : IsCompact A.defectCalibrationSweep :=
  originalSweep_compact C _ (A.relative_support.1.union (originalStripUnitDefect_compact C))

theorem defectCalibrationSweep_subset : A.defectCalibrationSweep ⊆ A.calibrationSweep :=
  originalSweep_mono (union_subset_union (Subset.rfl) (originalStripUnitDefect_subset_balls C))

omit [T2Space P] in
theorem changeSupport_subset_defectCalibrationSweep : A.changeSupport ⊆ A.defectCalibrationSweep := by
  have h := C.window.2.1.trans (C.window.2.2.1.trans C.window.2.2.2.1)
  exact subset_union_left.trans (subset_originalSweep (sub_nonneg.2 h.le) A.actualCalibrationDefect)

variable {c : SourceData fiveModel S.f C.a C.b} (T : Transit c)

/-- Follow the same actual field through signed times using the precise
defect support. The original balls and original flow are kept. -/
theorem cancellationFlow_eq_old_off_defectCalibrationSweep (hfield : T.cancellationField = A.field)
    {x : W U} (hx : x ∉ A.defectCalibrationSweep) {t : ℝ}
    (ht : t ∈ Icc (-(C.b-C.a)) (C.b-C.a)) :
    T.cancellationFlow t x = C.flow.flow t x ∧ T.cancellationFlow t x ∉ A.actualCalibrationDefect := by
  let V := (A.changeSupport)ᶜ
  have hV : IsOpen V := A.relative_support.1.isClosed.isOpen_compl
  have hagree : ∀ y ∈ V, C.strip.V y = T.cancellationField y := by
    intro y hy
    rw [hfield]
    exact (A.agreement y hy).symm
  have hav (s : ℝ) (hs : s ∈ Icc (-(C.b-C.a)) (C.b-C.a)) :
      C.flow.flow s x ∉ A.actualCalibrationDefect := fun h =>
    hx (mem_originalSweep_iff.mpr ⟨s,hs,h⟩)
  have hold (s : ℝ) (hs : s ∈ Icc (-(C.b-C.a)) (C.b-C.a)) : C.flow.flow s x ∈ V :=
    fun h => hav s hs (Or.inl h)
  have hzero : C.flow.flow 0 x = T.cancellationFlow 0 x :=
    (C.flow.initial x).trans (T.cancellationFlow_zero x).symm
  have hsm := C.strip.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hL : 0 ≤ C.b-C.a := sub_nonneg.2 c.lt.le
  have he : T.cancellationFlow t x = C.flow.flow t x := by
    by_cases hs : 0 ≤ t
    · exact integralCurve_eq_on_Icc_of_agree hsm hV hagree (C.flow.integral x)
        (T.isMIntegralCurve_cancellationFlow x) hzero
        (fun s hs => hold s ⟨(neg_nonpos.mpr hL).trans hs.1,hs.2.le⟩) t ⟨hs,ht.2⟩
    · exact integralCurve_eq_on_Icc_neg_of_agree hsm hV hagree (C.flow.integral x)
        (T.isMIntegralCurve_cancellationFlow x) hzero
        (fun s hs => hold s ⟨hs.1.le,hs.2.trans hL⟩) t ⟨ht.1,le_of_not_ge hs⟩
  exact ⟨he,he.symm ▸ hav t ht⟩

theorem chosen_times_off_defectCalibrationSweep (hfield : T.cancellationField = A.field)
    {x : W U} (hx : x ∉ A.defectCalibrationSweep) :
    T.τ₀ x = S.f x - C.a ∧ T.τ₁ x = C.b - S.f x := by
  by_cases hstrip : S.f x ∈ Icc C.a C.b
  · have hu (y : W U) (hys : S.f y ∈ Icc C.a C.b) (hy : y ∉ A.actualCalibrationDefect) :
        dfV fiveModel S.f T.cancellationField y = -1 := by
      rw [hfield]
      simp only [dfV,A.agreement y (fun h => hy (Or.inl h))]
      exact originalStripUnitDefect_unit C hys (fun h => hy (Or.inr h))
    exact NativeAvoidingTransit.chosen_times_of_finite_avoidance T A.actualCalibrationDefect hu hstrip
      (fun _ ht => (A.cancellationFlow_eq_old_off_defectCalibrationSweep T hfield hx ht).2)
  · simp only [Transit.τ₀,Transit.τ₁,dite_eq_right hstrip,and_self]

theorem calibrated_eq_old_off_defectCalibrationSweep (hfield : T.cancellationField = A.field) :
    EqOn (NativeRelativeCancelTransit.calibrated T) S.f A.defectCalibrationSweepᶜ := by
  intro x hx
  by_cases hstrip : S.f x ∈ Ioo C.a C.b
  · obtain ⟨h₀,h₁⟩ := A.chosen_times_off_defectCalibrationSweep T hfield hx
    exact NativeRelativeCancelTransit.calibrated_eq_of_times T hstrip h₀ h₁
  · exact NativeRelativeCancelTransit.calibrated_of_notMem T hstrip

/-- The existing transit really preserves the original height and
original strip-field germs at both physical ends. This uses the old
native flow's invariance and actual interiors of the original charts. -/
theorem calibrated_germs_on_physical_ends (hfield : T.cancellationField = A.field)
    (hA : ∀ x ∈ A.changeSupport, nativeModel.IsInteriorPoint x)
    {x : W U} (hx : x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
    (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
    (∀ᶠ y in 𝓝 x, T.cancellationField y = C.strip.V y) := by
  have hInt : ∀ y ∈ A.defectCalibrationSweep, nativeModel.IsInteriorPoint y :=
    originalSweep_nativeInterior C (fun y hy => hy.elim (hA y) (originalStripUnitDefect_nativeInterior C y))
  have hb : nativeModel.IsBoundaryPoint x := by
    change x ∈ nativeModel.boundary _
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hx
  have hnot : x ∉ A.defectCalibrationSweep := fun ht =>
    (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hInt x ht) hb
  have ho : IsOpen A.defectCalibrationSweepᶜ := A.defectCalibrationSweep_compact.isClosed.isOpen_compl
  refine ⟨eventuallyEq_of_mem (ho.mem_nhds hnot) (A.calibrated_eq_old_off_defectCalibrationSweep T hfield),?_⟩
  filter_upwards [ho.mem_nhds hnot] with y hy
  rw [hfield]
  exact A.agreement y (fun hs => hy (A.changeSupport_subset_defectCalibrationSweep hs))

end
end OriginalSupportedAscentField
end Poincare4D.B2S
