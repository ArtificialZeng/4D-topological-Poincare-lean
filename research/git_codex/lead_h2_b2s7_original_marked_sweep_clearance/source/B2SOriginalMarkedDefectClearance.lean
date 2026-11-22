import B2SOriginalDefectCalibration

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}

omit [T2Space P] in
/-- To clear the closed rate defect it suffices to certify unit speed on
the old trajectories from one open neighborhood of the prescribed mark.
The inverse old time map transfers this open neighborhood to each visit. -/
theorem original_defectSweep_clear_of_marked_unit {N : Set (W U)} (hN : IsOpen N)
    (hmark : closure D.N ⊆ N)
    (hunit : ∀ x ∈ N, ∀ t ∈ Icc (-(C.b-C.a)) (C.b-C.a),
      S.f (C.flow.flow t x) ∈ Icc C.a C.b →
      dfV fiveModel S.f C.strip.V (C.flow.flow t x) = -1) :
    Disjoint (originalSweep C (C.b-C.a) (originalStripUnitDefect C)) (closure D.N) := by
  apply Set.disjoint_left.mpr
  intro x hx hxN
  obtain ⟨t,ht,hy⟩ := mem_originalSweep_iff.mp hx
  let V := C.flow.flow (-t) ⁻¹' N
  have hV : IsOpen V := hN.preimage (C.flow.continuous_flow (-t))
  have hyV : C.flow.flow t x ∈ V := by
    change C.flow.flow (-t) (C.flow.flow t x) ∈ N
    rw [C.flow.flow_neg_flow]
    exact hmark hxN
  obtain ⟨z,hzV,hz⟩ := mem_closure_iff.mp hy V hV hyV
  have hu := hunit (C.flow.flow (-t) z) hzV t ht
  rw [C.flow.flow_flow_neg] at hu
  exact hz.2 (hu hz.1)

namespace OriginalSupportedAscentField
variable (A : OriginalSupportedAscentField C K O L)
  {c : SourceData fiveModel S.f C.a C.b} (T : Transit c)

/-- The entire marked collar needs clearance only from the old rate
defect once the actual modification sweep has been localized. -/
theorem marked_calibration_of_oldDefect_clear (hfield : T.cancellationField = A.field)
    (hA : originalSweep C (C.b-C.a) A.changeSupport ⊆ originalCancellationRoom D)
    (hOld : Disjoint (originalSweep C (C.b-C.a) (originalStripUnitDefect C)) (closure D.N)) :
    EqOn (NativeRelativeCancelTransit.calibrated T) D.base D.N ∧
    ∃ M : Set (W U), IsOpen M ∧ closure D.N ⊆ M ∧
      ∀ x ∈ M, (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
        (∀ᶠ y in 𝓝 x, T.cancellationField y = C.strip.V y) := by
  have hmark : closure D.N ⊆ A.defectCalibrationSweepᶜ := by
    intro x hx hxS
    rw [A.defectCalibrationSweep_eq_union] at hxS
    rcases hxS with hs | hs
    · exact (hA hs).2 hx
    · exact Set.disjoint_left.mp hOld hs hx
  have hfix := A.calibrated_eq_old_off_defectCalibrationSweep T hfield
  have hopen : IsOpen A.defectCalibrationSweepᶜ := A.defectCalibrationSweep_compact.isClosed.isOpen_compl
  refine ⟨?_,A.defectCalibrationSweepᶜ,hopen,hmark,?_⟩
  · intro x hx
    exact (hfix (hmark (subset_closure hx))).trans (S.fixed hx)
  · intro x hx
    refine ⟨eventuallyEq_of_mem (hopen.mem_nhds hx) hfix,?_⟩
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [hfield]
    exact A.agreement y (fun hs => hy (A.changeSupport_subset_defectCalibrationSweep hs))

/-- The original lower and upper end faces lie strictly outside the old
cancellation strip. Their height and field germs stay fixed without a
whole marked-side sweep hypothesis. -/
theorem calibrated_germs_on_original_endfaces (hfield : T.cancellationField = A.field)
    {x : W U} (hx : x ∈ Z.lower ∪ Z.upper) :
    (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
    (∀ᶠ y in 𝓝 x, T.cancellationField y = C.strip.V y) := by
  have hfaces : Z.lower ∪ Z.side ∪ Z.upper ⊆ D.N := by
    rw [← Z.boundary_eq]
    exact D.faces_in
  have hxN : x ∈ D.N := hfaces (hx.elim (fun h => Or.inl (Or.inl h)) Or.inr)
  have hxS : x ∈ (S.f ⁻¹' Icc C.a C.b)ᶜ := by
    intro hs
    rcases hx with hl | hu
    · have he := (S.fixed hxN).trans (D.lower x hl)
      exact C.window.1.not_ge (he ▸ hs.1)
    · have he := (S.fixed hxN).trans (D.upper x hu)
      exact C.window.2.2.2.2.not_ge (he ▸ hs.2)
  have ho : IsOpen ((S.f ⁻¹' Icc C.a C.b)ᶜ) :=
    (isClosed_Icc.preimage S.smooth.continuous).isOpen_compl
  constructor
  · filter_upwards [ho.mem_nhds hxS] with y hy
    exact NativeRelativeCancelTransit.calibrated_of_notMem T (fun h => hy (Ioo_subset_Icc_self h))
  · rw [hfield]
    exact A.protected_agreement x (Or.inl (subset_closure hxN))

end OriginalSupportedAscentField

/-- The actual chosen compact room can be restricted inside a preselected
original swept room. The same Lyapunov supplier restricts to its smaller
compact domain, and no old chart or trajectory is replaced. -/
theorem exists_original_transit_with_cleared_changeSweep (X : OneCrossing C)
    (hK : IsCompact K) (hKΓ : closure (range X.gamma) ⊆ interior K)
    (hRoom : K ⊆ originalCancellationRoom D)
    (hLyapunov : ∀ O : Set (W U), IsOpen O → closure (range X.gamma) ⊆ O →
      ∃ L : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L ∧
        originalLyapunovBad C K L ⊆ O ∧
        ∀ x ∈ originalLyapunovBad C K L, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) :
    ∃ (M : Set (W U)) (R : OriginalSweptRoom X (C.b-C.a)) (O : Set (W U)) (L : W U → ℝ)
      (A : OriginalSupportedAscentField C M O L) (c : SourceData fiveModel S.f C.a C.b) (T : Transit c),
      M = K ∩ closure R.O ∧ IsCompact M ∧ closure (range X.gamma) ⊆ interior M ∧
      IsOpen O ∧ closure (range X.gamma) ⊆ O ∧ O ⊆ M ∧
      O ⊆ originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b ∧ OriginalNoReturn C M O ∧
      T.cancellationField = A.field ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun q : ℝ × W U => T.cancellationFlow q.1 q.2) ∧
      (∀ x t, (T.cancellationFlow t x ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (T.cancellationFlow t x ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P)))) ∧
      originalSweep C (C.b-C.a) A.changeSupport ⊆ originalCancellationRoom D ∧
      (∀ x ∈ A.changeSupport, nativeModel.IsInteriorPoint x) ∧
      EqOn (NativeRelativeCancelTransit.calibrated T) S.f A.defectCalibrationSweepᶜ := by
  obtain ⟨R⟩ := exists_stripWidth_sweptRoom X (hKΓ.trans (interior_subset.trans hRoom))
  let M := K ∩ closure R.O
  have hM : IsCompact M := hK.inter_right isClosed_closure
  have hMΓ : closure (range X.gamma) ⊆ interior M := by
    have hOR : R.O ⊆ interior (closure R.O) := by
      calc
        R.O = interior R.O := R.open_O.interior_eq.symm
        _ ⊆ interior (closure R.O) := interior_mono subset_closure
    rw [show M = K ∩ closure R.O from rfl,interior_inter]
    exact subset_inter hKΓ (R.orbit_in.trans hOR)
  have hML (O : Set (W U)) (hO : IsOpen O) (hΓO : closure (range X.gamma) ⊆ O) :
      ∃ L : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L ∧
        originalLyapunovBad C M L ⊆ O ∧
        ∀ x ∈ originalLyapunovBad C M L, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0 := by
    obtain ⟨L,hs,hsub,hnz⟩ := hLyapunov O hO hΓO
    have hbad : originalLyapunovBad C M L ⊆ originalLyapunovBad C K L :=
      inter_subset_inter_left _ inter_subset_left
    exact ⟨L,hs,hbad.trans hsub,fun x hx => hnz x (hbad hx)⟩
  obtain ⟨O,L,A,c,T,hO,hΓO,hOM,hOs,hnr,hfield,hsmooth,hends⟩ :=
    exists_original_modified_native_transit X hM hMΓ (inter_subset_left.trans hRoom) hML
  have hS : A.changeSupport ⊆ closure R.O := A.support_in.trans (hOM.trans inter_subset_right)
  have hsw : originalSweep C (C.b-C.a) A.changeSupport ⊆
      originalSweep C (C.b-C.a) (closure R.O) := originalSweep_mono hS
  have hIm (x : W U) (hx : x ∈ A.changeSupport) : nativeModel.IsInteriorPoint x :=
    R.sweep_interior x (subset_originalSweep R.L_nonneg _ (hS hx))
  exact ⟨M,R,O,L,A,c,T,rfl,hM,hMΓ,hO,hΓO,hOM,hOs,hnr,hfield,hsmooth,hends,
    hsw.trans R.sweep_in,hIm,A.calibrated_eq_old_off_defectCalibrationSweep T hfield⟩

end Poincare4D.B2S
