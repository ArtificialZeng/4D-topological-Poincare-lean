import B2COrderObstruction
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Topology.ModelField
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {D : BoundaryData Z}

omit [T2Space P] in
private theorem exists_morse_chart_line (S : MorseState D) {p : W U} (hp : p ∈ Crit S)
    (v : E5) {J : Set (W U)} (hJ : J ∈ 𝓝 p) :
    let d := S.chart p hp.1 hp.2
    ∃ t : ℝ, 0 < t ∧ morseNorm 5 (t • v) < d.R ∧ d.χ (t • v) ∈ J := by
  let d := S.chart p hp.1 hp.2
  have hline : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hzero : morseNorm 5 ((0 : ℝ) • v) < d.R := by
    simpa only [zero_smul, morseNorm_zero] using d.R_pos
  have hχ := (d.χ.continuousAt (d.hsrc _ hzero.le)).comp_of_eq hline.continuousAt rfl
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), morseNorm 5 (t • v) < d.R :=
    (continuous_morseNorm.comp hline).continuousAt.preimage_mem_nhds (Iio_mem_nhds hzero)
  have hJ' : J ∈ 𝓝 (d.χ ((0 : ℝ) • v)) := by simpa only [zero_smul, d.hχ0] using hJ
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), d.χ (t • v) ∈ J := hχ.preimage_mem_nhds hJ'
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hpos.and ((hn.and hv).filter_mono nhdsWithin_le_nhds)).exists

private theorem not_local_max_at_saddle (S : MorseState D) {p : W U} (hp : p ∈ Crit S)
    (hPhys : nativeModel.IsInteriorPoint p) (hi : Index S p < 5) : ¬ IsLocalMax S.f p := by
  intro h
  let d := S.chart p hp.1 hp.2
  have hk : 0 < 5 - d.k := by
    have hnd := DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
      nativeModel fiveCoordinates S.smooth hPhys hp.2
    have he : Index S p = d.k := hnd.symm.trans d.hkidx
    omega
  let w : EuclideanSpace ℝ (Fin (5 - d.k)) := WithLp.toLp 2 (fun _ => 1)
  have hw : w ≠ 0 := by
    intro he
    have hv := congrArg (fun a : EuclideanSpace ℝ (Fin (5 - d.k)) => a ⟨0,hk⟩) he
    exact one_ne_zero hv
  let v := recombine d.hk 0 w
  obtain ⟨t, ht, hv, hbound⟩ := exists_morse_chart_line S hp v h
  have hf : S.f (d.χ (t • v)) = S.f p + (1/2) * ‖t • w‖^2 := by
    rw [d.hnorm _ hv.le, morseNormalForm_split, negPart_smul, posPart_smul]
    simp [v, CellAttachment.negPart_recombine, CellAttachment.posPart_recombine]
  have hnorm : 0 < ‖t • w‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (smul_ne_zero ht.ne' hw))
  change S.f (d.χ (t • v)) ≤ S.f p at hbound
  rw [hf] at hbound
  linarith

private theorem not_local_min_at_saddle (S : MorseState D) {p : W U} (hp : p ∈ Crit S)
    (hPhys : nativeModel.IsInteriorPoint p) (hi : 0 < Index S p) : ¬ IsLocalMin S.f p := by
  intro h
  let d := S.chart p hp.1 hp.2
  have hk : 0 < d.k := by
    have hnd := DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
      nativeModel fiveCoordinates S.smooth hPhys hp.2
    have he : Index S p = d.k := hnd.symm.trans d.hkidx
    omega
  let w : EuclideanSpace ℝ (Fin d.k) := WithLp.toLp 2 (fun _ => 1)
  have hw : w ≠ 0 := by
    intro he
    have hv := congrArg (fun a : EuclideanSpace ℝ (Fin d.k) => a ⟨0,hk⟩) he
    exact one_ne_zero hv
  let v := recombine d.hk w 0
  obtain ⟨t, ht, hv, hbound⟩ := exists_morse_chart_line S hp v h
  have hf : S.f (d.χ (t • v)) = S.f p - (1/2) * ‖t • w‖^2 := by
    rw [d.hnorm _ hv.le, morseNormalForm_split, negPart_smul, posPart_smul]
    simp [v, CellAttachment.negPart_recombine, CellAttachment.posPart_recombine, sub_eq_add_neg, mul_neg]
  have hnorm : 0 < ‖t • w‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (smul_ne_zero ht.ne' hw))
  change S.f p ≤ S.f (d.χ (t • v)) at hbound
  rw [hf] at hbound
  linarith

/-- On a compact native-interior slab with no allowed local maximum, a bound
on its frontier bounds the height throughout the slab. -/
theorem height_le_of_saddle_slab (S : MorseState D) {K : Set (W U)}
    (hK : IsCompact K) (hcarrier : K ⊆ Z.carrier)
    (hInterior : ∀ x ∈ K, nativeModel.IsInteriorPoint x)
    (hidx : ∀ x ∈ Crit S, Index S x < 5) {c : ℝ}
    (hbound : ∀ x ∈ K \ interior K, S.f x ≤ c) : ∀ x ∈ K, S.f x ≤ c := by
  intro x hx
  obtain ⟨m,hm,hmax⟩ := hK.exists_isMaxOn ⟨x,hx⟩ S.smooth.continuous.continuousOn
  refine (hmax hx).trans ?_
  by_cases hmi : m ∈ interior K
  · have hlocal : IsLocalMax S.f m :=
      mem_of_superset (isOpen_interior.mem_nhds hmi) (fun _ hy => hmax (interior_subset hy))
    have hcrit : IsCriticalPointAt nativeModel S.f m := by
      have hz := mfderiv_eq_zero_at_spatial_min_of_isInteriorPoint (I := nativeModel) hlocal.neg
        (hInterior m hm) (S.smooth.neg.mdifferentiableAt (by simp))
      change mfderiv nativeModel 𝓘(ℝ,ℝ) (-S.f) m = 0 at hz
      rw [mfderiv_neg] at hz
      exact neg_eq_zero.mp hz
    have hp : m ∈ Crit S := ⟨hcarrier hm,hcrit⟩
    exact (not_local_max_at_saddle S hp (hInterior m hm) (hidx m hp) hlocal).elim
  · exact hbound m ⟨hm,hmi⟩

theorem height_ge_of_saddle_slab (S : MorseState D) {K : Set (W U)}
    (hK : IsCompact K) (hcarrier : K ⊆ Z.carrier)
    (hInterior : ∀ x ∈ K, nativeModel.IsInteriorPoint x)
    (hidx : ∀ x ∈ Crit S, 0 < Index S x) {c : ℝ}
    (hbound : ∀ x ∈ K \ interior K, c ≤ S.f x) : ∀ x ∈ K, c ≤ S.f x := by
  intro x hx
  obtain ⟨m,hm,hmin⟩ := hK.exists_isMinOn ⟨x,hx⟩ S.smooth.continuous.continuousOn
  refine LE.le.trans ?_ (hmin hx)
  by_cases hmi : m ∈ interior K
  · have hlocal : IsLocalMin S.f m :=
      mem_of_superset (isOpen_interior.mem_nhds hmi) (fun _ hy => hmin (interior_subset hy))
    have hcrit : IsCriticalPointAt nativeModel S.f m :=
      mfderiv_eq_zero_at_spatial_min_of_isInteriorPoint hlocal (hInterior m hm)
        (S.smooth.mdifferentiableAt (by simp))
    have hp : m ∈ Crit S := ⟨hcarrier hm,hcrit⟩
    exact (not_local_min_at_saddle S hp (hInterior m hm) (hidx m hp) hlocal).elim
  · exact hbound m ⟨hm,hmi⟩

end Poincare4D.B2S
