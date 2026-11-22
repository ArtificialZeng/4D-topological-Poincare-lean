import B2COrderingAmbientR3b
import B2CNormalizeReferenceR3

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- Admissibility fixes the reference germs along the carrier. It permits
an arbitrary smooth change, with the same field, on an admitted exterior
neighbourhood. -/
theorem refreeze_reference_by_carrier_germR3b (A : AdmissibleInputR3 D)
    (g : W U → ℝ) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hG : ∀ x ∈ Z.carrier, g =ᶠ[𝓝 x] D.base) :
    ∃ (D' : BoundaryData Z) (A' : AdmissibleInputR3 D'),
      D'.base = g ∧ D'.N = D.N ∧ D'.Vref = D.Vref ∧ A'.δ = A.δ := by
  have hEq (x : W U) (hx : x ∈ Z.carrier) : g x = D.base x := (hG x hx).eq_of_nhds
  have hRate (x : W U) (hx : x ∈ Z.carrier) :
      dfV fiveModel g D.Vref x = dfV fiveModel D.base D.Vref x := by
    unfold dfV
    rw [(hG x hx).mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)),hEq x hx]
    rfl
  let D' : BoundaryData Z := {
    D with
    base := g
    smooth := hg
    lower := fun x hx => (hEq x (Z.lower_in hx)).trans (D.lower x hx)
    upper := fun x hx => (hEq x (Z.upper_in hx)).trans (D.upper x hx)
    side := fun x => (hEq x.val (Z.side_in x.property)).trans (D.side x)
    regular := fun x hx hc => D.regular x hx
      ((MonotoneShift.isCriticalPointAt_congr_nhds (hG x hx.2)).mp hc)
    range := fun x hx => (hEq x hx).symm ▸ D.range x hx
    Vref_negative := fun x hx => by
      change dfV fiveModel g D.Vref x < 0
      rw [hRate x hx.2]
      exact D.Vref_negative x hx }
  have hLow : A.low ⊆ Z.carrier := fun _ hx =>
    (A.partition.symm ▸ (show _ ∈ A.low ∪ A.high ∪ A.side from Or.inl (Or.inl hx))).2
  have hHigh : A.high ⊆ Z.carrier := fun _ hx =>
    (A.partition.symm ▸ (show _ ∈ A.low ∪ A.high ∪ A.side from Or.inl (Or.inr hx))).2
  have hSide : A.side ⊆ Z.carrier := (b2c_side_in_fixed_carrier A).trans inter_subset_right
  let A' : AdmissibleInputR3 D' :=
    { toAdmissibleInput := ⟨A.toAdmissibleInput.lower_nonempty,A.toAdmissibleInput.upper_nonempty,
        (fun x hx => (hRate x (Z.compact.isClosed.closure_eq ▸ hx.1)).symm ▸
          A.toAdmissibleInput.frontier_descent x hx),
        (fun x hx => (hRate x hx.2).symm ▸ A.toAdmissibleInput.closed_collar_descent x hx)⟩
      frontier_in := A.frontier_in
      δ := A.δ
      δ_pos := A.δ_pos
      δ_lt_half := A.δ_lt_half
      low := A.low
      high := A.high
      side := A.side
      partition := A.partition
      low_height := fun x hx => by
        change g x ≤ A.δ
        rw [hEq x (hLow hx)]
        exact A.low_height x hx
      high_height := fun x hx => by
        change 1-A.δ ≤ g x
        rw [hEq x (hHigh hx)]
        exact A.high_height x hx
      low_fiber := A.low_fiber
      high_fiber := A.high_fiber
      side_fiber := by
        intro x hx
        change ∃ line : ℝ → W U, line 0 = x ∧
          MapsTo line (Icc (g x - 1) (g x)) A.side ∧
          IsMIntegralCurveOn (I := fiveModel) line D.Vref (Icc (g x - 1) (g x)) ∧
          ∀ t ∈ Icc (g x - 1) (g x), g (line t) = g x - t
        rw [hEq x (hSide hx)]
        obtain ⟨l,h0,hMap,hcurve,hheight⟩ := A.side_fiber x hx
        exact ⟨l,h0,hMap,hcurve,fun t ht => (hEq _ (hSide (hMap ht))).trans (hheight t ht)⟩
      side_unit := fun x hx => (hRate x (hSide hx)).symm ▸ A.side_unit x hx }
  exact ⟨D',A',rfl,rfl,rfl,rfl⟩

/-- At any exterior point of an admissible carrier one can install a
constant middle-height germ without changing any reference germ along the
carrier. The redesigned admissible input fails exterior regularity. -/
theorem admissible_exterior_reference_obstructionR3b [SigmaCompactSpace (W U)]
    (A : AdmissibleInputR3 D) {x : W U} (hx : x ∉ Z.carrier) :
    ∃ (D' : BoundaryData Z) (A' : AdmissibleInputR3 D'),
      D'.N = D.N ∧ D'.Vref = D.Vref ∧ A'.δ = A.δ ∧
      (∀ y ∈ Z.carrier, D'.base =ᶠ[𝓝 y] D.base) ∧
      IsEmpty (B2CReferenceRegularEndsBand A') := by
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨ν,hν0,hν1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed nativeModel
    (n := ⊤) Z.compact.isClosed (isClosed_singleton (x := x))
    (disjoint_singleton_right.mpr hx)
  let g : W U → ℝ := fun y => (1-ν y) * D.base y + ν y * (1/2)
  have hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g :=
    ((contMDiff_const.sub ν.contMDiff).mul D.smooth).add (ν.contMDiff.mul contMDiff_const)
  have hcarrier (y : W U) (hy : y ∈ Z.carrier) : g =ᶠ[𝓝 y] D.base := by
    filter_upwards [hν0.filter_mono (nhds_le_nhdsSet hy)] with z hz
    simp [g,hz]
  have hexterior : g =ᶠ[𝓝 x] (fun _ => (1/2 : ℝ)) := by
    filter_upwards [hν1.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with z hz
    simp [g,hz]
  obtain ⟨D',A',hbase,hN,hV,hδ⟩ := refreeze_reference_by_carrier_germR3b A g hg hcarrier
  refine ⟨D',A',hN,hV,hδ,by rw [hbase]; exact hcarrier,⟨fun H => ?_⟩⟩
  have hMid : D'.base x ∈ Icc A'.δ (1-A'.δ) := by
    rw [hbase,hexterior.eq_of_nhds,hδ]
    exact ⟨A.δ_lt_half.le,by linarith [A.δ_lt_half]⟩
  apply H.exterior_regular x hx hMid
  rw [hbase]
  apply (MonotoneShift.isCriticalPointAt_congr_nhds hexterior).mpr
  exact mfderiv_const

end Poincare4D.B2S
