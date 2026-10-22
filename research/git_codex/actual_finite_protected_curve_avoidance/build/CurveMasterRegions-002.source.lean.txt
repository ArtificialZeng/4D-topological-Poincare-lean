import FiniteOriginalCurveCover

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ManifoldRelativeImmersion ActualProtectedCurveAvoidance
open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

def curveMasterCharts {m n : ℕ} {d : ℂ → X} {c : Fin m → ℝ → ℂ} {U : Set ℂ}
    (D : Fin n → IndexedCurvePacket d c U) (j : Fin n) := (D j).data.chart
def curveMasterBumps {m n : ℕ} {d : ℂ → X} {c : Fin m → ℝ → ℂ} {U : Set ℂ}
    (D : Fin n → IndexedCurvePacket d c U) (j : Fin n) := (D j).data.bump
def curveMasterBuffers {m n : ℕ} {d : ℂ → X} {c : Fin m → ℝ → ℂ} {U : Set ℂ}
    (D : Fin n → IndexedCurvePacket d c U) (j : Fin n) := (D j).data.sourceBuffer

def curveCoreCover {m n : ℕ} (label : Fin n → Fin m) (A : Fin n → Set CurvePair)
    (i : Fin m) : Set CurvePair := ⋃ j,{q | label j=i ∧ q∈interior (A j)}

theorem curveCoreCover_open {m n : ℕ} (label : Fin n → Fin m)
    (A : Fin n → Set CurvePair) (i : Fin m) : IsOpen (curveCoreCover label A i) := by
  apply isOpen_iUnion
  intro j
  by_cases h : label j=i
  · have he : {q : CurvePair | label j=i ∧ q∈interior (A j)}=interior (A j) := by
      ext q; simp only [h,true_and,mem_ofPred_eq]
    rw [he]
    exact isOpen_interior
  · simp only [h,false_and,ofPred_false,isOpen_empty]

def residualCurveRegion {m n : ℕ} (c : Fin m → ℝ → ℂ) (S : Set ℂ) (ε : ℝ)
    (label : Fin n → Fin m) (A : Fin n → Set CurvePair) (i : Fin m) : Set CurvePair :=
  ((Icc (0:ℝ) 1 ×ˢ S) ∩ {q | ε ≤ dist (c i q.1) q.2}) \ curveCoreCover label A i

theorem residualCurveRegion_compact {m n : ℕ} (c : Fin m → ℝ → ℂ)
    (hc : ∀ i,Continuous (c i)) (S : Set ℂ) (hS : IsCompact S) (ε : ℝ)
    (label : Fin n → Fin m) (A : Fin n → Set CurvePair) (i : Fin m) :
    IsCompact (residualCurveRegion c S ε label A i) :=
  ((isCompact_Icc.prod hS).inter_right (isClosed_le continuous_const
    (((hc i).comp continuous_fst).dist continuous_snd))).diff (curveCoreCover_open label A i)

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] in
theorem original_curve_residual_free {m n : ℕ} (d : ℂ → X) (c : Fin m → ℝ → ℂ)
    (S U : Set ℂ) (hcurve : ∀ i,MapsTo (c i) (Icc (0:ℝ) 1) (S \ U))
    (label : Fin n → Fin m) (A : Fin n → Set CurvePair)
    (hcover : ∀ i,originalCurvePairs d (c i) S⊆curveCoreCover label A i)
    (ε : ℝ) (hε : 0<ε) (i : Fin m) :
    CurveFreeOn d (c i) (residualCurveRegion c S ε label A i) := by
  intro q hq heq
  have hne : c i q.1≠q.2 := by
    intro h
    have hd := hq.1.2
    change ε≤dist (c i q.1) q.2 at hd
    rw [h,dist_self] at hd
    exact (not_le_of_gt hε) hd
  exact hq.2 (hcover i ⟨hq.1.1,⟨(hcurve i hq.1.1.1).1,hq.1.1.2,hne,heq⟩⟩)

def processedCurveRegion {m n : ℕ} (R : Fin m → Set CurvePair) (label : Fin n → Fin m)
    (A : Fin n → Set CurvePair) (i : Fin m) (k : ℕ) : Set CurvePair :=
  R i ∪ ⋃ j,{q | label j=i ∧ j.val<k ∧ q∈A j}

theorem processedCurveRegion_compact {m n : ℕ} (R : Fin m → Set CurvePair)
    (hR : ∀ i,IsCompact (R i)) (label : Fin n → Fin m) (A : Fin n → Set CurvePair)
    (hA : ∀ j,IsCompact (A j)) (i : Fin m) (k : ℕ) :
    IsCompact (processedCurveRegion R label A i k) := by
  apply (hR i).union
  apply isCompact_iUnion
  intro j
  by_cases h : label j=i ∧ j.val<k
  · have he : {q : CurvePair | label j=i ∧ j.val<k ∧ q∈A j}=A j := by
      ext q; simp only [h.1,h.2,true_and,mem_ofPred_eq]
    rw [he]
    exact hA j
  · have he : {q : CurvePair | label j=i ∧ j.val<k ∧ q∈A j}=∅ := by aesop
    rw [he]
    exact isCompact_empty

@[simp] theorem processedCurveRegion_zero {m n : ℕ} (R : Fin m → Set CurvePair)
    (label : Fin n → Fin m) (A : Fin n → Set CurvePair) (i : Fin m) :
    processedCurveRegion R label A i 0=R i := by
  simp only [processedCurveRegion,Nat.not_lt_zero,false_and,and_false,ofPred_false,iUnion_empty,union_empty]

end Poincare4D.ActualFiniteProtectedCurveAvoidance
