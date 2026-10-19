import OriginalEndBoxCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndRoundingPatch
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing ProperCobordism
open CappedEndRounding

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- The correction's compact kernel is defined using the complete ORIGINAL
handle parameters and the actual physical time e*t/2. -/
def parameterKernel (D : MorseChart n k hk c I f) (e : unitInterval) (R : ℝ) :
    Set (StandardHandle k (n-k) × unitInterval) :=
  {q | morseNorm n (modelHandleMap hk (handleHeight D) (handleRadius D) q.1)^2 +
    (e : ℝ) * (q.2 : ℝ) ≤ R^2}

theorem parameterKernel_isCompact (D : MorseChart n k hk c I f) (e : unitInterval) (R : ℝ) :
    IsCompact (parameterKernel D e R) := by
  have hheight : 0 < handleHeight D := by
    rw [← handleRadius_sq D]
    exact sq_pos_of_pos (handleRadius_positive D)
  have hproj : Continuous (fun q : StandardHandle k (n-k) × unitInterval =>
      ((q.1.1 : EuclideanSpace ℝ (Fin k)), (q.1.2 : EuclideanSpace ℝ (Fin (n-k))))) := by
    fun_prop
  have hm : Continuous (fun q : StandardHandle k (n-k) × unitInterval =>
      modelHandleMap hk (handleHeight D) (handleRadius D) q.1) :=
    ((modelHandleMap_contDiff hk _ _ hheight).continuous.comp hproj).congr (fun _ => rfl)
  have hρ : Continuous (morseNorm n) :=
    continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ))
  have he : Continuous (fun q : StandardHandle k (n-k) × unitInterval => (e : ℝ) * (q.2 : ℝ)) := by
    fun_prop
  exact (isClosed_le (((hρ.comp hm).pow 2).add he) continuous_const).isCompact

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

def bottomKernel {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ) :
    Set (CappedCylinder (U : Set P)) :=
  bottomHalf U (closedHandle D) e '' parameterKernel D e R

def topKernel {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ) :
    Set (CappedCylinder (U : Set P)) :=
  topHalf U (closedHandle D) e '' parameterKernel D e R

theorem bottomKernel_isCompact {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ)
    (he : Continuous (bottomHalf U (closedHandle D) e)) :
    IsCompact (bottomKernel U D e R) := (parameterKernel_isCompact D e R).image he

theorem topKernel_isCompact {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ)
    (he : Continuous (topHalf U (closedHandle D) e)) :
    IsCompact (topKernel U D e R) := (parameterKernel_isCompact D e R).image he

theorem bottomKernel_subset_core {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ)
    (hR0 : 0 ≤ R) (hR : R < handleRadius D) (he : R^2 < (e : ℝ)) :
    bottomKernel U D e R ⊆ bottomBoxCore U D e := by
  rintro z ⟨q, hq, rfl⟩
  change morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1)^2 +
    (e : ℝ) * (q.2 : ℝ) ≤ R^2 at hq
  have htime := mul_nonneg e.property.1 q.2.property.1
  have hρ := norm_nonneg (WithLp.toLp 2 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1))
  have hsmall : morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1) < handleRadius D := by
    have hle : morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1) ≤ R := by
      nlinarith
    exact hle.trans_lt hR
  constructor
  · exact ⟨_, hsmall, rfl⟩
  · change (e : ℝ) * (q.2 : ℝ) / 2 < (e : ℝ) / 2
    nlinarith [sq_nonneg (morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1))]

theorem topKernel_subset_core {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ)
    (hR0 : 0 ≤ R) (hR : R < handleRadius D) (he : R^2 < (e : ℝ)) :
    topKernel U D e R ⊆ topBoxCore U D e := by
  rintro z ⟨q, hq, rfl⟩
  change morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1)^2 +
    (e : ℝ) * (q.2 : ℝ) ≤ R^2 at hq
  have htime := mul_nonneg e.property.1 q.2.property.1
  have hρ := norm_nonneg (WithLp.toLp 2 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1))
  have hsmall : morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1) < handleRadius D := by
    have hle : morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1) ≤ R := by
      nlinarith
    exact hle.trans_lt hR
  constructor
  · exact ⟨closedHandle D q.1, ⟨_, hsmall, rfl⟩, rfl⟩
  · change 1 - (1 - (e : ℝ) * (q.2 : ℝ) / 2) < (e : ℝ) / 2
    nlinarith [sq_nonneg (morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1))]

end Poincare4D.ActualEndRoundingPatch
