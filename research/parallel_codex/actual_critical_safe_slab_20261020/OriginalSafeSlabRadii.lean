import OriginalChartBallBarrier
import ActualRadialExteriorPatch

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSafeSlab
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres ActualCriticalSurgeryComplement
open ActualCriticalBeltBarrier

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

def innerShellRadius (D : MorseChart n k hk c I f) (ρ : ℝ) : ℝ :=
  Real.sqrt (2*handleHeight D+ρ^2/2)

def outerShellRadius (D : MorseChart n k hk c I f) (ρ : ℝ) : ℝ :=
  Real.sqrt (2*handleHeight D+3*ρ^2/2)

theorem innerShellRadius_sq (D : MorseChart n k hk c I f) (ρ : ℝ) :
    (innerShellRadius D ρ)^2 = 2*handleHeight D+ρ^2/2 :=
  Real.sq_sqrt (by positivity [attachingHeight_pos D])

theorem outerShellRadius_sq (D : MorseChart n k hk c I f) (ρ : ℝ) :
    (outerShellRadius D ρ)^2 = 2*handleHeight D+3*ρ^2/2 :=
  Real.sq_sqrt (by positivity [attachingHeight_pos D])

theorem innerShellRadius_pos (D : MorseChart n k hk c I f) (ρ : ℝ) :
    0 < innerShellRadius D ρ := Real.sqrt_pos.mpr (by positivity [attachingHeight_pos D])

theorem outerShellRadius_pos (D : MorseChart n k hk c I f) (ρ : ℝ) :
    0 < outerShellRadius D ρ := Real.sqrt_pos.mpr (by positivity [attachingHeight_pos D])

theorem shellRadii_order (D : MorseChart n k hk c I f) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D) :
    2*handleHeight D < (innerShellRadius D ρ)^2 ∧
    innerShellRadius D ρ < barrierRadius D ρ ∧
    barrierRadius D ρ < outerShellRadius D ρ ∧
    outerShellRadius D ρ < chartComplementRadius D := by
  have h1 := innerShellRadius_sq D ρ
  have hb := barrierRadius_sq D ρ
  have h2 := outerShellRadius_sq D ρ
  have hp1 := innerShellRadius_pos D ρ
  have hpb := barrierRadius_pos D ρ
  have hp2 := outerShellRadius_pos D ρ
  have hρ2 := sq_pos_of_pos hρ
  refine ⟨by nlinarith,by nlinarith,by nlinarith,?_⟩
  apply radius_lt_chartComplementRadius D hρ hρr
  nlinarith

theorem outerShellRadius_lt_chartRadii (D : MorseChart n k hk c I f) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D) :
    outerShellRadius D ρ < D.R ∧ outerShellRadius D ρ < D.smoothRadius := by
  have hs := (shellRadii_order D hρ hρr).2.2.2
  have hm := lt_min D.radius_pos D.smoothRadius_pos
  exact ⟨hs.trans ((half_lt_self hm).trans_le (min_le_left _ _)),
    hs.trans ((half_lt_self hm).trans_le (min_le_right _ _))⟩

def openChartBall (D : MorseChart n k hk c I f) (s : ℝ) : Set X :=
  D.χ '' {y | morseNorm n y < s}

theorem isOpen_openChartBall (D : MorseChart n k hk c I f) {s : ℝ} (hs : s ≤ D.R) :
    IsOpen (openChartBall D s) := by
  have hcont : Continuous (morseNorm n) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact (D.χ.isOpen_image_iff_of_subset_source
    (fun y hy => D.closedBall_subset_source y (hy.le.trans hs))).mpr
    (isOpen_lt hcont continuous_const)

theorem openChartBall_subset_closedChartBall (D : MorseChart n k hk c I f) (s : ℝ) :
    openChartBall D s ⊆ closedChartBall D s :=
  image_mono (fun _ hy => (show _ ≤ s from hy.le))

theorem chart_zero_mem_openChartBall (D : MorseChart n k hk c I f) {s : ℝ} (hs : 0 < s) :
    D.χ 0 ∈ openChartBall D s := by
  refine ⟨0,?_,rfl⟩
  change morseNorm n 0 < s
  simpa [morseNorm] using hs

/-- A closed annulus in the SAME original coordinates. -/
def modelClosedAnnulus (n : ℕ) (s t : ℝ) : Set (MorseModel n) :=
  {y | s ≤ morseNorm n y ∧ morseNorm n y ≤ t}

def closedChartAnnulus (D : MorseChart n k hk c I f) (s t : ℝ) : Set X :=
  D.χ '' modelClosedAnnulus n s t

theorem modelClosedAnnulus_compact (n : ℕ) (s t : ℝ) :
    IsCompact (modelClosedAnnulus n s t) := by
  have hcont : Continuous (morseNorm n) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  exact (modelClosedBall_compact n t).of_isClosed_subset
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
    (fun _ hy => hy.2)

theorem closedChartAnnulus_compact (D : MorseChart n k hk c I f) {s t : ℝ}
    (ht : t ≤ D.R) : IsCompact (closedChartAnnulus D s t) := by
  exact (modelClosedAnnulus_compact n s t).image_of_continuousOn
    (D.χ.continuousOn_toFun.mono (fun y hy => D.closedBall_subset_source y (hy.2.trans ht)))

end Poincare4D.ActualCriticalSafeSlab
