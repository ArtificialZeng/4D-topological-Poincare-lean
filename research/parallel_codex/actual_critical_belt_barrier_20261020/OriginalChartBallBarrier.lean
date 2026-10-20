import ActualComplementResidents
import ActualNextAttachingTubeClearance

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalBeltBarrier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres ActualCriticalSurgeryComplement

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- The closed Euclidean-norm model ball, retaining the original Morse coordinates. -/
def modelClosedBall (n : ℕ) (s : ℝ) : Set (MorseModel n) := {y | morseNorm n y ≤ s}

/-- Faithful carrier in the SAME original ambient space, using the SAME original chart. -/
def closedChartBall (D : MorseChart n k hk c I f) (s : ℝ) : Set X :=
  D.χ '' modelClosedBall n s

theorem modelClosedBall_compact (n : ℕ) (s : ℝ) : IsCompact (modelClosedBall n s) := by
  have hn : Continuous (morseNorm n) := continuous_norm.comp (PiLp.continuous_toLp 2 _)
  apply (isCompact_closedBall (0 : MorseModel n) s).of_isClosed_subset
    (isClosed_le hn continuous_const)
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  exact (supNorm_le_morseNorm y).trans hy

theorem closedChartBall_subset_target (D : MorseChart n k hk c I f) {s : ℝ}
    (hs : s ≤ D.R) : closedChartBall D s ⊆ D.χ.target := by
  rintro x ⟨y,hy,rfl⟩
  exact D.χ.map_source (D.closedBall_subset_source y (hy.trans hs))

theorem closedChartBall_eq_inverse (D : MorseChart n k hk c I f) {s : ℝ}
    (hs : s ≤ D.R) :
    closedChartBall D s = {x | x ∈ D.χ.target ∧ morseNorm n (D.χ.symm x) ≤ s} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hsource := D.closedBall_subset_source y (hy.trans hs)
    exact ⟨D.χ.map_source hsource,by rw [D.χ.left_inv hsource]; exact hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨D.χ.symm x,hy,D.χ.right_inv hx⟩

theorem closedChartBall_compact (D : MorseChart n k hk c I f) {s : ℝ}
    (hs : s ≤ D.R) : IsCompact (closedChartBall D s) := by
  apply (modelClosedBall_compact n s).image_of_continuousOn
  exact D.χ.continuousOn_toFun.mono (fun y hy => D.closedBall_subset_source y (hy.trans hs))

theorem closedChartBall_closed [T2Space X] (D : MorseChart n k hk c I f) {s : ℝ}
    (hs : s ≤ D.R) : IsClosed (closedChartBall D s) := (closedChartBall_compact D hs).isClosed

theorem chartComplementRadius_eq (D : MorseChart n k hk c I f) :
    chartComplementRadius D = 2 * handleRadius D := by
  dsimp [chartComplementRadius,handleRadius]
  ring

theorem radius_lt_chartComplementRadius (D : MorseChart n k hk c I f) {ρ s : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D)
    (hcut : s^2 ≤ 2 * handleHeight D + 2 * ρ^2) : s < chartComplementRadius D := by
  have hr := beltNormalRadius_pos D
  have hh := handleHeight_eq_radius_sq D
  have hL := chartComplementRadius_eq D
  have hpos := chartComplementRadius_pos D
  have hsq : s^2 < (chartComplementRadius D)^2 := by
    rw [hL]
    nlinarith
  nlinarith

/-- The existing original inverse reconstructs the actual S1 direction, using its
proved balance ||u||² = 2h + ||v||² and positive original attaching height.
No factorization through a desired tube is an input. -/
theorem incoming_closedChartBall_in_closed_attachingTube
    (D : MorseChart n k hk c I f) {ρ s : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D)
    (hcut : s^2 ≤ 2 * handleHeight D + 2 * ρ^2)
    (x : AttachingLevel D) (hx : x.val ∈ closedChartBall D s) :
    ∃ w : AttachingTubeDomain D, ‖w.1.val‖ ≤ ρ ∧ attachingTubeMap D w = x := by
  obtain ⟨y,hy,hxy⟩ := hx
  change morseNorm n y ≤ s at hy
  have hsL := radius_lt_chartComplementRadius D hρ hρr hcut
  have hyL : morseNorm n y < chartComplementRadius D := hy.trans_lt hsL
  have hLR : chartComplementRadius D ≤ D.R := by
    dsimp [chartComplementRadius]
    exact (half_le_self (lt_min D.radius_pos D.smoothRadius_pos).le).trans (min_le_left _ _)
  have hyR := hyL.le.trans hLR
  have hsource := D.closedBall_subset_source y hyR
  have htarget : x.val ∈ D.χ.target := hxy ▸ D.χ.map_source hsource
  have hinv : D.χ.symm x.val = y := by rw [←hxy]; exact D.χ.left_inv hsource
  have hv := D.normalForm_on y hyR
  rw [hxy,x.property,morseNormalForm_split] at hv
  have hnorm := morseNorm_sq_eq_negPart_add_posPart hk y
  have hys : (morseNorm n y)^2 ≤ s^2 := by
    nlinarith [show 0 ≤ morseNorm n y from norm_nonneg _]
  have hpositive : ‖posPart hk y‖ ≤ ρ := by
    nlinarith [norm_nonneg (posPart hk y)]
  let z : attachingTubeSet D := ⟨x,htarget,by rw [hinv]; exact hyL,
    by rw [hinv]; exact hpositive.trans_lt hρr⟩
  refine ⟨attachingTubeInverse D z,?_,?_⟩
  · change ‖posPart hk (D.χ.symm x.val)‖ ≤ ρ
    rw [hinv]
    exact hpositive
  · exact congrArg Subtype.val (attachingTube_right_inv D z)

def barrierRadius (D : MorseChart n k hk c I f) (ρ : ℝ) : ℝ :=
  Real.sqrt (2 * handleHeight D + ρ^2)

theorem barrierRadius_sq (D : MorseChart n k hk c I f) (ρ : ℝ) :
    (barrierRadius D ρ)^2 = 2 * handleHeight D + ρ^2 := by
  exact Real.sq_sqrt (by positivity [attachingHeight_pos D])

theorem barrierRadius_pos (D : MorseChart n k hk c I f) (ρ : ℝ) : 0 < barrierRadius D ρ := by
  exact Real.sqrt_pos.mpr (by positivity [attachingHeight_pos D])

theorem barrierRadius_bounds (D : MorseChart n k hk c I f) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D) :
    2 * handleHeight D < (barrierRadius D ρ)^2 ∧
      (barrierRadius D ρ)^2 < 2 * handleHeight D + 2 * ρ^2 ∧
      barrierRadius D ρ < chartComplementRadius D := by
  have hs := barrierRadius_sq D ρ
  refine ⟨by nlinarith [sq_pos_of_pos hρ],by nlinarith [sq_pos_of_pos hρ],?_⟩
  apply radius_lt_chartComplementRadius D hρ hρr
  nlinarith [sq_nonneg ρ]

theorem barrierRadius_lt_chart_radii (D : MorseChart n k hk c I f) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D) :
    barrierRadius D ρ < D.R ∧ barrierRadius D ρ < D.smoothRadius := by
  have hs := (barrierRadius_bounds D hρ hρr).2.2
  have hm := lt_min D.radius_pos D.smoothRadius_pos
  have hleft : chartComplementRadius D < D.R := by
    exact (half_lt_self hm).trans_le (min_le_left _ _)
  have hright : chartComplementRadius D < D.smoothRadius := by
    exact (half_lt_self hm).trans_le (min_le_right _ _)
  exact ⟨hs.trans hleft,hs.trans hright⟩

theorem closedChartBall_avoids_cleared_set
    (D : MorseChart n k hk c I f) {ρ s : ℝ} (hρ : 0 < ρ) (hρr : ρ < handleRadius D)
    (hcut : s^2 ≤ 2 * handleHeight D + 2 * ρ^2) (K : Set (AttachingLevel D))
    (hclear : ∀ w : AttachingTubeDomain D, ‖w.1.val‖ ≤ ρ → attachingTubeMap D w ∉ K) :
    Disjoint ((Subtype.val : AttachingLevel D → X) '' K) (closedChartBall D s) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hball
  obtain ⟨w,hw,heq⟩ := incoming_closedChartBall_in_closed_attachingTube D hρ hρr hcut x hball
  exact hclear w hw (heq ▸ hx)

end Poincare4D.ActualCriticalBeltBarrier
