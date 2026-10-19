import DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle
import ActualJointRoundingContract
import OriginalEndBoxCore

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualInteriorMorseCorrection

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleAttachment ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
open NativeCriticalAttachment

variable {m k : ℕ} {hk : k ≤ m + 1} {c η : ℝ}
  {H : Type} {X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : X → ℝ}
  {D : MorseChart (m + 1) k hk c I f} {q : RoundingData D η}

/-- The actual interior correction: the literal sublevel isotopy family minus the
affine reference `f - c + ε(1-2s)`. -/
def interiorCorrection (z : X × ℝ) : ℝ :=
  morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D z.2 z.1 -
    (f z.1 - c + q.ε * (1 - 2 * z.2))

/-- The literal correction collapses to `(1-s)` times the rounded-function defect. -/
theorem interiorCorrection_eq (z : X × ℝ) :
    interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z =
      (1 - z.2) * (morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε) := by
  simp only [interiorCorrection, morseSublevelIsotopyFamily]
  ring

/-- The correction vanishes at the final parameter `s = 1`. -/
theorem interiorCorrection_at_one (x : X) :
    interiorCorrection (hk := hk) (c := c) (D := D) (q := q) (x, 1) = 0 := by
  rw [interiorCorrection_eq]
  ring

/-- CP1: the correction is jointly smooth on the original chart and function. -/
theorem contMDiff_interiorCorrection [T2Space X]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X × ℝ => interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z) := by
  have hEq : (fun z : X × ℝ => interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z) =
      fun z : X × ℝ =>
        (1 - z.2) * (morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε) :=
    funext fun z => interiorCorrection_eq z
  rw [hEq]
  have hH : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X × ℝ =>
        morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε) := by
    have hg : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : X × ℝ => morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1) :=
      (contMDiff_morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ D hf
        q.R₀_R₁ q.R₀_nonneg q.R₁_R₂ q.R₂_le q.R₂_smooth).comp contMDiff_fst
    have hf' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : X × ℝ => f z.1) := hf.comp contMDiff_fst
    have hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun _ : X × ℝ => q.ε) := contMDiff_const
    exact (hg.sub hf').sub hc
  have h1s : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X × ℝ => (1 - z.2)) := contMDiff_const.sub contMDiff_snd
  exact h1s.mul hH

/-- The original chart-ball support of the interior correction. -/
def correctionBall (D : MorseChart (m + 1) k hk c I f) (q : RoundingData D η) : Set X :=
  D.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ q.R₁}

/-- CP2 (compactness): the original chart-ball support is compact. -/
theorem isCompact_correctionBall :
    IsCompact (correctionBall (D := D) (q := q)) := by
  have hR1R : q.R₁ < D.R := lt_of_lt_of_le q.R₁_R₂ q.R₂_le
  have hsub : {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ q.R₁} ⊆ D.χ.source :=
    fun y hy => D.closedBall_subset_source y (le_of_lt (lt_of_le_of_lt hy hR1R))
  exact (isCompact_morseCollarClosedBall m q.R₁).image_of_continuousOn
    (D.χ.continuousOn.mono hsub)

/-- CP2 (outside formula): off the chart ball the correction is exactly zero. -/
theorem interiorCorrection_eq_zero_of_not_mem (z : X × ℝ)
    (hz : z.1 ∉ correctionBall (D := D) (q := q)) :
    interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z = 0 := by
  rw [interiorCorrection_eq,
    morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c q.ε q.r q.δ q.R₀ q.R₁ D hz]
  ring

/-- CP2 (each-`s` support): every parameter slice is supported in the ball. -/
theorem support_subset_correctionBall (s : ℝ) :
    Function.support
      (fun x : X => interiorCorrection (hk := hk) (c := c) (D := D) (q := q) (x, s))
      ⊆ correctionBall (D := D) (q := q) := by
  intro x hx
  by_contra h
  exact hx (interiorCorrection_eq_zero_of_not_mem (x, s) h)

/-- CP2 (joint support): the joint support lies in `K × univ`. -/
theorem joint_support_subset :
    Function.support
      (fun z : X × ℝ => interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z)
      ⊆ correctionBall (D := D) (q := q) ×ˢ univ := by
  rintro ⟨x, s⟩ hx
  exact ⟨support_subset_correctionBall s hx, mem_univ s⟩

/-- CP2 (topological support): the joint topological support lies in `K × univ`. -/
theorem tsupport_subset_correctionBall [T2Space X] :
    tsupport (fun z : X × ℝ => interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z)
      ⊆ correctionBall (D := D) (q := q) ×ˢ univ :=
  closure_minimal joint_support_subset
    ((isCompact_correctionBall (D := D) (q := q)).isClosed.prod isClosed_univ)

section Actual

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
variable {U : TopologicalSpace.Opens P} {g : ProperCobordism.CappedCylinder (U : Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (ProperCobordism.CappedCylinder (U : Set P))}
variable {F : ProperJointHandles.JointFamily U g f₀ f₁ u v N} {c η : ℝ}

open ActualJointRoundingContract AllStrataCommonCut

/-- CP3: each actual interior chart-ball support lies inside the ORIGINAL closed
handle range, supplying disjointness from the original bottom/top boxes. -/
theorem correctionBall_subset_closedHandle_range (A : JointRoundings F c η) (p : InteriorAt c) :
    correctionBall (D := A.DI p) (q := A.qI p) ⊆
      Set.range (closedHandle (F.interior.D p.val)) := by
  rintro _ ⟨y, hy, rfl⟩
  have h1 : (A.qI p).R₁ < (A.qI p).R₂ := (A.qI p).R₁_R₂
  have h2 : (A.qI p).R₂ < handleRadius (F.interior.D p.val) := (A.boundI p).1
  have hyh : morseNorm 5 y ≤ handleRadius (F.interior.D p.val) :=
    le_trans hy (le_trans h1.le h2.le)
  have h := Poincare4D.ActualEndRoundingPatch.small_model_mem_closedHandle
    (F.interior.D p.val) y hyh
  rw [show (A.DI p).χ = (F.interior.D p.val).χ from (A.sameI p).1]
  exact h

end Actual

end Poincare4D.ActualInteriorMorseCorrection

#print axioms Poincare4D.ActualInteriorMorseCorrection.contMDiff_interiorCorrection
#print axioms Poincare4D.ActualInteriorMorseCorrection.interiorCorrection_eq

#print axioms Poincare4D.ActualInteriorMorseCorrection.isCompact_correctionBall
#print axioms Poincare4D.ActualInteriorMorseCorrection.tsupport_subset_correctionBall
#print axioms Poincare4D.ActualInteriorMorseCorrection.correctionBall_subset_closedHandle_range
