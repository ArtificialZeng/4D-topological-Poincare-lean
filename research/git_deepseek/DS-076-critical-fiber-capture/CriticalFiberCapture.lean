import ActualJointPatch
import InteriorMorseCorrection
import InteriorModelOnCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalFiberCapture

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch
open Poincare4D.ActualInteriorMorseCorrection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The native capped model, exactly as used by the root patch. -/
abbrev I_native := ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1))

/-- CP1: the actual critical fibre at the common value is captured by the root support. -/
theorem critical_fibre_subset_allKernels (A : JointRoundings F c η) (hc : c ∈ Icc u v) :
    {x : CappedCylinder (U : Set P) | g x = c ∧ IsCriticalPointAt I_native g x} ⊆
      allKernels A := by
  rintro x ⟨hgx, hcrit⟩
  let p : InteriorAt (g := g) (u := u) (v := v) c :=
    ⟨⟨x, ⟨by simpa only [hgx] using hc, hcrit⟩⟩, hgx⟩
  refine mem_iUnion.mpr ⟨.inl p, ?_⟩
  show x ∈ correctionBall (D := A.DI p) (q := A.qI p)
  refine ⟨0, ?_, ?_⟩
  · show morseNorm (4 + 1) (0 : MorseModel (4 + 1)) ≤ (A.qI p).R₁
    rw [show morseNorm (4 + 1) (0 : MorseModel (4 + 1)) = 0 from by simp [morseNorm]]
    exact le_of_lt (lt_of_le_of_lt (A.qI p).R₀_nonneg (A.qI p).R₀_R₁)
  · have hχ : (A.DI p).χ = (F.interior.D p.val).χ := (A.sameI p).1
    rw [hχ]
    have hzero : (F.interior.D p.val).χ 0 = (F.interior.D p.val).p :=
      (F.interior.D p.val).map_zero
    rw [hzero, F.interior.center p.val]

/-- CP2: off the actual support the moving slice has the baseline derivative. -/
theorem jointFunction_mfderiv_off_allKernels [T2Space P]
    (A : JointRoundings F c η) (x : CappedCylinder (U : Set P))
    (hx : x ∉ allKernels A) (s : ℝ) :
    mfderiv I_native 𝓘(ℝ, ℝ) (fun y => jointFunction A (y, s)) x =
      mfderiv I_native 𝓘(ℝ, ℝ) g x := by
  have hclosed : IsClosed (allKernels A) := (allKernels_isCompact A).isClosed
  have heq : (fun y => jointFunction A (y, s)) =ᶠ[𝓝 x] g := by
    filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
    exact jointFunction_off_allKernels A y hy s
  exact heq.mfderiv_eq

/-- CP3: off-support moving-strip regularity on an actual isolated critical-value band. -/
theorem jointFunction_slice_notCritical_off_allKernels [T2Space P]
    (A : JointRoundings F c η)
    {a : ℝ} (ha : 0 < a)
    (hband : Icc (c - a) (c + a) ⊆ Icc u v)
    (hisolated : ∀ x : CappedCylinder (U : Set P), g x ∈ Icc (c - a) (c + a) →
      IsCriticalPointAt I_native g x → g x = c)
    (hsmall : A.b / 4 + 2 * (A.b / 200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : CappedCylinder (U : Set P))
    (hx : x ∉ allKernels A)
    (hstrip : |jointFunction A (x, s) - c + (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt I_native (fun y => jointFunction A (y, s)) x := by
  intro hcrit
  have hgs : jointFunction A (x, s) = g x := jointFunction_off_allKernels A x hx s
  have hsabs : |1 - 2 * s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hbpos : (0 : ℝ) < A.b / 4 := by have := A.positive; linarith
  have ht : |(A.b / 4) * (1 - 2 * s)| ≤ A.b / 4 := by
    rw [abs_mul, abs_of_pos hbpos]
    nlinarith [hsabs, hbpos]
  rw [hgs] at hstrip
  have hstriple := hstrip
  rw [abs_le] at hstriple ht
  have hclose : |g x - c| ≤ A.b / 4 + 2 * (A.b / 200) := by
    rw [abs_le]
    constructor
    · linarith [hstriple.1, ht.1, ht.2]
    · linarith [hstriple.2, ht.1, ht.2]
  have hba : |g x - c| ≤ a := le_trans hclose hsmall
  have hmem : g x ∈ Icc (c - a) (c + a) := by
    rw [abs_le] at hba
    exact ⟨by linarith [hba.1], by linarith [hba.2]⟩
  have hderiv := jointFunction_mfderiv_off_allKernels A x hx s
  have hcritg : IsCriticalPointAt I_native g x := by
    have h0 : mfderiv I_native 𝓘(ℝ, ℝ) (fun y => jointFunction A (y, s)) x = 0 := hcrit
    rw [hderiv] at h0
    exact h0
  have hval : g x = c := hisolated x hmem hcritg
  have hcc : c ∈ Icc u v := hband ⟨by linarith, by linarith⟩
  exact hx (critical_fibre_subset_allKernels A hcc ⟨hval, hcritg⟩)

end Poincare4D.ActualCriticalFiberCapture

#print axioms Poincare4D.ActualCriticalFiberCapture.critical_fibre_subset_allKernels
#print axioms Poincare4D.ActualCriticalFiberCapture.jointFunction_mfderiv_off_allKernels
#print axioms Poincare4D.ActualCriticalFiberCapture.jointFunction_slice_notCritical_off_allKernels
