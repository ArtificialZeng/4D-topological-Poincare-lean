import ActualJointPatch
import CriticalFiberCapture
import OriginalEndKernels

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundaryCriticalCapture

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseSlabCrossing ProperMorseHandleAttachment ProperCobordism ProperJointHandles
open AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch
open Poincare4D.ActualEndRoundingPatch
open Poincare4D.ActualInteriorMorseCorrection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

abbrev E4model := (𝓘(ℝ, Euclidean4))

/-- CP1 (bottom): original critical points of `f₀` at the common value are captured. -/
theorem bottom_critical_mem_allKernels [T2Space P] (A : JointRoundings F c η) (hc : c ∈ Icc u v)
    (x : P) (hx : f₀ x = c) (hcrit : IsCriticalPointAt E4model f₀ x) :
    bottom (U : Set P) x ∈ allKernels A := by
  let p : {p : {x : P // f₀ x ∈ Icc u v ∧ IsCriticalPointAt E4model f₀ x} // f₀ p.val = c} :=
    ⟨⟨x, ⟨by simpa only [hx] using hc, hcrit⟩⟩, hx⟩
  let D := F.bottom.D p.val
  let z : StandardHandle (F.bottom.k p.val) (4 - F.bottom.k p.val) :=
    (⟨(0 : EuclideanSpace ℝ (Fin (F.bottom.k p.val))), by simp [zero_le_one]⟩,
     ⟨(0 : EuclideanSpace ℝ (Fin (4 - F.bottom.k p.val))), by simp [zero_le_one]⟩)
  have hzero : modelHandleMap (F.bottom.hk p.val) (handleHeight D) (handleRadius D) z = 0 := by
    simp only [z, modelHandleMap]
    funext i
    simp [recombine]
  have hχ : closedHandle D z = x := by
    rw [show closedHandle D z = D.χ (modelHandleMap (F.bottom.hk p.val) (handleHeight D)
        (handleRadius D) z) from rfl, hzero, D.map_zero, F.bottom.center p.val]
  refine mem_iUnion.mpr ⟨.inr (.inl p), ?_⟩
  show bottom (U : Set P) x ∈ bottomKernel U D (F.bottom.e p.val) (A.qB p).R₁
  refine ⟨(z, 0), ?_, ?_⟩
  · simp only [parameterKernel, Set.mem_ofPred_eq]
    rw [hzero]
    have hm0 : morseNorm 4 (0 : MorseModel 4) = 0 := by simp [morseNorm]
    rw [hm0]
    simp
    positivity
  · rw [F.bottom.zero p.val z, hχ]

/-- CP1 (top): original critical points of `f₁` at the common value are captured. -/
theorem top_critical_mem_allKernels [T2Space P] (A : JointRoundings F c η) (hc : c ∈ Icc u v)
    (x : U) (hx : f₁ x = c) (hcrit : IsCriticalPointAt E4model f₁ x) :
    top (U : Set P) x ∈ allKernels A := by
  let p : {p : {x : U // f₁ x ∈ Icc u v ∧ IsCriticalPointAt E4model f₁ x} // f₁ p.val = c} :=
    ⟨⟨x, ⟨by simpa only [hx] using hc, hcrit⟩⟩, hx⟩
  let D := F.top.D p.val
  let z : StandardHandle (F.top.k p.val) (4 - F.top.k p.val) :=
    (⟨(0 : EuclideanSpace ℝ (Fin (F.top.k p.val))), by simp [zero_le_one]⟩,
     ⟨(0 : EuclideanSpace ℝ (Fin (4 - F.top.k p.val))), by simp [zero_le_one]⟩)
  have hzero : modelHandleMap (F.top.hk p.val) (handleHeight D) (handleRadius D) z = 0 := by
    simp only [z, modelHandleMap]
    funext i
    simp [recombine]
  have hχ : closedHandle D z = x := by
    rw [show closedHandle D z = D.χ (modelHandleMap (F.top.hk p.val) (handleHeight D)
        (handleRadius D) z) from rfl, hzero, D.map_zero, F.top.center p.val]
  refine mem_iUnion.mpr ⟨.inr (.inr p), ?_⟩
  show top (U : Set P) x ∈ topKernel U D (F.top.e p.val) (A.qT p).R₁
  refine ⟨(z, 0), ?_, ?_⟩
  · simp only [parameterKernel, Set.mem_ofPred_eq]
    rw [hzero]
    have hm0 : morseNorm 4 (0 : MorseModel 4) = 0 := by simp [morseNorm]
    rw [hm0]
    simp
    positivity
  · rw [F.top.zero p.val z, hχ]

/-- CP2 (bottom): off the actual support, the bottom-restricted moving slice has
the baseline derivative on the ORIGINAL end model. -/
theorem jointFunction_bottom_mfderiv_off_allKernels [T2Space P]
    (A : JointRoundings F c η) (x : P) (hx : bottom (U : Set P) x ∉ allKernels A) (s : ℝ) :
    mfderiv E4model 𝓘(ℝ, ℝ) (fun y : P => jointFunction A (bottom (U : Set P) y, s)) x =
      mfderiv E4model 𝓘(ℝ, ℝ) (fun y : P => g (bottom (U : Set P) y)) x := by
  have hclosed : IsClosed (allKernels A) := (allKernels_isCompact A).isClosed
  have heq : (fun y : P => jointFunction A (bottom (U : Set P) y, s)) =ᶠ[𝓝 x]
      (fun y : P => g (bottom (U : Set P) y)) := by
    filter_upwards [((bottom (U : Set P)).continuous.continuousAt).eventually
      (hclosed.isOpen_compl.mem_nhds hx)] with y hy
    exact jointFunction_off_allKernels A (bottom (U : Set P) y) hy s
  exact heq.mfderiv_eq

/-- CP2 (top). -/
theorem jointFunction_top_mfderiv_off_allKernels [T2Space P]
    (A : JointRoundings F c η) (x : U) (hx : top (U : Set P) x ∉ allKernels A) (s : ℝ) :
    mfderiv E4model 𝓘(ℝ, ℝ) (fun y : U => jointFunction A (top (U : Set P) y, s)) x =
      mfderiv E4model 𝓘(ℝ, ℝ) (fun y : U => g (top (U : Set P) y)) x := by
  have hclosed : IsClosed (allKernels A) := (allKernels_isCompact A).isClosed
  have heq : (fun y : U => jointFunction A (top (U : Set P) y, s)) =ᶠ[𝓝 x]
      (fun y : U => g (top (U : Set P) y)) := by
    filter_upwards [((top (U : Set P)).continuous.continuousAt).eventually
      (hclosed.isOpen_compl.mem_nhds hx)] with y hy
    exact jointFunction_off_allKernels A (top (U : Set P) y) hy s
  exact heq.mfderiv_eq

/-- CP3 (bottom): off-support moving-strip noncriticality on an isolated end band. -/
theorem bottom_slice_notCritical_off_allKernels [T2Space P] (A : JointRoundings F c η)
    {a : ℝ} (ha : 0 < a) (hband : Icc (c - a) (c + a) ⊆ Icc u v)
    (hend : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (hisolated : ∀ x : P, f₀ x ∈ Icc (c - a) (c + a) → IsCriticalPointAt E4model f₀ x → f₀ x = c)
    (hsmall : A.b / 4 + 2 * (A.b / 200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : P) (hx : bottom (U : Set P) x ∉ allKernels A)
    (hstrip : |jointFunction A (bottom (U : Set P) x, s) - c + (A.b / 4) * (1 - 2 * s)| ≤
      2 * (A.b / 200)) :
    ¬ IsCriticalPointAt E4model (fun y : P => jointFunction A (bottom (U : Set P) y, s)) x := by
  intro hcrit
  have hgs : jointFunction A (bottom (U : Set P) x, s) = g (bottom (U : Set P) x) :=
    jointFunction_off_allKernels A _ hx s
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
  have hclose : |g (bottom (U : Set P) x) - c| ≤ A.b / 4 + 2 * (A.b / 200) := by
    rw [abs_le]
    exact ⟨by linarith [hstriple.1, ht.1, ht.2], by linarith [hstriple.2, ht.1, ht.2]⟩
  have hba : |f₀ x - c| ≤ a := by
    rw [← hend x]
    exact le_trans hclose hsmall
  have hmem : f₀ x ∈ Icc (c - a) (c + a) := by
    rw [abs_le] at hba
    exact ⟨by linarith [hba.1], by linarith [hba.2]⟩
  have hfun : (fun y : P => g (bottom (U : Set P) y)) = fun y : P => f₀ y := funext hend
  have hderiv := jointFunction_bottom_mfderiv_off_allKernels A x hx s
  have hcritf : IsCriticalPointAt E4model f₀ x := by
    have h0 : mfderiv E4model 𝓘(ℝ, ℝ)
        (fun y : P => jointFunction A (bottom (U : Set P) y, s)) x = 0 := hcrit
    rw [hderiv, hfun] at h0
    exact h0
  have hval : f₀ x = c := hisolated x hmem hcritf
  have hcc : c ∈ Icc u v := hband ⟨by linarith, by linarith⟩
  exact hx (bottom_critical_mem_allKernels A hcc x hval hcritf)

/-- CP3 (top). -/
theorem top_slice_notCritical_off_allKernels [T2Space P] (A : JointRoundings F c η)
    {a : ℝ} (ha : 0 < a) (hband : Icc (c - a) (c + a) ⊆ Icc u v)
    (hend : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (hisolated : ∀ x : U, f₁ x ∈ Icc (c - a) (c + a) → IsCriticalPointAt E4model f₁ x → f₁ x = c)
    (hsmall : A.b / 4 + 2 * (A.b / 200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : U) (hx : top (U : Set P) x ∉ allKernels A)
    (hstrip : |jointFunction A (top (U : Set P) x, s) - c + (A.b / 4) * (1 - 2 * s)| ≤
      2 * (A.b / 200)) :
    ¬ IsCriticalPointAt E4model (fun y : U => jointFunction A (top (U : Set P) y, s)) x := by
  intro hcrit
  have hgs : jointFunction A (top (U : Set P) x, s) = g (top (U : Set P) x) :=
    jointFunction_off_allKernels A _ hx s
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
  have hclose : |g (top (U : Set P) x) - c| ≤ A.b / 4 + 2 * (A.b / 200) := by
    rw [abs_le]
    exact ⟨by linarith [hstriple.1, ht.1, ht.2], by linarith [hstriple.2, ht.1, ht.2]⟩
  have hba : |f₁ x - c| ≤ a := by
    rw [← hend x]
    exact le_trans hclose hsmall
  have hmem : f₁ x ∈ Icc (c - a) (c + a) := by
    rw [abs_le] at hba
    exact ⟨by linarith [hba.1], by linarith [hba.2]⟩
  have hfun : (fun y : U => g (top (U : Set P) y)) = fun y : U => f₁ y := funext hend
  have hderiv := jointFunction_top_mfderiv_off_allKernels A x hx s
  have hcritf : IsCriticalPointAt E4model f₁ x := by
    have h0 : mfderiv E4model 𝓘(ℝ, ℝ)
        (fun y : U => jointFunction A (top (U : Set P) y, s)) x = 0 := hcrit
    rw [hderiv, hfun] at h0
    exact h0
  have hval : f₁ x = c := hisolated x hmem hcritf
  have hcc : c ∈ Icc u v := hband ⟨by linarith, by linarith⟩
  exact hx (top_critical_mem_allKernels A hcc x hval hcritf)

end Poincare4D.ActualBoundaryCriticalCapture


#print axioms Poincare4D.ActualBoundaryCriticalCapture.bottom_critical_mem_allKernels
#print axioms Poincare4D.ActualBoundaryCriticalCapture.top_critical_mem_allKernels

#print axioms Poincare4D.ActualBoundaryCriticalCapture.jointFunction_bottom_mfderiv_off_allKernels
#print axioms Poincare4D.ActualBoundaryCriticalCapture.jointFunction_top_mfderiv_off_allKernels
#print axioms Poincare4D.ActualBoundaryCriticalCapture.bottom_slice_notCritical_off_allKernels
#print axioms Poincare4D.ActualBoundaryCriticalCapture.top_slice_notCritical_off_allKernels
