import H3OriginalLensFillingRaw
import H3OriginalSheetPair
import H3OriginalCircleNullity
import RetainedWhitneyLensFillingCore

noncomputable section
set_option autoImplicit false

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.WhitneyBoundaryCircle (firstHalf secondHalf)
open Poincare4D.ActualRetainedWhitneyLensFilling (retainedWhitneyLensFillingTarget_holds)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

private def intervalTime (s : ℝ) : unitInterval :=
  ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem intervalTime_eq (t : unitInterval) : intervalTime t.val = t := by
  apply Subtype.ext
  change max 0 (min 1 t.val) = t.val
  rw [min_eq_right t.property.2, max_eq_right t.property.1]

/-- The retained lens upper edge runs from the first hit to the second.
The already selected ascending half of the circle runs in the opposite direction. -/
theorem physicalCircle_retained_half_reads (B : BSystem T i) (p : SheetPair B.signs) :
    (∀ t : unitInterval, physicalCircle p (firstHalf t) = B.d p.k (p.dArc t)) ∧
    (∀ t : unitInterval, physicalCircle p (secondHalf t) =
      B.a p.j (p.aArc (unitInterval.symm t))) := by
  have H := physicalCircle_holds p (original_descending_embedding B p.k).isEmbedding
    (original_ascending_embedding B p.j).isEmbedding
  constructor
  · intro t
    let s : unitInterval := ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
    exact (H.interval_read s).trans (H.d_half t)
  · intro t
    let u := unitInterval.symm t
    let s : unitInterval := ⟨(u.val + 1) / 2,
      by constructor <;> linarith [u.property.1, u.property.2]⟩
    have hs : secondHalf t = ((s.val : ℝ) : loopCircle) := by
      apply congrArg (fun a : ℝ => (a : loopCircle))
      change 1 - t.val / 2 = (1 - t.val + 1) / 2
      ring
    rw [hs]
    exact (H.interval_read s).trans (H.a_half u)

/-- Fill the actual original N7 circle, retaining both pointwise lens-edge reads. -/
theorem originalLensFilling_holds (B : BSystem T i) (p : SheetPair B.signs) :
    originalLensFillingTarget B p := by
  obtain ⟨_, _, _, _, _, _, _, hNull⟩ := originalCircleNullity_holds B p
  obtain ⟨hD, hA⟩ := physicalCircle_retained_half_reads B p
  let d : ℝ → T.N i 7 := fun t => B.d p.k (p.dArc (intervalTime t))
  let a : ℝ → T.N i 7 := fun t => B.a p.j (p.aArc (unitInterval.symm (intervalTime t)))
  have hd (t : unitInterval) : physicalCircle p (firstHalf t) = d t.val := by
    simpa only [d, intervalTime_eq] using hD t
  have ha (t : unitInterval) : physicalCircle p (secondHalf t) = a t.val := by
    simpa only [a, intervalTime_eq] using hA t
  obtain ⟨χ, D, F, hχ, hBoundary, hF, hDesc, hAsc⟩ :=
    retainedWhitneyLensFillingTarget_holds (T.N i 7) d a (physicalCircle p) hNull hd ha
  exact ⟨χ, D, F, hχ, hBoundary, hF,
    fun t => by simpa only [d, intervalTime_eq] using hDesc t,
    fun t => by simpa only [a, intervalTime_eq] using hAsc t⟩

end Poincare4D.H3.OriginalSheetPair
