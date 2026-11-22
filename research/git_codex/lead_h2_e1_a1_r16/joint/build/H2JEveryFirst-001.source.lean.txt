import H2JFirstMotion
import H2JFirstTopMotion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def designatedFirstRidge (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  let n := (canonicalWindows O).first i
  match upperSide (canonicalWindows O) i with
  | .bottom => pushedBottomRidge O i n
  | .top => pushedTopRidge O i n

/-- A proved part of the single correction. This data is only for the
first active cut on the designated upper side. -/
structure FirstRidgeCorrection (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) where
  move : SlabPreservingMotion O B X i
  width : ℝ
  width_pos : 0 < width
  f : W U → ℝ
  f_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f
  support : Set (W U)
  compact : IsCompact support
  fixed : ∀ t x, x ∉ support → move.move (t,x) = x
  covers_ridge : designatedFirstRidge O i ⊆ interior support
  Y_image : (move.finish '' (canonicalY O i).carrier) ∩ interior support =
    {x | 0 ≤ chamfer width (f x,pushedInwardDepth O i (upperSide (canonicalWindows O) i) x)} ∩ interior support
  Z_image : (move.finish '' (canonicalZ O i).carrier) ∩ interior support =
    {x | 0 ≤ chamfer width (f x,pushedInwardDepth O i (upperSide (canonicalWindows O) i) x)} ∩ interior support
  genuine : ∃ x ∈ designatedFirstRidge O i, x ∈ (canonicalY O i).carrier ∧
    x ∉ move.finish '' (canonicalY O i).carrier

/-- All positive indices have the exact first-ridge correction on the
unchanged selected fits. The `genuine` field is witnessed at every index. -/
theorem firstRidgeCorrection_nonempty (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    {i : ℕ} (hi : 0 < i) : Nonempty (FirstRidgeCorrection O B X i) := by
  cases hs : upperSide (canonicalWindows O) i with
  | bottom =>
    obtain ⟨e,hε,M,f,C,hC,hfixed,hf,hR,hY,hZ,hg⟩ := actual_firstBottom_motion O B X i hs
    exact ⟨⟨M,e,hε,f,hf,C,hC,hfixed,
      by simpa only [designatedFirstRidge,hs] using hR,by simpa only [hs] using hY,
      by simpa only [hs] using hZ,by simpa only [designatedFirstRidge,hs] using hg⟩⟩
  | top =>
    obtain ⟨e,hε,M,f,C,hC,hfixed,hf,hR,hY,hZ,hg⟩ :=
      actual_firstTop_motion O B X i (first_positive_index O hi) hs
    exact ⟨⟨M,e,hε,f,hf,C,hC,hfixed,
      by simpa only [designatedFirstRidge,hs] using hR,by simpa only [hs] using hY,
      by simpa only [hs] using hZ,by simpa only [designatedFirstRidge,hs] using hg⟩⟩

def chosenFirstRidge (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) {i : ℕ} (hi : 0 < i) :
    FirstRidgeCorrection O B X i := Classical.choice (firstRidgeCorrection_nonempty O B X hi)

/-- The named family contributes the first-cut motions to a future full
composition. Index zero has no first frontier, so this contribution is identity. -/
def firstCutMotion (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) : SlabPreservingMotion O B X i :=
  if hi : 0 < i then (chosenFirstRidge O B X hi).move else SlabPreservingMotion.identity O B X i

@[simp] theorem firstCutMotion_positive (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    {i : ℕ} (hi : 0 < i) : firstCutMotion O B X i = (chosenFirstRidge O B X hi).move := by
  simp [firstCutMotion,hi]

@[simp] theorem no_designatedFirstRidge_zero (O : AnchoredOutput seed) :
    designatedFirstRidge O 0 = ∅ := by
  have hz := first_zero_of_e1R2 (canonical_selection O)
  rw [designatedFirstRidge,hz]
  split <;> simp [pushedBottomRidge,pushedTopRidge,O.ends.raw.zero]

end Poincare4D.H2J
