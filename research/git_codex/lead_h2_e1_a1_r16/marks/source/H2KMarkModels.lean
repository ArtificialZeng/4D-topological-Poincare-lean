import H2KMarkRidgeRead
import H2KMarkPlanar
import H2KZeroRidge

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def markYModel {r : ℝ} (hr : 0 < r) (same : Bool) : CutRole → Set (ℝ × ℝ)
  | .first => if same then markChamfer r true else markBevel r true
  | .middle => if same then markSlit hr false else markBevel r false
  | .finish => ∅

def markQModel {r : ℝ} (hr : 0 < r) (same : Bool) : CutRole → Set (ℝ × ℝ)
  | .first => ∅
  | .middle => if same then markSlit hr true else markBevel r true
  | .finish => if same then markChamfer r false else markBevel r false

theorem joint_ridge_models (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (i : ℕ) (j : Bool × CutRole) (hn : 0 < cutIndex O i j.2) :
    let J := chosenBox O i j hn
    let d := fun x => (J.depths.cut x,ridgeDepth O i j.1 x)
    ∀ x ∈ J.localBox.region,
      (x ∈ ((jointLayout O B X).Yplus i).carrier ↔
        d x ∈ markYModel J.radius_pos (sameMark O i j) j.2) ∧
      (x ∈ ((jointLayout O B X).Qplus i).carrier ↔
        d x ∈ markQModel J.radius_pos (sameMark O i j) j.2) := by
  dsimp only
  intro x hx
  let J := chosenBox O i j hn
  have h := joint_ridge_read O B X i j hn x hx
  have htrue (z : ℝ × ℝ) : z ∈ markQuadrant true ↔ 0 ≤ z.2 ∧ 0 ≤ z.1 := Iff.rfl
  have hfalse (z : ℝ × ℝ) : z ∈ markQuadrant false ↔ 0 ≤ z.2 ∧ z.1 ≤ 0 := by
    exact and_congr_right fun _ => neg_nonneg
  have y0 : yCutModel .first = markQuadrant true := Set.ext fun p => (htrue p).symm
  have y1 : yCutModel .middle = markQuadrant false := Set.ext fun p => (hfalse p).symm
  have q1 : qCutModel .middle = markQuadrant true := Set.ext fun p => (htrue p).symm
  have q2 : qCutModel .finish = markQuadrant false := Set.ext fun p => (hfalse p).symm
  rcases j with ⟨b,k⟩
  cases k
  · rw [y0] at h
    cases hm : sameMark O i (b,.first) <;>
      simpa only [profileFor,hm,ite_true,ite_false,Bool.false_eq_true,qCutModel,
        markYModel,markQModel,image_empty,mark_diagonal_pos,mark_swapped_bevel] using h
  · rw [y1,q1] at h
    cases hm : sameMark O i (b,.middle) <;>
      simpa only [profileFor,hm,ite_true,ite_false,Bool.false_eq_true,
        markYModel,markQModel,mark_swapped_slit,mark_swapped_bevel] using h
  · rw [q2] at h
    cases hm : sameMark O i (b,.finish) <;>
      simpa only [profileFor,hm,ite_true,ite_false,Bool.false_eq_true,yCutModel,
        markYModel,markQModel,image_empty,mark_diagonal_neg,mark_swapped_bevel] using h

theorem joint_zero_middle_positive (O : AnchoredOutput seed) :
    0 < cutIndex O 0 .middle :=
  Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 0).1

theorem joint_zero_middle_cross (O : AnchoredOutput seed) :
    sameMark O 0 (false,.middle) = false := by
  have hzero := first_zero_of_e1R2 (canonical_selection O)
  have hs : lowerSide (canonicalWindows O) 0 = .bottom := by rw [lowerSide,hzero]; decide
  simp [sameMark,endSide,hs]

/-- The old bad Q corner has been replaced by two genuine vertices of
the bevel section. Both vertices are present in the chosen physical box. -/
theorem joint_zero_q_bevel_vertices (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    let j : Bool × CutRole := (false,.middle)
    let J := chosenBox O 0 j (joint_zero_middle_positive O)
    let d := fun x => (J.depths.cut x,ridgeDepth O 0 j.1 x)
    ∀ p ∈ ({(0,J.radius),(J.radius,0)} : Set (ℝ × ℝ)),
      ∃ x ∈ J.localBox.region, x ∈ ((jointLayout O B X).Qplus 0).carrier ∧ d x = p := by
  dsimp only
  intro p hp
  let j : Bool × CutRole := (false,.middle)
  let J := chosenBox O 0 j (joint_zero_middle_positive O)
  have hscale : J.radius < J.scale := by linarith [J.radius_pos,J.radius_small]
  have hz : (0:ℝ) ∈ Ioo (-J.scale) J.scale := ⟨by linarith [J.scale_pos],J.scale_pos⟩
  have hr : J.radius ∈ Ioo (-J.scale) J.scale := ⟨by linarith [J.radius_pos,J.scale_pos],hscale⟩
  have hbox : p ∈ depthBox J.scale := by
    rcases hp with hp | hp
    · rw [show p = (0,J.radius) from hp]
      exact ⟨hz,hr⟩
    · rw [show p = (J.radius,0) from hp]
      exact ⟨hr,hz⟩
  have hb : p ∈ markBevel J.radius true := by
    rcases hp with hp | hp
    · rw [show p = (0,J.radius) from hp]
      exact ⟨J.radius_pos.le,le_rfl,by simp [markCutInward]⟩
    · rw [show p = (J.radius,0) from hp]
      exact ⟨le_rfl,J.radius_pos.le,by simp [markCutInward]⟩
  obtain ⟨z,hz⟩ := J.localBox.K_nonempty
  obtain ⟨hx,hd⟩ := J.localBox.fromCore z hz p hbox
  refine ⟨_,hx,?_,hd⟩
  have hread := (joint_ridge_models O B X 0 j (joint_zero_middle_positive O) _ hx).2
  change (_ ∈ _) ↔ _ at hread
  apply hread.2
  change (J.depths.cut _,ridgeDepth O 0 j.1 _) ∈ _
  rw [hd]
  exact (show p ∈ markQModel J.radius_pos (sameMark O 0 j) j.2 by
    simpa only [j,joint_zero_middle_cross,markQModel,ite_false,Bool.false_eq_true] using hb)

end Poincare4D.H2K
