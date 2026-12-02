import ActualSpineSeamChart

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead
open ActualExplicitSeam (collar)

variable (T : LevelTree) (v : Vertex T 6)
local notation "W" => BranchVertex T v 1

private def glueReal {A B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    (i : A → B) (f : A → X) (g : C(B,ℝ)) (h : C(X,ℝ))
    (hcoh : ∀ a, g (i a) = h (f a)) : C(AdjunctionSpace i f,ℝ) :=
  ⟨Quot.lift (Sum.elim g h) (by
    rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hcoh a
    · exact (hcoh a).symm),
    continuous_adjunction_lift _ _ _ (g.continuous.sumElim h.continuous)⟩

private def parentHeight (w : W) : C(W × I,ℝ) :=
  ⟨fun p => if p.1 = w then 1-(p.2:ℝ) else 0, by
    rw [continuous_prod_of_discrete_left]
    intro k
    by_cases h : k = w
    · simp only [h, ite_true]
      fun_prop
    · simpa only [h, ite_false] using (continuous_const : Continuous fun _ : I => (0:ℝ))⟩

private def childHeight (w : W) : C(W × I,ℝ) :=
  ⟨fun p => if p.1 = w then (p.2:ℝ) else 0, by
    rw [continuous_prod_of_discrete_left]
    intro k
    by_cases h : k = w
    · simpa only [h, ite_true] using (continuous_subtype_val : Continuous (fun t : I => (t:ℝ)))
    · simpa only [h, ite_false] using (continuous_const : Continuous fun _ : I => (0:ℝ))⟩

private def parentHeightGlue (w : W) : C(FirstParentTree T v,ℝ) :=
  glueReal (firstLegTip T v) (firstCombExit T v) (parentHeight T v w)
    (ContinuousMap.const _ 0) (fun k => by
      change (if k = w then 1 - (1:ℝ) else 0) = 0
      simp)

private def childHeightGlue (w : W) : C(FirstChildComplex T v,ℝ) :=
  glueReal (collarArcFoot T v) (innerGraphTip T v) (childHeight T v w)
    (ContinuousMap.const _ 0) (fun k => by
      change (if k = w then (0:ℝ) else 0) = 0
      simp)

/-- A continuous function on the literal finite graph isolating one marked seam
and its two physical arms. -/
def firstSeamHeight (w : W) : C(FirstSuccessorComplex T v,ℝ) :=
  glueReal (firstParentTreeLeaf T v) (firstChildComplexTip T v)
    (parentHeightGlue T v w) (childHeightGlue T v w) (fun k => by
      change (if k = w then (1:ℝ) - 0 else 0) = (if k = w then 1 else 0)
      simp)

def firstSeamGraphPoint (w : W) : FirstSuccessorComplex T v :=
  firstSuccessorCollarCell T v w 1

theorem firstSeamHeight_tip (w : W) : firstSeamHeight T v w (firstSeamGraphPoint T v w) = 1 := by
  change (if w = w then (1:ℝ) else 0) = 1
  simp

def firstSeamParentPoint (w : W) (t : I) : FirstSuccessorComplex T v :=
  firstSuccessorParentCell T v
    (adjunctionCell (firstLegTip T v) (firstCombExit T v) (w,t))

theorem firstSeamParentPoint_val (w : W) (t : I) :
    firstSuccessorComplexMap T v (firstSeamParentPoint T v w t) =
      firstParentArcInBranch T v w t := rfl

theorem firstSeamChildPoint_val (w : W) (t : I) :
    firstSuccessorComplexMap T v (firstSuccessorCollarCell T v w t) =
      firstCollarArc T v w t := rfl

theorem firstSeamHeight_cases (w : W) (c : ℝ) (hc : 0 ≤ c)
    (x : FirstSuccessorComplex T v) (hx : c < firstSeamHeight T v w x) :
    (∃ t : I, c < 1-(t:ℝ) ∧ x = firstSeamParentPoint T v w t) ∨
    (∃ t : I, c < (t:ℝ) ∧ x = firstSuccessorCollarCell T v w t) := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with p | a
    · induction p using Quot.ind with
      | mk p =>
        rcases p with ⟨k,t⟩ | b
        · change c < (if k = w then 1-(t:ℝ) else 0) at hx
          by_cases e : k = w
          · subst k
            simp only [ite_true] at hx
            exact Or.inl ⟨t,hx,rfl⟩
          · simp only [e,ite_false] at hx
            exact (not_lt_of_ge hc hx).elim
        · exact (not_lt_of_ge hc hx).elim
    · induction a using Quot.ind with
      | mk a =>
        rcases a with ⟨k,t⟩ | b
        · change c < (if k = w then (t:ℝ) else 0) at hx
          by_cases e : k = w
          · subst k
            simp only [ite_true] at hx
            exact Or.inr ⟨t,hx,rfl⟩
          · simp only [e,ite_false] at hx
            exact (not_lt_of_ge hc hx).elim
        · exact (not_lt_of_ge hc hx).elim

theorem firstSeam_isolated_open (w : W) (c : ℝ) (hc : c < 1) :
    ∃ U : Set (Branch T v 1), IsOpen U ∧
      firstSuccessorComplexMap T v (firstSeamGraphPoint T v w) ∈ U ∧
      ∀ x : FirstSuccessorComplex T v,
        firstSuccessorComplexMap T v x ∈ U ↔ c < firstSeamHeight T v w x := by
  let V := (firstSeamHeight T v w) ⁻¹' Ioi c
  have hV : IsOpen V := isOpen_Ioi.preimage (firstSeamHeight T v w).continuous
  obtain ⟨U,hU,hEq⟩ := (isClosedEmbedding_firstSuccessorComplexMap T v).isEmbedding.isInducing.isOpen_iff.mp hV
  have he (x : FirstSuccessorComplex T v) : firstSuccessorComplexMap T v x ∈ U ↔
      c < firstSeamHeight T v w x :=
    Set.ext_iff.mp hEq x
  refine ⟨U,hU,(he _).mpr ?_,he⟩
  rw [firstSeamHeight_tip]
  exact hc

end Poincare4D.ActualMitosis
