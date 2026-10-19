import TwoCommonCriticalTraces

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.TwoCommonCriticalAttachments
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open OrderedInteriorSlabs NativeCriticalAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N} {c₁ c₂ η₁ η₂ : ℝ}
variable (A₁ : JointRoundings F c₁ η₁) (A₂ : JointRoundings F c₂ η₂)
  (J₁ : A₁.cut.adjunction≃ₜSublevelSpace g (c₁+A₁.b/4))
  (R : RegularTransport U g (c₁+A₁.b/4) (c₂-A₂.b/4))

variable (J₂ : A₂.cut.adjunction≃ₜSublevelSpace g (c₂+A₂.b/4))

/-- The minimum of the three actual relative cuts. No free empty cutoff
is chosen: the two original rounding widths and the actual regular flow supply it. -/
def twoCommonDeepCut : ℝ := min (c₁-A₁.b) (min R.depth (c₂-A₂.b))

theorem twoCommonDeepCut_lt_first_lower :
    twoCommonDeepCut A₁ A₂ R<c₁-A₁.cut.δ := by
  rw [A₁.cut_eq]
  have h := min_le_left (c₁-A₁.b) (min R.depth (c₂-A₂.b))
  change min (c₁-A₁.b) (min R.depth (c₂-A₂.b))<c₁-A₁.b/4
  linarith [A₁.positive]

/-- The original first lower copy is fixed all the way through both real
critical-value quotients and the actual intervening regular transport. -/
theorem twoCommonUpper_deep_first_lower
    (h₁ : ∀x : A₁.cut.lowerSet, g x.val≤c₁-A₁.b → (J₁ (A₁.cut.lowerCopy x)).val=x.val)
    (h₂ : ∀x : A₂.cut.lowerSet, g x.val≤c₂-A₂.b → (J₂ (A₂.cut.lowerCopy x)).val=x.val)
    (x : A₁.cut.lowerSet) (hx : g x.val≤twoCommonDeepCut A₁ A₂ R) :
    (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂
      (firstCopy A₁ A₂ J₁ R (A₁.cut.lowerCopy x))).val=x.val := by
  have hxc₁ : g x.val≤c₁-A₁.b := hx.trans (min_le_left _ _)
  have hxR : g x.val≤R.depth := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxc₂ : g x.val≤c₂-A₂.b := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprev : (previousRealization A₁ A₂ J₁ R (A₁.cut.lowerCopy x)).val=x.val := by
    rw [previousRealization_point,h₁ x hxc₁,R.fixed_below x.val hxR]
  rw [twoCommonUpper_first]
  exact (h₂ _ (by rw [hprev]; exact hxc₂)).trans hprev

theorem twoCommonUpper_inverse_deep
    (h₁ : ∀x : A₁.cut.lowerSet, g x.val≤c₁-A₁.b → (J₁ (A₁.cut.lowerCopy x)).val=x.val)
    (h₂ : ∀x : A₂.cut.lowerSet, g x.val≤c₂-A₂.b → (J₂ (A₂.cut.lowerCopy x)).val=x.val)
    (y : SublevelSpace g (c₂+A₂.b/4)) (hy : g y.val≤twoCommonDeepCut A₁ A₂ R) :
    ∃hx : g y.val≤c₁-A₁.cut.δ,
      (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂).symm y=
        firstCopy A₁ A₂ J₁ R (A₁.cut.lowerCopy ⟨y.val,hx⟩) := by
  have hx : g y.val≤c₁-A₁.cut.δ := hy.trans (twoCommonDeepCut_lt_first_lower A₁ A₂ R).le
  refine ⟨hx,?_⟩
  apply (twoCommonUpperHomeomorph A₁ A₂ J₁ R J₂).injective
  rw [Homeomorph.apply_symm_apply]
  exact (Subtype.ext (twoCommonUpper_deep_first_lower A₁ A₂ J₁ R J₂ h₁ h₂ ⟨y.val,hx⟩ hy)).symm

end Poincare4D.TwoCommonCriticalAttachments
