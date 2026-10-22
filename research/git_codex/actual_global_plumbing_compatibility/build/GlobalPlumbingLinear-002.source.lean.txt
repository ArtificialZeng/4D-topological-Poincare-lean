import GlobalPlumbingTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingCompatibility
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

/-- Any actual invertible full coordinate jet that fixes the source axis
has an invertible normal block. The blocks are COMPUTED from that jet. -/
theorem triangular_of_axis_fixing (M : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (hM : ∀ u : ℂ, M (u,0)=(u,0)) :
    ∃ T : TriangularChange, T.Lambda=M ∧
      (∀ w : ℂ, T.A w=(M (0,w)).1) ∧
      (∀ w : ℂ, T.B w=(M (0,w)).2) := by
  let A : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    (M.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  let B : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (M.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  have hformula : ∀ u w : ℂ, M (u,w)=(u+A w,B w) := by
    intro u w
    have hsplit : (u,w)=(u,0)+(0,w) := by ext <;> simp
    rw [hsplit,map_add,hM]
    ext <;> simp [A,B]
  have hB : Bijective B := by
    constructor
    · intro w v heq
      have hnorm : M (A v,w)=M (A w,v) := by
        rw [hformula,hformula,heq]
        congr 1
        exact add_comm _ _
      exact congrArg Prod.snd (M.injective hnorm)
    · intro w
      obtain ⟨p,hp⟩ := M.surjective (0,w)
      refine ⟨p.2,?_⟩
      have hs := congrArg Prod.snd hp
      rw [hformula] at hs
      exact hs
  let E := (LinearEquiv.ofBijective B.toLinearMap hB).toContinuousLinearEquiv
  exact ⟨⟨A,E,M,hformula⟩,rfl,fun _=>rfl,fun _=>rfl⟩

/-- The axis is genuinely fixed, not reparametrized or swapped. -/
theorem triangular_axis (T : TriangularChange) (u : ℂ) : T.Lambda (u,0)=(u,0) := by
  rw [T.formula,map_zero,map_zero,add_zero]

/-- The recorded transition is the literal conjugated plumbing swap. -/
theorem transition_formula (L R : TriangularChange) (z : ℂ × ℂ) :
    plumbingTransition L R z=R.Lambda.symm (L.Lambda z).swap := rfl

end Poincare4D.ActualGlobalPlumbingCompatibility
