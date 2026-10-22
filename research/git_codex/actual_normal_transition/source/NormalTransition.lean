import NormalTransitionTarget

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.ActualNormalTransition
open ActualMorseSphereNormalFraming
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[simp] theorem normalCoordinate_apply (E : (ℂ × ℂ) ≃L[ℝ] V) (z : V) :
    normalCoordinate E z=(E.symm z).2 := rfl
@[simp] theorem normalColumn_apply (E : (ℂ × ℂ) ≃L[ℝ] V) (v : ℂ) :
    normalColumn E v=E (0,v) := rfl
@[simp] theorem normalCoordinate_column (E : (ℂ × ℂ) ≃L[ℝ] V) (v : ℂ) :
    normalCoordinate E (normalColumn E v)=v := by
  simp only [normalCoordinate_apply,normalColumn_apply,E.symm_apply_apply]

/-- The original tangent column really is the same derivative. -/
theorem tangentPart_swap (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V)
    (hE : ∀ u,E (u,0)=A u) : tangentPart (swapSplitting E)=A := by
  apply ContinuousLinearMap.ext
  intro u
  exact hE u

@[simp] theorem normalCoordinate_tangent (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V)
    (hE : ∀ u,E (u,0)=A u) (u : ℂ) : normalCoordinate E (A u)=0 := by
  rw [←hE u,normalCoordinate_apply,E.symm_apply_apply]

theorem normalCoordinate_kernel (A : ℂ →L[ℝ] V) (E : (ℂ × ℂ) ≃L[ℝ] V)
    (hE : ∀ u,E (u,0)=A u) : (normalCoordinate E).ker=A.range := by
  change (normalProjection (swapSplitting E)).ker=A.range
  rw [normalProjection_ker,tangentPart_swap A E hE]

/-- Actual ambient decomposition into the common tangent derivative and
chosen local normal column. -/
theorem actual_tangent_normal_decomposition (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u,E (u,0)=A u) (z : V) :
    z=A (E.symm z).1+normalColumn E (normalCoordinate E z) := by
  rw [normalColumn_apply,normalCoordinate_apply,←hE,←E.map_add]
  have hp : ((E.symm z).1,0)+(0,(E.symm z).2)=E.symm z := by
    ext <;> simp
  rw [hp,E.apply_symm_apply]

/-- Transition formula on every vector, not just on the basis columns. -/
theorem normalCoordinate_change (A : ℂ →L[ℝ] V)
    (E F : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u,E (u,0)=A u)
    (hF : ∀ u,F (u,0)=A u) (z : V) :
    normalCoordinate F z=normalChange E F (normalCoordinate E z) := by
  calc
    normalCoordinate F z=normalCoordinate F
        (A (E.symm z).1+normalColumn E (normalCoordinate E z)) :=
      congrArg (normalCoordinate F) (actual_tangent_normal_decomposition A E hE z)
    _=normalChange E F (normalCoordinate E z) := by
      rw [map_add,normalCoordinate_tangent A F hF,zero_add]
      rfl

@[simp] theorem normalChange_self (E : (ℂ × ℂ) ≃L[ℝ] V) :
    normalChange E E=ContinuousLinearMap.id ℝ ℂ := by
  apply ContinuousLinearMap.ext
  exact normalCoordinate_column E

/-- Literal transition cocycle: normal projections kill precisely the
shared tangent derivative, so no abstract cocycle is assumed. -/
theorem normalChange_cocycle (A : ℂ →L[ℝ] V)
    (E F G : (ℂ × ℂ) ≃L[ℝ] V) (_hE : ∀ u,E (u,0)=A u)
    (hF : ∀ u,F (u,0)=A u) (hG : ∀ u,G (u,0)=A u) :
    (normalChange F G).comp (normalChange E F)=normalChange E G := by
  apply ContinuousLinearMap.ext
  intro v
  exact (normalCoordinate_change A F G hF hG (normalColumn E v)).symm

/-- An actual invertible normal transition, with its literal reverse. -/
def normalChangeEquiv (A : ℂ →L[ℝ] V)
    (E F : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u,E (u,0)=A u)
    (hF : ∀ u,F (u,0)=A u) : ℂ ≃L[ℝ] ℂ where
  toFun := normalChange E F
  invFun := normalChange F E
  map_add' := (normalChange E F).map_add
  map_smul' := (normalChange E F).map_smul
  left_inv := by
    intro v
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
      (normalChange_cocycle A E F E hE hF hE)
    simpa only [ContinuousLinearMap.comp_apply,normalChange_self,ContinuousLinearMap.id_apply] using h
  right_inv := by
    intro v
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
      (normalChange_cocycle A F E F hF hE hF)
    simpa only [ContinuousLinearMap.comp_apply,normalChange_self,ContinuousLinearMap.id_apply] using h
  continuous_toFun := (normalChange E F).continuous
  continuous_invFun := (normalChange F E).continuous

/-- Actual quotient coordinates for the literal normal quotient. -/
def trueNormalQuotientEquiv (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u,E (u,0)=A u) :
    (V ⧸ A.range) ≃ₗ[ℝ] ℂ :=
  (Submodule.quotEquivOfEq A.range (tangentPart (swapSplitting E)).range
    (congrArg (fun L : ℂ →L[ℝ] V => L.range) (tangentPart_swap A E hE)).symm).trans
    (normalQuotientEquiv (swapSplitting E))

@[simp] theorem trueNormalQuotientEquiv_mk (A : ℂ →L[ℝ] V)
    (E : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u,E (u,0)=A u) (z : V) :
    trueNormalQuotientEquiv A E hE (Submodule.Quotient.mk z)=normalCoordinate E z := rfl

/-- Two genuine quotient coordinate maps differ by the same transition
proved on actual ambient normal columns. -/
theorem trueNormalQuotientEquiv_change (A : ℂ →L[ℝ] V)
    (E F : (ℂ × ℂ) ≃L[ℝ] V) (hE : ∀ u,E (u,0)=A u)
    (hF : ∀ u,F (u,0)=A u) (z : V ⧸ A.range) :
    trueNormalQuotientEquiv A F hF z=
      normalChange E F (trueNormalQuotientEquiv A E hE z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ z => exact normalCoordinate_change A E F hE hF z

theorem normalTransitionTarget_holds : normalTransitionTarget := by
  intro V _ _ A E F G hE hF hG
  exact ⟨⟨normalChangeEquiv A E F hE hF,rfl⟩,normalCoordinate_change A E F hE hF,
    normalChange_self E,normalChange_cocycle A E F G hE hF hG,normalCoordinate_kernel A E hE⟩

end Poincare4D.ActualNormalTransition
#print axioms Poincare4D.ActualNormalTransition.normalTransitionTarget_holds
