import ActualVariableEulerTranslation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariableFieldEuler
open Set Function Filter Metric Topology
open scoped Manifold ContDiff BigOperators
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs ActualDoublePointNormalForm ActualNormalTransition
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariablePushOffDiagonal

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  {G : CompatiblePlumbingData cap unitDisk P} {D : SameGGlobalPushOffData G}
  {h : ℂ → ℂ} {δ : ℂ}

/-- Consume the already proved true variable diagonal chain rule. Both
physical-map aliases are definitionally the SAME map, with proof-irrelevant
membership/equality witnesses; no model diagonal operator is substituted. -/
theorem actual_operator_diagonal (hfree : G.jets.free.H = G.H)
    (hh : ContDiff ℝ ∞ h) (z : ℂ) (hz : z ∈ zeroSource unitDisk h)
    (hq : (z,z) ∈ variableSourceHits G h) :
    actualVariableHitOperator G h ⟨(z,z),hq⟩ = (fderiv ℝ h z).toLinearMap := by
  have hd : DifferentiableAt ℝ h z := hh.contDiffAt.differentiableAt (by simp)
  change diagonalNativeOperator G h z hz.1 (variable_physical G h z hz.1 hz.2) = _
  exact variable_diagonal_operator G hfree h z hz.1 hd hz.2

/-- The TRUE derivative of fieldPush is connected to the shifted constant
left operator through eventual equality and real source translation. Actual
tangent transport is retained on both sides before its vector equation. -/
theorem actual_operator_left (A : VariableFieldConstraints D h δ)
    (hh : ContDiff ℝ ∞ h) (i : P.representatives) (hz : leftBase G i δ ∈ unitDisk)
    (he : leftPush G i δ (leftOffset G i δ) = cap (leftBase G i δ))
    (hq : indexedSourcePair G δ (i,false) ∈ variableSourceHits G h) :
    actualVariableHitOperator G h ⟨indexedSourcePair G δ (i,false),hq⟩ =
      leftNativeOperator G i δ hz he := by
  apply LinearMap.ext
  intro v
  change actualNormalRead G (leftBase G i δ) hz
      (Submodule.Quotient.mk (tangentTransport hq.2.2.symm
        (mfderiv IPlane JFour (fieldPush G h) (i.val.val.1+leftOffset G i δ) v))) =
    actualNormalRead G (leftBase G i δ) hz
      (Submodule.Quotient.mk (tangentTransport he
        (mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ) v)))
  rw [transport_apply,transport_apply]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) =>
    actualNormalRead G (leftBase G i δ) hz (Submodule.Quotient.mk w))
    (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v)
      (variable_left_derivative A hh i))

theorem actual_operator_right (A : VariableFieldConstraints D h δ)
    (hh : ContDiff ℝ ∞ h) (i : P.representatives) (hz : rightBase G i δ ∈ unitDisk)
    (he : rightPush G i δ (rightOffset G i δ) = cap (rightBase G i δ))
    (hq : indexedSourcePair G δ (i,true) ∈ variableSourceHits G h) :
    actualVariableHitOperator G h ⟨indexedSourcePair G δ (i,true),hq⟩ =
      rightNativeOperator G i δ hz he := by
  apply LinearMap.ext
  intro v
  change actualNormalRead G (rightBase G i δ) hz
      (Submodule.Quotient.mk (tangentTransport hq.2.2.symm
        (mfderiv IPlane JFour (fieldPush G h) (i.val.val.2+rightOffset G i δ) v))) =
    actualNormalRead G (rightBase G i δ) hz
      (Submodule.Quotient.mk (tangentTransport he
        (mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ) v)))
  rw [transport_apply,transport_apply]
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) =>
    actualNormalRead G (rightBase G i δ) hz (Submodule.Quotient.mk w))
    (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v)
      (variable_right_derivative A hh i))

/-- At an actual fixed off-diagonal source pair, read the TRUE variable
physical derivative and only THEN identify it with the already proved
constant-delta operator selected by the real global inverse label. -/
theorem actual_operator_fixed (A : VariableFieldConstraints D h δ)
    (hh : ContDiff ℝ ∞ h)
    (N : GlobalSignedHitData D δ A.delta_small A.delta_nonzero)
    (q : globalSourceHits G δ) (hq : q.val ∈ variableSourceHits G h) :
    actualVariableHitOperator G h ⟨q.val,hq⟩ =
      hitNativeOperator G δ N.operators N.hitEquiv q := by
  obtain ⟨⟨i,b⟩,rfl⟩ := N.hitEquiv.surjective q
  cases b
  · have hi := N.hit_equiv_val (i,false)
    have hidx : indexedSourcePair G δ (i,false) ∈ variableSourceHits G h := hi ▸ hq
    have hEq : (⟨(N.hitEquiv (i,false)).val,hq⟩ : variableSourceHits G h) =
        ⟨indexedSourcePair G δ (i,false),hidx⟩ := Subtype.ext hi
    rw [hEq,actual_operator_left A hh i (N.operators i).left_mem (N.operators i).left_eq hidx]
    exact (hitNativeOperator_left δ N.operators N.hitEquiv i
      (N.operators i).left_mem (N.operators i).left_eq).symm
  · have hi := N.hit_equiv_val (i,true)
    have hidx : indexedSourcePair G δ (i,true) ∈ variableSourceHits G h := hi ▸ hq
    have hEq : (⟨(N.hitEquiv (i,true)).val,hq⟩ : variableSourceHits G h) =
        ⟨indexedSourcePair G δ (i,true),hidx⟩ := Subtype.ext hi
    rw [hEq,actual_operator_right A hh i (N.operators i).right_mem (N.operators i).right_eq hidx]
    exact (hitNativeOperator_right δ N.operators N.hitEquiv i
      (N.operators i).right_mem (N.operators i).right_eq).symm

end Poincare4D.ActualSameGVariableFieldEuler
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actual_operator_diagonal
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actual_operator_left
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actual_operator_right
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actual_operator_fixed
