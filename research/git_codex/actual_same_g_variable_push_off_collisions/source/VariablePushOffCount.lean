import VariablePushOffClassification

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffCollisions
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGPushOffCells

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}
  {G : CompatiblePlumbingData cap S P} {D : SameGGlobalPushOffData G}
  {h : ℂ → ℂ} {δ : ℂ}

theorem diagonalZeros_count (S : Set ℂ) (h : ℂ → ℂ) :
    (diagonalZeros S h).ncard = (zeroSource S h).ncard := by
  apply ncard_image_of_injective
  intro u v he
  exact congrArg Prod.fst he

theorem variable_source_finite (A : VariableFieldConstraints D h δ)
    (hZ : (zeroSource S h).Finite) : (variableSourceHits G h).Finite := by
  rw [variable_source_exact_fixed A]
  exact (hZ.image (fun u : ℂ => (u,u))).union
    (D.source_finite δ A.delta_small A.delta_nonzero)

theorem variable_physical_finite (A : VariableFieldConstraints D h δ)
    (hZ : (zeroSource S h).Finite) : (variablePhysicalHits G h).Finite := by
  rw [variable_physical_exact A]
  exact (hZ.image cap).union (D.physical_finite δ A.delta_small A.delta_nonzero)

/-- Actual source-pair cardinality. Diagonal and fixed off-diagonal hit sets
are proved disjoint; no successful numerical count is assumed. -/
theorem variable_source_count (A : VariableFieldConstraints D h δ)
    (hZ : (zeroSource S h).Finite) :
    (variableSourceHits G h).ncard = (zeroSource S h).ncard + 2 * Nat.card P.representatives := by
  calc
    _ = (diagonalZeros S h).ncard + (globalSourceHits G δ).ncard := by
      rw [variable_source_exact_fixed A]
      exact ncard_union_eq (variable_source_disjoint_fixed A)
        (hZ.image (fun u : ℂ => (u,u))) (D.source_finite δ A.delta_small A.delta_nonzero)
    _ = _ := by rw [diagonalZeros_count,D.source_count δ A.delta_small A.delta_nonzero]

/-- Actual PHYSICAL cardinality needs the proved zero-source cap injection
and actual physical separation. It is not inferred just from a source count. -/
theorem variable_physical_count (A : VariableFieldConstraints D h δ)
    (hZ : (zeroSource S h).Finite) :
    (variablePhysicalHits G h).ncard = (zeroSource S h).ncard + 2 * Nat.card P.representatives := by
  calc
    _ = (cap '' zeroSource S h).ncard + (globalPhysicalHits G δ).ncard := by
      rw [variable_physical_exact A]
      exact ncard_union_eq (variable_physical_disjoint A) (hZ.image cap)
        (D.physical_finite δ A.delta_small A.delta_nonzero)
    _ = _ := by
      rw [(zero_cap_injective A).ncard_image,D.physical_count δ A.delta_small A.delta_nonzero]

end Poincare4D.ActualSameGVariablePushOffCollisions
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_finite
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_finite
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_count
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_count
