import ActualVariableEulerOperators

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariableFieldEuler
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariablePushOffDiagonal

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  {G : CompatiblePlumbingData cap unitDisk P} {D : SameGGlobalPushOffData G}
  {h : ℂ → ℂ} {δ : ℂ}

def zeroVariableHit (G : CompatiblePlumbingData cap unitDisk P) (h : ℂ → ℂ)
    (z : zeroSource unitDisk h) : variableSourceHits G h :=
  ⟨(z.val,z.val),z.property.1,z.property.1,by
    change cap z.val = G.H (z.val,h z.val)
    rw [z.property.2,G.zero z.val (G.source_sub z.property.1)]⟩

def fixedVariableHit (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ) (q : globalSourceHits G δ) :
    variableSourceHits G h :=
  ⟨q.val,by
    rw [V.source_exact]
    apply Or.inr
    rw [← D.source_pairs δ A.delta_small A.delta_nonzero]
    exact q.property⟩

def sourceSplitMap (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ) :
    (zeroSource unitDisk h) ⊕ (globalSourceHits G δ) → variableSourceHits G h :=
  Sum.elim (zeroVariableHit G h) (fixedVariableHit A V)

/-- Real injection from the proved disjoint actual zero/offdiagonal source
sets, rather than a freely assigned zero/foot enumeration. -/
theorem sourceSplitMap_injective (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ) : Injective (sourceSplitMap A V) := by
  intro a b he
  cases a with
  | inl z =>
    cases b with
    | inl w =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact congrArg Prod.fst (congrArg Subtype.val he)
    | inr q =>
      have hp : (z.val,z.val) = q.val := congrArg Subtype.val he
      have hq : (z.val,z.val) ∈ range (indexedSourcePair G δ) := by
        rw [hp,← D.source_pairs δ A.delta_small A.delta_nonzero]
        exact q.property
      exact False.elim (disjoint_left.mp V.source_disjoint ⟨z.val,z.property,rfl⟩ hq)
  | inr q =>
    cases b with
    | inl z =>
      have hp : q.val = (z.val,z.val) := congrArg Subtype.val he
      have hq : (z.val,z.val) ∈ range (indexedSourcePair G δ) := by
        rw [← hp,← D.source_pairs δ A.delta_small A.delta_nonzero]
        exact q.property
      exact False.elim (disjoint_left.mp V.source_disjoint ⟨z.val,z.property,rfl⟩ hq)
    | inr q' =>
      apply congrArg Sum.inr
      apply Subtype.ext
      exact congrArg (fun p : variableSourceHits G h => p.val) he

/-- Real surjection uses the complete whole-source variable classification;
no additional off-foot/diagonal exclusion is an input. -/
theorem sourceSplitMap_surjective (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ) : Surjective (sourceSplitMap A V) := by
  intro p
  have hp : p.val ∈ diagonalZeros unitDisk h ∪ range (indexedSourcePair G δ) :=
    V.source_exact.le p.property
  rcases hp with ⟨z,hz,hzp⟩ | hf
  · exact ⟨Sum.inl ⟨z,hz⟩,Subtype.ext hzp⟩
  · let q : globalSourceHits G δ := ⟨p.val,by
      rw [D.source_pairs δ A.delta_small A.delta_nonzero]
      exact hf⟩
    exact ⟨Sum.inr q,Subtype.ext rfl⟩

def sourceSplitEquiv (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ) :
    (zeroSource unitDisk h) ⊕ (globalSourceHits G δ) ≃ variableSourceHits G h :=
  Equiv.ofBijective (sourceSplitMap A V)
    ⟨sourceSplitMap_injective A V,sourceSplitMap_surjective A V⟩

theorem sourceSplitEquiv_inl (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ) (z : zeroSource unitDisk h) :
    sourceSplitEquiv A V (Sum.inl z) = zeroVariableHit G h z := rfl

theorem sourceSplitEquiv_inr (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ) (q : globalSourceHits G δ) :
    sourceSplitEquiv A V (Sum.inr q) = fixedVariableHit A V q := rfl

/-- Nondegeneracy is about the TRUE operator. It follows from regular actual
zeros on one summand and the real shifted native determinants on the other. -/
theorem actual_variable_det_nonzero (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ)
    (N : GlobalSignedHitData D δ A.delta_small A.delta_nonzero)
    (hfree : G.jets.free.H = G.H) (hh : ContDiff ℝ ∞ h)
    (hreg : ∀ z ∈ zeroSource unitDisk h, LinearMap.det (fderiv ℝ h z).toLinearMap ≠ 0) :
    ∀ q, LinearMap.det (actualVariableHitOperator G h q) ≠ 0 := by
  intro q
  obtain ⟨a,rfl⟩ := (sourceSplitEquiv A V).surjective q
  cases a with
  | inl z =>
    rw [sourceSplitEquiv_inl]
    change LinearMap.det (actualVariableHitOperator G h
      ⟨(z.val,z.val),(zeroVariableHit G h z).property⟩) ≠ 0
    rw [actual_operator_diagonal hfree hh z.val z.property]
    exact hreg z.val z.property
  | inr q =>
    rw [sourceSplitEquiv_inr]
    change LinearMap.det (actualVariableHitOperator G h
      ⟨q.val,(fixedVariableHit A V q).property⟩) ≠ 0
    rw [actual_operator_fixed A hh N q (fixedVariableHit A V q).property]
    exact N.hit_det_nonzero q

end Poincare4D.ActualSameGVariableFieldEuler
#print axioms Poincare4D.ActualSameGVariableFieldEuler.sourceSplitEquiv
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actual_variable_det_nonzero
