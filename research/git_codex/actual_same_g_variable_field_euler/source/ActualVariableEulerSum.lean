import ActualVariableEulerSplit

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

/-- A sum of the TRUE variable physical derivatives on the REAL hit set.
Only after differentiating both summands is it reindexed by the genuine
zero/offdiagonal equivalence and the existing real constant-delta total. -/
theorem actual_variable_native_total (A : VariableFieldConstraints D h δ)
    (V : VariablePushOffCollisionData D h δ)
    (N : GlobalSignedHitData D δ A.delta_small A.delta_nonzero)
    (hfree : G.jets.free.H = G.H) (hh : ContDiff ℝ ∞ h)
    (hZ : (zeroSource unitDisk h).Finite) :
    actualVariableHitTotal G h = ComplexNormalIndex.normalIndex 1 h +
      (letI : Fintype P.representatives := P.representatives_finite.fintype
       2 * ∑ i : P.representatives, originalNativeTag G i) := by
  classical
  let : Fintype P.representatives := P.representatives_finite.fintype
  let : Fintype (zeroSource unitDisk h) := hZ.fintype
  let : Fintype (globalSourceHits G δ) := (D.source_finite δ A.delta_small A.delta_nonzero).fintype
  let : Fintype (variableSourceHits G h) := (V.source_finite hZ).fintype
  let e := sourceSplitEquiv A V
  have hDiag : ∀ z : zeroSource unitDisk h,
      nativeSign (actualVariableHitOperator G h (e (Sum.inl z))) =
        ComplexNormalIndex.zeroSign h z.val := by
    intro z
    rw [sourceSplitEquiv_inl]
    change nativeSign (actualVariableHitOperator G h
      ⟨(z.val,z.val),(zeroVariableHit G h z).property⟩) = _
    rw [actual_operator_diagonal hfree hh z.val z.property]
    rfl
  have hFixed : ∀ q : globalSourceHits G δ,
      nativeSign (actualVariableHitOperator G h (e (Sum.inr q))) =
        nativeSign (hitNativeOperator G δ N.operators N.hitEquiv q) := by
    intro q
    rw [sourceSplitEquiv_inr]
    exact congrArg nativeSign (actual_operator_fixed A hh N q (fixedVariableHit A V q).property)
  have hReindex : actualVariableHitTotal G h =
      (∑ z : zeroSource unitDisk h, ComplexNormalIndex.zeroSign h z.val) +
      globalHitNativeSum D δ A.delta_small A.delta_nonzero N.operators N.hitEquiv := by
    unfold actualVariableHitTotal
    rw [finsum_eq_sum_of_fintype]
    calc
      _ = ∑ a : (zeroSource unitDisk h) ⊕ (globalSourceHits G δ),
          nativeSign (actualVariableHitOperator G h (e a)) := (e.sum_comp _).symm
      _ = (∑ z : zeroSource unitDisk h, ComplexNormalIndex.zeroSign h z.val) +
          (∑ q : globalSourceHits G δ,
            nativeSign (hitNativeOperator G δ N.operators N.hitEquiv q)) := by
        rw [Fintype.sum_sum_type]
        exact congrArg₂ (fun a b : ℤ => a+b)
          (Finset.sum_congr rfl (fun z _ => hDiag z))
          (Finset.sum_congr rfl (fun q _ => hFixed q))
      _ = _ := rfl
  have hIndex : (∑ z : zeroSource unitDisk h, ComplexNormalIndex.zeroSign h z.val) =
      ComplexNormalIndex.normalIndex 1 h := by
    change (∑ z : zeroSource unitDisk h, ComplexNormalIndex.zeroSign h z.val) =
      ∑ᶠ z : zeroSource unitDisk h, ComplexNormalIndex.zeroSign h z.val
    exact (finsum_eq_sum_of_fintype _).symm
  exact hReindex.trans (by rw [hIndex,N.total])

end Poincare4D.ActualSameGVariableFieldEuler
#print axioms Poincare4D.ActualSameGVariableFieldEuler.actual_variable_native_total
