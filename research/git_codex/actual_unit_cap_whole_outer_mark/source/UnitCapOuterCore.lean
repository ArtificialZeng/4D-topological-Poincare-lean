import UnitCapOuterTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapWholeOuterMark
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification
open ActualWholeFiniteCutComparison ActualLocalSignedQuotient
open ActualOriginalFiniteSourceFootNormalization

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap disk}
  {G : CompatiblePlumbingData cap disk P} {a r : ℝ} {ha : CutRadius G a}
  {n : ℕ} {κ : P.representatives ≃ Fin n} {sign : Fin n → Bool}
  {R : RealizedCut G a r ha}

theorem unitBoundary_frontier (θ : Circle) (w : closedBall (0:ℂ) (r/2)) :
    (unitBoundaryParameter θ w).val.1 ∈ frontier disk := by
  simp [unitBoundaryParameter,disk,frontier_closedBall]

/-- Full source-circle and full closed normal-disk formula on the SAME cut.
The conjugation is forced by the actual planar source-normalization producer. -/
theorem wholeOuterFormula (D : UnitWholeCutData cap P G a r ha n κ sign R)
    (θ : Circle) (w : closedBall (0:ℂ) (r/2)) :
    realizedMap R D.comparison.equiv
      (FiniteKinkPlumbing.outerMark sign (reflectedStandardOuter n D.χ D.normal_radius θ w))=
      G.H (unitBoundaryParameter θ w).val := by
  let p := originalBoundaryOutside G ha (unitBoundaryParameter θ w) (unitBoundary_frontier θ w)
  have hp : D.outside p=FiniteKinkPorts.outerMark
      (reflectedStandardOuter n D.χ D.normal_radius θ w) := by
    apply Prod.ext
    · apply Subtype.ext
      have h := congrArg Subtype.val (D.outside_formula p).1
      exact h.trans ((D.sourceNormalization.outside_eq p.1).trans
        (D.sourceNormalization.exterior θ))
    · apply Subtype.ext
      exact (D.outside_formula p).2
  change realizedMap R D.comparison.equiv
    (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark
      (reflectedStandardOuter n D.χ D.normal_radius θ w)))=_
  rw [←hp]
  exact D.comparison.frontier (unitBoundaryParameter θ w) (unitBoundary_frontier θ w)

def withWholeOuterMark (D : UnitWholeCutData cap P G a r ha n κ sign R) :
    UnitWholeOuterMarkData cap P G a r ha n κ sign R where
  toUnitWholeCutData := D
  outer_eq := wholeOuterFormula D

theorem unitWholeOuterMarkTarget_holds : unitWholeOuterMarkTarget := by
  intro X _ _ _ _ cap P G n κ a r ha hr hra sign hSwap R
  obtain ⟨D⟩ := unitWholeCutTarget_holds X cap P G n κ a r ha hr hra sign hSwap R
  exact ⟨withWholeOuterMark D⟩

theorem unitWholeOuterInsideOpenTarget_holds : unitWholeOuterInsideOpenTarget := by
  intro X _ _ _ _ cap P G U hU hImage n κ sign hSwap rmax hrmax
  obtain ⟨a,r,ha,hr,hrr,hhalf,R,hRU,⟨D⟩⟩ :=
    unitWholeCutInsideOpenTarget_holds X cap P G U hU hImage n κ sign hSwap rmax hrmax
  exact ⟨a,r,ha,hr,hrr,hhalf,R,hRU,⟨withWholeOuterMark D⟩⟩

end Poincare4D.ActualUnitCapWholeOuterMark
#print axioms Poincare4D.ActualUnitCapWholeOuterMark.unitWholeOuterInsideOpenTarget_holds
