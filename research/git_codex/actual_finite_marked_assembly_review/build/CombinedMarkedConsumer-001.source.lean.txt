import WholeFiniteCutConsumers
import OuterMark
import Lean

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualFiniteMarkedAssemblyReview
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open ActualWholeFiniteCutComparison ActualOriginalOuterMark
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {P : IsolatedDoublePointPacket d complexLens}
  {G : CompatiblePlumbingData d complexLens P} {a r : ℝ} {ha : CutRadius G a}
  {n : ℕ} {sign : Fin n → Bool}
  {L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign}
  {O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n} {R : RealizedCut G a r ha}

/-- This review consumer eliminates hmark using the actual same-e root producer;
the source room/base producers remain explicit genuine inputs. -/
theorem combined_original_outer_mark
    (C : WholeFiniteCutComparison G a r ha n sign L O R)
    (h : complexLens ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
    (hl : ∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val)
    (hu : ∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (χ : ℂ ≃ₜ ℂ)
    (hB : χ '' closedBall (0:ℂ) (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius)
    (hO : ∀ p, (O p).1.val = (h p.1.val).val ∧ (O p).2.val = χ p.2.val)
    (θ : Circle) (w : closedBall (0:ℂ) (r/2)) :
    realizedMap R C.equiv
      (FiniteKinkPlumbing.outerMark sign (standardOuter n χ hB θ w)) =
      G.H (boundaryParameter e θ w).val := by
  obtain ⟨hp,hmark⟩ := originalOuterMarkTarget_holds
    X d P G n a r ha h hl hu e he χ hB O hO θ w
  change realizedMap R C.equiv
    (FiniteKinkPlumbing.outsideInclusion sign
      (FiniteKinkPorts.outerMark (standardOuter n χ hB θ w))) = _
  rw [←hmark]
  exact C.frontier (boundaryParameter e θ w) hp

#print axioms combined_original_outer_mark
#print axioms Poincare4D.ActualWholeFiniteCutComparison.transportedWholeFiniteCutTarget_holds
#print axioms Poincare4D.ActualWholeFiniteCutComparison.all_original_parameters_realized
#print axioms Poincare4D.ActualWholeFiniteCutComparison.all_original_zero_parameters
#print axioms Poincare4D.ActualOriginalOuterMark.originalOuterMarkTarget_holds
#print axioms Poincare4D.ActualOriginalOutsideTransport.outsideTransportTarget_holds
end Poincare4D.ActualFiniteMarkedAssemblyReview

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden review declaration {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard review axioms {n}: {axs}"
      count := count+1
      liftIO <| IO.println s!"REVIEW_OWNED\t{n}\t{axs}"
  if count == 0 then throwError "No review consumer checked"
  liftIO <| IO.println s!"COMBINED_ORIGINAL_FULL_OUTER_MARK_STD3_SAFETY_PASS\t{count}"
