import OriginalCutContinuousInverse
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCutPresentation
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

theorem cut_to_global_cover (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (p : LocalSources G a r ⊕ Outside G a r) :
    cutToGlobal G r ha (coverCut G r ha p)=Quotient.mk _ (coverParameter G a r p) := by
  cases p <;> rfl

theorem cut_to_global_parameter_inverse (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (p : CompactParameters S r) :
    cutToGlobal G r ha (parameterToCut G r ha p)=Quotient.mk _ p :=
  (cut_to_global_cover G r ha (chosenCover G a r p)).trans
    (congrArg (Quotient.mk _) (chosenCover_parameter G a r p))

theorem global_to_cut_cover_inverse (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ)
    (ha : CutRadius G a) (hc : Confined G a r) (p : LocalSources G a r ⊕ Outside G a r) :
    globalToCut G r ha hc (cutToGlobal G r ha (coverCut G r ha p))=coverCut G r ha p := by
  rw [cut_to_global_cover]
  exact parameter_to_cut_cover G r ha p

theorem global_to_cut_left_inverse (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ)
    (ha : CutRadius G a) (hc : Confined G a r) :
    LeftInverse (globalToCut G r ha hc) (cutToGlobal G r ha) := by
  intro x
  refine Quot.inductionOn x ?_
  intro p
  cases p with
  | inl p =>
    rcases p with ⟨i,p⟩
    refine Quotient.inductionOn p ?_
    intro p
    exact global_to_cut_cover_inverse G r ha hc (Sum.inl ⟨i,p⟩)
  | inr p => exact global_to_cut_cover_inverse G r ha hc (Sum.inr p)

theorem global_to_cut_right_inverse (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ)
    (ha : CutRadius G a) (hc : Confined G a r) :
    RightInverse (globalToCut G r ha hc) (cutToGlobal G r ha) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro p
  exact cut_to_global_parameter_inverse G r ha p

/-- Actual direct continuous inverse, with no Hausdorff assumption on the
original prescribed quotient and no equivalence success supplied. -/
def actualCutHomeomorph (G : CompatiblePlumbingData d S P) (hS : IsCompact S)
    {a : ℝ} (r : ℝ) (ha : CutRadius G a) (hc : Confined G a r) :
    ActualCutAdjunction G r ha ≃ₜ PrescribedPlumbingQuotient G r where
  toFun := cutToGlobal G r ha
  invFun := globalToCut G r ha hc
  left_inv := global_to_cut_left_inverse G r ha hc
  right_inv := global_to_cut_right_inverse G r ha hc
  continuous_toFun := continuous_cut_to_global G r ha
  continuous_invFun := global_to_cut_continuous G hS r ha hc

/-- Exact unchanged FULL original target, with radii from the actual existing
checkpoint and BOTH original pointwise generator laws and whole frontier law. -/
theorem actualOriginalCutPresentationTarget_holds : actualOriginalCutPresentationTarget := by
  intro X _ _ _ _ d S hS P G rmax hrmax
  obtain ⟨a,r,ha,hr,hrr,hc,hL,hO,hLD,hOD,_⟩ := actual_original_cut_checkpoint G rmax hrmax
  exact ⟨a,r,ha,hr,hrr,hc,hL,hO,hOD,hLD,actualCutHomeomorph G hS r ha hc,
    cut_to_global_outside G r ha,cut_to_global_local G r ha,cut_to_global_boundary G r ha⟩

theorem actualOriginalCutInverseTarget_holds : actualOriginalCutInverseTarget :=
  actualOriginalCutPresentationTarget_holds

end Poincare4D.ActualPlumbingCutPresentation
