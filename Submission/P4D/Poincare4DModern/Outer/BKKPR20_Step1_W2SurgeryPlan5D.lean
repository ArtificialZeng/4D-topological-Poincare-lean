import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2LocalEdits5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2CancellationBatch5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite/well-founded sequences of geometric surgery certificates.
The constructor for local edits permits each compact region to contain several
successive handle moves; no uniform bound on the number of handles in a region
is needed by the assembly lemma. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- A well-founded geometric plan. A cancellation constructor needs only
the input pairs and flow-box data, not a new global field or spread bound.
The more general local-edit constructor handles aggregate compact edits.
At each round the continuation may depend on the realized geometric result. -/
inductive W2SurgeryPlan5D
    (goal : BoundedSpreadMorseStructure5D hU D eU δ → Prop) :
    (S : BoundedSpreadMorseStructure5D hU D eU δ) → BoundedSpreadBoundaryCollar5D S → Prop
  | done {S C} (h : goal S) : W2SurgeryPlan5D goal S C
  | edit {S C} (E : W2LocalEditCertificate5D S)
      (next : ∀ R : W2LocalEditResult5D E C, W2SurgeryPlan5D goal R.S' R.C') :
      W2SurgeryPlan5D goal S C
  | cancel {S C} (B : W2CancellationBatch5D S)
      (next : ∀ R : W2CancellationResult5D B C, W2SurgeryPlan5D goal R.S' R.C') :
      W2SurgeryPlan5D goal S C

/-- The plan realizes an actual bounded-spread structure on the original
cylinder and preserves the original radial map and the field on a smaller collar. -/
theorem W2SurgeryPlan5D.realize
    {goal : BoundedSpreadMorseStructure5D hU D eU δ → Prop}
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S}
    (plan : W2SurgeryPlan5D goal S C) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ goal S' ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w) := by
  induction plan with
  | done h =>
    exact ⟨_, _, rfl, rfl, h, Subset.rfl, Subset.rfl, fun _ _ => rfl⟩
  | edit E next ih =>
    obtain ⟨R⟩ := E.realizeResult _
    obtain ⟨S', C', hw, hr, hg, hV₀, hV₁, hA⟩ := ih R
    exact ⟨S', C', hw.trans R.Wctrl_eq, hr.trans R.r_sm_eq, hg,
      hV₀.trans R.V₀_subset, hV₁.trans R.V₁_subset,
      fun w hw => (hA w hw).trans (R.collar_agrees w (union_subset_union hV₀ hV₁ hw))⟩
  | cancel B next ih =>
    obtain ⟨R⟩ := B.realize _
    obtain ⟨S', C', hw, hr, hg, hV₀, hV₁, hA⟩ := ih R
    exact ⟨S', C', hw.trans R.Wctrl_eq, hr.trans R.r_sm_eq, hg,
      hV₀.trans R.V₀_subset, hV₁.trans R.V₁_subset,
      fun w hw => (hA w hw).trans (R.collar_agrees w (union_subset_union hV₀ hV₁ hw))⟩

/-- One batch covering every extremal critical point supplies an elimination plan. -/
theorem W2CancellationBatch5D.plan_no05
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S) (B : W2CancellationBatch5D S)
    (hCover : B.Covers05) : W2SurgeryPlan5D W2No05 S C :=
  .cancel B (fun R => .done (R.no05 hCover))

/-- For interior collar data, the unit vertical field property needed by N8. -/
def W2CollarVertical5D
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S) : Prop :=
  ∀ w : CappedInterior U, w.1 ∈ C.V₀ ∪ C.V₁ →
    tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S.X_self.toFun w) =
      EuclideanSpace.single (4 : Fin 5) (1 : ℝ)

/-- A surgery plan, if started with vertical collars, preserves verticality
on its final collars. -/
theorem W2CollarVertical5D.transfer
    {S S' : BoundedSpreadMorseStructure5D hU D eU δ}
    {C : BoundedSpreadBoundaryCollar5D S} {C' : BoundedSpreadBoundaryCollar5D S'}
    (h : W2CollarVertical5D C) (hV₀ : C'.V₀ ⊆ C.V₀) (hV₁ : C'.V₁ ⊆ C.V₁)
    (hagree : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
      S'.X_self.toFun w = S.X_self.toFun w) :
    W2CollarVertical5D C' := by
  intro w hw
  rw [hagree w hw]
  exact h w (union_subset_union hV₀ hV₁ hw)

#print axioms W2SurgeryPlan5D.realize
#print axioms W2CancellationBatch5D.plan_no05
#print axioms W2CollarVertical5D.transfer
end Poincare4DModern.Outer
