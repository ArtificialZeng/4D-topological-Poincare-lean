import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05I_SurvivorLeveling

/-! Bridge from a certified global survivor edit back to the original
cobordism and its exact vertical-collar finalizer. The edit is supplied
as data, not asserted here to exist. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

theorem w2_swarm_finalize_refined_survivors_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D T)
    (A : W2SwarmUnleveledSurvivors5D T)
    (f : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (L : ℝ) (hL : 0 ≤ L)
    (hf : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ f) (hm : IsMorse 5 f)
    (hb : ∀ x, -(1/2:ℝ) < f x ∧ f x < 11/2)
    (hnn : ∀ x, 0 ≤ Y.lieDeriv f x)
    (hpos : ∀ x, 0 < Y.lieDeriv f x ↔ ¬ IsCriticalPt 5 f x)
    (hsp : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U, IsPosCollinearCurve Y γ a b →
      |T.r_sm (γ b).1-T.r_sm (γ a).1| ≤ L)
    (hends : ∀ x, A.g x ≤ 1.65 ∨ 3.35 ≤ A.g x →
      f x = A.g x ∧ Y.toFun x = A.Y.toFun x)
    (hExact : ∀ x, IsCriticalPt 5 f x →
      (f x = 2 ∧ W2SwarmAdaptedGerm5D f Y x 2) ∨
      (f x = 3 ∧ W2SwarmAdaptedGerm5D f Y x 3)) :
    ∃ (V : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D V),
      V.Wctrl = T.Wctrl ∧ V.r_sm = T.r_sm ∧ W2Pure23 V ∧ W2SameLevel V ∧ W2CollarVertical5D C' := by
  have hEnds' : ∀ x, T.F_self x.1 ≤ 0.45 ∨ 4.55 ≤ T.F_self x.1 →
      f x = T.F_self x.1 ∧ Y.toFun x = T.X_self.toFun x := by
    intro x hx
    have he := A.hends x hx
    have he' : A.g x ≤ 1.65 ∨ 3.35 ≤ A.g x := by
      rw [he.1]
      exact hx.imp (fun h => by linarith) (fun h => by linarith)
    exact ⟨(hends x he').1.trans he.1,(hends x he').2.trans he.2⟩
  let B : W2SwarmUnleveledSurvivors5D T :=
    ⟨f,Y,L,hL,hf,hm,hb,hnn,hpos,hsp,hEnds',fun x hx =>
      (hExact x hx).imp (fun h => ⟨Or.inl h.1,h.2⟩) (fun h => ⟨Or.inl h.1,h.2⟩)⟩
  exact w2_swarm_finalize_leveled_survivors_5d T C B hExact

#print axioms w2_swarm_finalize_refined_survivors_5d
end Poincare4DModern.Outer
