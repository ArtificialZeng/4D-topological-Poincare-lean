import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_25_RichMiddleReduction4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

/-- One local pass in a tower room costs only one extra small radius step.
The input and the output may be arbitrary carrier sets; a proof of containment
in the original set and its initially hit rooms suffices. -/
theorem cdxUltra3A_rich_push_budget
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) {X Y : Set M}
    (hX : ∀ x ∈ X, P1BStep3MixedChain r ε 3 3 x
      ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hY : Y ⊆ X ∪ ⋃ (l : OG.κ) (_ : (X ∩ H5.U l).Nonempty), H5.U l) :
    ∀ x ∈ Y, P1BStep3MixedChain r ε 3 4 x
      ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  intro x hx
  rcases hY hx with hxX | hxU
  · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hX x hxX)
  · rcases mem_iUnion₂.mp hxU with ⟨l, ⟨y, hyX, hyU⟩, hxU'⟩
    exact p1bStep3_mixedChain_trans
      (p1bStep3_mixedChain_singleDel (H5.U_small l x hxU' y hyU) (H5.U_small l y hyU x hxU'))
      (hX y hyX)

/-- Automatic locally finite open cap rooms from the controlled pushed family.
The rooms are open mixed balls; no new geometric assumption is required. -/
theorem cdxUltra3A_rich_control_rooms
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∀ X : A → Set M,
      (∀ a x, x ∈ X a → P1BStep3MixedChain r ε 3 8 x
        ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      ∃ V : A → Set M, (∀ a, IsOpen (V a)) ∧
        (∀ a, X a ⊆ V a) ∧ LocallyFinite V ∧
        (∀ a x, x ∈ V a → P1BStep3MixedChain r ε 3 8 x
          ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  intro A X hX
  let V (a : A) := {x : M | P1BStep3MixedChain r ε 3 8 x
    ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  refine ⟨V, fun _ => p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _,
    fun a _ hx => hX a _ hx, ?_, fun _ _ hx => hx⟩
  exact p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 8)
    (by omega) (by omega) (fun k t => V ⟨k,t⟩) (fun _ _ _ hx => hx)

/-- The assembled multi-patch carrier respects the requested (3,10) bound.
Only the engine's actual carrier inclusion and the (3,8) bound on the input
cap rooms are needed. No repeated epsilon-hop accounting is lost. -/
theorem cdxUltra3A_rich_tube_budget
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) {X V Y : Set M}
    (hX : X ⊆ V)
    (hV : ∀ x ∈ V, P1BStep3MixedChain r ε 3 8 x
      ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hY : Y ⊆ V ∪ ⋃ (h : P181S3PlusHdl P1.T6₁ P1.dec₁)
      (_ : (X ∩ P1.O_F h).Nonempty), P1.W_h h) :
    ∀ x ∈ Y, P1BStep3MixedChain r ε 3 10 x
      ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  intro x hx
  rcases hY hx with hxV | hxW
  · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hV x hxV)
  · rcases mem_iUnion₂.mp hxW with ⟨h, ⟨y, hyX, hyF⟩, hxWh⟩
    have hyU := P1.hWh_sub_H5U h (P1.hOF_sub_W h hyF)
    have hxU := P1.hWh_sub_H5U h hxWh
    exact p1bStep3_mixedChain_mono (by omega) (by omega)
      (p1bStep3_mixedChain_trans
        (p1bStep3_mixedChain_singleDel (H5.U_small h.1 x hxU y hyU) (H5.U_small h.1 y hyU x hxU))
        (hV y (hX hyX)))

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_push_budget
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_control_rooms
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_tube_budget
