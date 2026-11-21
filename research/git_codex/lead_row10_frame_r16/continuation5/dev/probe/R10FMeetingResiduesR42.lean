import R10FStatementsR42
import SupportedQuotientTopology

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 PlacementContractR4
open IdealHandleModel IdealDesign ActualAlphaDesign
open JointAssociation JointAssociationR4 ActualBetaDesignR4

/-- The compact quotient already has a compatible metric. The remaining
upper-diagonal input is the paired closed-cell geometry and its nullity. -/
theorem compactMetric_of_actual {T : LevelTree} (hT : CoreCassonTarget.NoTerminalVertices T) :
    ∃ m : MetricSpace (ActualStableStage.definingData T hT).K,
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (ActualStableStage.definingData T hT).K) := by
  let D := ActualStableStage.definingData T hT
  letI : T2Space D.K := (retainedGeometryR4_explicit hT).some.hausdorff
  have hq : IsQuotientMap D.q := isQuotientMap_quot_mk
  have hc : IsClosedMap D.q := D.q.continuous.isClosedMap
  letI : SecondCountableTopology D.K := IdealWholeModel.closed_quotient_secondCountable D.q hq hc
    (fun _ => (isClosed_singleton.preimage D.q.continuous).isCompact)
  letI : TopologicalSpace.MetrizableSpace D.K :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  exact ⟨TopologicalSpace.metrizableSpaceMetric D.K,rfl⟩

section MeetingAlgebra

variable {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
    (B : BetaPresentationR4 D) (i : C(DesignSpace O.readout,D.Retained))

theorem design_embedding_closed (hi : IsEmbedding i) (hr : range i = B.openDesign) :
    IsClosedEmbedding i :=
  ⟨hi, hr.symm ▸ B.design_closed.preimage continuous_subtype_val⟩

/-- Given the geometric embedding and matching fibers, the two descent maps
and the common metric range homeomorphism are consequences. -/
theorem meeting_descent_of_fibers {Y : Type} [MetricSpace Y]
    {θ : Word → List Step → ℝ × ℝ → ℝ}
    (hA : AdmissibleDesign (pathDesignOf O.readout) θ)
    (a : C(Handle,Y)) (ha : IsAlphaQuotient O.readout θ a)
    (hi : IsEmbedding i) (hr : range i = B.openDesign)
    (hp : IsProperMap B.q) (hs : Surjective (B.q ∘ i))
    (hf : ∀ x y : designCarrier O.readout,
      B.q (i (designProjection O.readout x)) = B.q (i (designProjection O.readout y)) ↔
        a x.val = a y.val) :
    ∃ (f : C(DesignSpace O.readout,Y)) (r : B.Space ≃ₜ Y),
      IsProperMap f ∧ (∀ x : designCarrier O.readout, f (designProjection O.readout x) = a x.val) ∧
      ∀ z, r (B.q (i z)) = f z := by
  obtain ⟨f,hfq,hfp,hfa,_⟩ := exists_design_descent hA a ha
  have hqi := hp.comp (design_embedding_closed B i hi hr).isProperMap
  have hqid := hqi.isClosedMap.isQuotientMap hqi.continuous hs
  have hb : ∀ z w, (B.q ∘ i) z = (B.q ∘ i) w ↔ f z = f w := by
    intro z w
    induction z using Quot.ind with
    | _ x =>
      induction w using Quot.ind with
      | _ y =>
        change B.q (i (designProjection O.readout x)) = B.q (i (designProjection O.readout y)) ↔
          f (designProjection O.readout x) = f (designProjection O.readout y)
        rw [hfa,hfa]
        exact hf x y
  obtain ⟨r,hr⟩ := BetaCappedLayers.quotient_homeomorph (B.q ∘ i) hqid f hfq hb
  exact ⟨⟨f,hfq.continuous⟩,r,hfp,hfa,hr⟩

end MeetingAlgebra
end Poincare4D.R10F.R42
