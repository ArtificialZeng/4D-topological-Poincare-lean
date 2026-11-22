import RGCConsumers
import RGXSanity
import JointAssociationSanity

/-!
# T2 (Part 2): Re-Proved Consumer Theorems on Canonical R4

Re-proves every theorem proved in:
- `lead_beta_design/source/ActualBetaDecomposition.lean` (6 theorems)
- `lead_joint_association/source/JointMeetingChecks.lean` (1 def + 7 theorems)
- `lead_placement_contract_r2/source/PlacementSanityR2.lean` (`retainedStage_openEmbedding`
  and `retained_range_eq_interior`, directly on `SourcePlacementR4` without R2 or intrinsic equality)
plus the end-to-end R4 Row 10 reduction from `ControlledSBPlacementR4` + `RawStageComparison` +
`jointAssociationMeetingProducerTargetR4` to `actualBetaToCommonQuotientTargetR4`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped OnePoint ContinuousMap

namespace Poincare4D.ActualBetaDesignR4
open FiniteBranchingPlumbingTower PlacementContractR3

namespace BetaPresentationR4
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

theorem quotient_q : IsQuotientMap B.q := isQuotientMap_quotient_mk'

theorem q_eq_iff (x y : D.Retained) : B.q x = B.q y ↔ B.betaLabel x = B.betaLabel y :=
  Quotient.eq

theorem singleton_off_support {x y : D.Retained} (hx : x ∉ B.support)
    (h : B.q x = B.q y) : x = y := by
  have he := (B.q_eq_iff x y).mp h
  by_cases hy : y ∈ B.support
  · simp [betaLabel, hx, hy] at he
  · simpa [betaLabel, hx, hy] using he

theorem q_eq_iff_of_mem_support {x y : D.Retained} (hx : x ∈ B.support)
    (hy : y ∈ B.support) : B.q x = B.q y ↔
      ConnectedComponents.mk (⟨x, hx⟩ : B.support) = ConnectedComponents.mk ⟨y, hy⟩ := by
  simpa [betaLabel, hx, hy] using B.q_eq_iff x y

theorem compact_frontier_singleton {x y : D.K} (hx : x ∈ D.positiveFrontier)
    (h : B.compactQ x = B.compactQ y) : x = y := by
  have he : B.compactBetaLabel x = B.compactBetaLabel y := Quotient.exact h
  by_cases hy : y ∈ D.positiveFrontierᶜ
  · simp [compactBetaLabel, hx, hy] at he
  · simpa [compactBetaLabel, hx, hy] using he

theorem sphere_infty_singleton {z : OnePoint B.Interior}
    (h : B.sphereQ z = B.sphereQ ∞) : z = ∞ := by
  have he : B.sphereBetaLabel z = B.sphereBetaLabel ∞ := Quotient.exact h
  cases z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    change (↑(B.q x.val) : OnePoint B.Space) = ∞ at he
    exact (OnePoint.coe_ne_infty _ he).elim

end BetaPresentationR4
end Poincare4D.ActualBetaDesignR4

namespace Poincare4D.JointAssociationR4
open FiniteBranchingPlumbingTower IdealHandleModel ActualAlphaDesign
open PlacementContractR3 PlacementContractR4 JointAssociation ActualBetaDesignR4

variable {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
variable {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

theorem alpha_instantiation_r4 (h : actualAlphaDesignQuotientTarget) :
    protectedCollar ⊆ designCarrier O.readout ∧
    range (fun a : designCarrier O.readout => M.qA a.val) = univ ∧
    ∃ f : DesignSpace O.readout → Y, IsQuotientMap f ∧ IsProperMap f ∧
      (∀ a : designCarrier O.readout, f (designProjection O.readout a) = M.qA a.val) ∧
      (∀ a b : designCarrier O.readout,
        f (designProjection O.readout a) = f (designProjection O.readout b) ↔
          HandleAlphaRel (pathDesignOf O.readout) M.θ a.val b.val) :=
  h T O.base_infinite O.readout O.readout_valid M.θ M.admissible M.qA M.alpha_exact

theorem descent_unique_r4 (f : DesignSpace O.readout → Y)
    (hf : ∀ a : designCarrier O.readout, f (designProjection O.readout a) = M.qA a.val) :
    f = M.f := by
  funext z
  induction z using Quot.ind with
  | _ a => exact (hf a).trans (M.f_rep a).symm

theorem selected_descent_r4 (h : actualAlphaDesignQuotientTarget) :
    IsQuotientMap M.f ∧ IsProperMap M.f := by
  obtain ⟨_, _, f, hq, hp, hrep, _⟩ := alpha_instantiation_r4 M h
  have he := descent_unique_r4 M f hrep
  simpa only [he] using And.intro hq hp

theorem beta_design_instantiation_r4 :
    actualBetaDesignIdentificationTargetR4 M.B M.f M.designCollar :=
  ⟨M.g, M.g_embedding, M.g_range, M.collar_lift, M.r, M.representative⟩

namespace MeetingR4.ConsumerBinding
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
variable {Q : LevelTree} {F : ThreadingContract.FramedTower N Q}
variable {P : ThreadingContract.OpenCassonPlacement F X} {model : X ≃ₜ D.Retained}
variable (C : M.ConsumerBinding P model)

def qAlpha : C(ThreadingContract.OpenHandle Q, Y) :=
  ⟨fun x => M.qA (C.nu x), M.qA.continuous.comp C.nu.continuous⟩

theorem protected_consumer (u : ThreadingContract.OpenCollar Q F.cut) :
    C.nu u.val ∈ protectedCollar := by
  rw [← C.collar_coordinates u]
  exact M.collar_protected (C.delta u)

theorem collar_commutes (u : ThreadingContract.OpenCollar Q F.cut) :
    qAlpha M C u.val = betaOnPlacementR4 M.B P model M.r (P.collar u) := by
  change M.qA (C.nu u.val) = M.r (M.B.q (model (P.collar u)))
  rw [C.collar_model, ← M.collar_lift, M.representative, M.f_rep, C.collar_coordinates]

theorem beta_common_instantiation (h : M.recognitionTarget) :
    actualBetaToCommonQuotientTargetR4 M.B P model (qAlpha M C) := by
  refine ⟨M.r, ?_, ?_, ?_, collar_commutes M C⟩
  · exact (M.r.isQuotientMap.comp M.B.quotient_q).comp model.isQuotientMap
  · exact h.1.comp model.isProperMap
  · intro η hη hpos
    obtain ⟨b, hclose, hfix⟩ := h.2 (fun x => η (model.symm x))
      (hη.comp model.symm.continuous) (fun x => hpos (model.symm x))
    refine ⟨model.trans b, ?_, ?_⟩
    · intro x
      simpa [betaOnPlacementR4] using hclose (model x)
    · rintro x ⟨u, rfl⟩
      change b (model (P.collar u)) = M.r (M.B.q (model (P.collar u)))
      apply hfix
      exact ⟨C.delta u, (C.collar_model u).symm⟩

end MeetingR4.ConsumerBinding

/-- End-to-end Row 10 reduction on canonical R4: a `ControlledSBPlacementR4`, a `RawStageComparison`,
and `jointAssociationMeetingProducerTargetR4` directly yield `actualBetaToCommonQuotientTargetR4`
on `P.toPlacement B hf` with `model = Homeomorph.refl _` (zero R2/intrinsic-equality detour). -/
theorem controlledSBPlacementR4_beta_common_of_meeting
    {N : Type} [TopologicalSpace N] {Q : LevelTree} {G : GeometricTower Q 5}
    {F : ThreadingContract.FramedTower N Q} {C : AdmissibleCollar Q F.cut}
    (P : ControlledSBPlacementR4 G C) (B : RawStageComparison Q)
    (hf : FrameAgreement F B C)
    (hmeet : jointAssociationMeetingProducerTargetR4 P.source
      (P.toPlacement B hf) (Homeomorph.refl _)) :
    ∃ (O : OrderedAssociation P.source.tree) (Y : Type) (_ : MetricSpace Y)
      (M : MeetingR4 O P.source.defining Y)
      (cb : M.ConsumerBinding (P.toPlacement B hf) (Homeomorph.refl _)),
      actualBetaToCommonQuotientTargetR4 M.B (P.toPlacement B hf) (Homeomorph.refl _)
        (MeetingR4.ConsumerBinding.qAlpha M cb) := by
  obtain ⟨O, _, Y, instY, M, _, ⟨cb⟩, _, hrec⟩ := hmeet
  exact ⟨O, Y, instY, M, cb, MeetingR4.ConsumerBinding.beta_common_instantiation M cb hrec⟩

end Poincare4D.JointAssociationR4

namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower PlacementContractR3

variable {Q : LevelTree} {G : GeometricTower Q 5}

/-- Direct R4 migration of `PlacementContractR2.SourcePlacement.retainedStageMap`. -/
def SourcePlacementR4.retainedStageMap (S : SourcePlacementR4 G) :
    C(S.defining.Retained, PlacementContractR3.Stage Q 5) :=
  S.intoTower.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Direct R4 migration of `PlacementContractR2.SourcePlacement.retained_range_eq_interior`. -/
theorem SourcePlacementR4.retained_range_eq_interior (S : SourcePlacementR4 G) :
    range S.retainedStageMap = interior (range S.intoTower) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact S.retained_interior x
  · intro hy
    obtain ⟨z, rfl⟩ := interior_subset hy
    have hz : z ∉ S.defining.positiveFrontier := by
      intro hp
      have hf : S.intoTower z ∈ frontier (range S.intoTower) := by
        rw [S.stage_frontier]; exact ⟨z, hp, rfl⟩
      exact hf.2 hy
    exact ⟨⟨z, hz⟩, rfl⟩

/-- Direct R4 migration of `PlacementContractR2.SourcePlacement.retainedStage_openEmbedding`
(uses NO intrinsic equality). -/
theorem SourcePlacementR4.retainedStage_openEmbedding (S : SourcePlacementR4 G) :
    IsOpenEmbedding S.retainedStageMap := by
  refine ⟨S.embedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [S.retained_range_eq_interior]
  exact isOpen_interior

end Poincare4D.PlacementContractR4
