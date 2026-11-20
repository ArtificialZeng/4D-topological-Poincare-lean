import R10FLeaves
import ActualAlphaCarrierGeometry

/-! Source-level specifications kept outside the assembly. They make the
frontier and compactification comparisons explicit for the lead's review. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F

open FiniteBranchingPlumbingTower PlacementContractR3
open JointAssociation JointAssociationR4 ActualAlphaDesign

/-- Open next attaching faces on the final layer of the corrected stage,
with the original full normal-radius convention. -/
def nextOpenPorts (T : LevelTree) (m : ℕ) : Set (PlacementContractR3.Stage T m) :=
  ⋃ a : PortIndex T m,
    range ((blockIn T m m (Nat.le_refl m) a.1).comp
      ((CoreFramedTubeBridge.explicitAttachMap (T.sign m a.1)
        (fun k => childCount T m ⟨a.1, k⟩) a.2).comp (fullParameter (childCount T m a))))

/-- The trace proposed for the printed addendum. Retain the positive frontier
on the common finite stage and remove the open attaching faces of the next layer. -/
def finitePositiveTrace {T : LevelTree} (D : SBDefiningData T) (m : ℕ) : Set D.K :=
  finiteInKR4 D m '' ((finiteInKR4 D m) ⁻¹' D.positiveFrontier \ nextOpenPorts T m)

/-- R10.J.FRONTIER, on the same branch data and actual maps. The finite stages
are indexed from zero. The required traces are specified independently of the
intersection and must agree from both branches. -/
def frontierIdentitySpecification {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} (A : GeometricAssociationR4 O D) : Prop :=
  ∀ c d n, c n ≠ d n → branchWord c n = branchWord d n →
    let m := 6 * (n + 1) - 1
    let meet := (A.intoK c '' (A.branchData c).positiveFrontier) ∩
      (A.intoK d '' (A.branchData d).positiveFrontier)
    meet = A.intoK c '' finitePositiveTrace (A.branchData c) m ∧
      meet = A.intoK d '' finitePositiveTrace (A.branchData d) m

/-- The specified ideal closed-carrier input comes from the chosen ideal
design inside the closed bidisk. -/
def closedDesignCarrier (S : CantorTreeCode) : Set (ℂ × ℂ) :=
  closure (Subtype.val '' designCarrier S)

private theorem mem_closedDesignCarrier {S : CantorTreeCode} (z : designCarrier S) :
    z.val.val ∈ closedDesignCarrier S :=
  subset_closure ⟨z, z.property, rfl⟩

theorem closedDesignCarrier_compact (S : CantorTreeCode) : IsCompact (closedDesignCarrier S) := by
  have hClosed : IsClosed ((closedBall (0 : ℂ) 4) ×ˢ (closedBall (0 : ℂ) 4)) :=
    isClosed_closedBall.prod isClosed_closedBall
  have hSub : Subtype.val '' designCarrier S ⊆ (closedBall (0 : ℂ) 4) ×ˢ (closedBall (0 : ℂ) 4) := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨mem_closedBall_zero_iff.mpr z.property.1, mem_closedBall_zero_iff.mpr z.property.2.le⟩
  exact (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _)).of_isClosed_subset
    isClosed_closure (closure_minimal hSub hClosed)

theorem closedDesignCarrier_nonempty (S : CantorTreeCode) : (closedDesignCarrier S).Nonempty := by
  let z : IdealHandleModel.Handle := ⟨(4, 0), by
    change ‖(4 : ℂ)‖ ≤ 4 ∧ ‖(0 : ℂ)‖ < 4
    norm_num⟩
  have hprotected : z ∈ IdealHandleModel.protectedCollar := by
    norm_num [z, IdealHandleModel.protectedCollar]
  exact ⟨z.val, mem_closedDesignCarrier ⟨z, protected_mem_carrier S hprotected⟩⟩

/-- The full ideal seam relation is to be supplied on the closed carrier; the
restriction map must preserve every existing open-design representative. -/
structure ClosedDesignModel (S : CantorTreeCode) where
  seam : Setoid (closedDesignCarrier S)
  includeDesign : C(DesignSpace S, Quotient seam)
  include_embedding : IsEmbedding includeDesign
  include_dense : DenseRange includeDesign
  include_eq : ∀ z : designCarrier S,
    includeDesign (designProjection S z) = Quotient.mk seam ⟨z.val.val, mem_closedDesignCarrier z⟩

/-- R10.J.EXTENSION for a specified full ideal seam relation and the selected
actual meeting. The normal rim is read in the closed ideal coordinate model. -/
def compactExtensionSpecification {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)
    (C : ClosedDesignModel O.readout) : Prop :=
  let rim := {x : closedDesignCarrier O.readout | ‖x.val.2‖ = 4}
  ∃ e : Quotient C.seam ≃ₜ M.B.design,
    (∀ z, (e (C.includeDesign z)).val = (M.g z).val) ∧
    (fun x => (e (Quotient.mk C.seam x)).val) '' rim = D.positiveFrontier

end Poincare4D.R10F
