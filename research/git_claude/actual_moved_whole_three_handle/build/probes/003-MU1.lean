import MovedWholeThreeHandleTarget
import FaceUnion

/-!
# CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE: the closed union of two whole cells in an actual adjunction realization

`closed_union_of_adjunction` is generic. An adjunction `AdjunctionSpace i φ` is realized homeomorphically inside an
actual Hausdorff space `W` by `Φ`. Two compact whole cells are given:
- one in the LOWER space (`c₂`);
- one among the attached cells (`c₃`).

If the model fibre relation `b₂ x = b₃ y` is EXACTLY the actual gluing relation `∃ a, i a = c₃ y ∧ φ a = c₂ x`, then
the union of their actual images is homeomorphic to the union of the model images. This is `exists_union_homeomorph`
on the seam `{(x, y) | the two actual points agree}`. No open-overlap equality is used.
-/


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


namespace Poincare4D.ActualMovedWholeThreeHandleProof
open Poincare4D.ActualReferenceFaceUnionProof (exists_union_homeomorph toUnion)
open DifferentialGeometry.Topology.Manifold.Attachment (adjunctionLower_injective adjunctionCell_injective
  adjunctionCell_eq_lower_iff)

/-- **The closed union of a whole lower cell and a whole attached cell**, in an actual realization of the
adjunction. -/
theorem closed_union_of_adjunction {Fa Ce C2 W S Q2 Q3 Y : Type} [TopologicalSpace Ce] [TopologicalSpace C2]
    [TopologicalSpace W] [T2Space W] [TopologicalSpace Q2] [TopologicalSpace Q3] [CompactSpace Q2]
    [CompactSpace Q3] [TopologicalSpace Y] [T2Space Y] {T : Set W}
    (i : Fa → Ce) (φ : Fa → C2) (hi : Function.Injective i) (hφ : Function.Injective φ)
    (Φ : AdjunctionSpace i φ ≃ₜ T) (c₂ : Q2 → C2) (c₃ : Q3 → Ce)
    (hc₂ : Continuous c₂) (hc₃ : Continuous c₃) (ic₂ : Function.Injective c₂) (ic₃ : Function.Injective c₃)
    (b₂ : Q2 → Y) (b₃ : Q3 → Y) (hb₂ : Continuous b₂) (hb₃ : Continuous b₃)
    (ib₂ : Function.Injective b₂) (ib₃ : Function.Injective b₃)
    (hfib : ∀ x y, b₂ x = b₃ y ↔ ∃ a, i a = c₃ y ∧ φ a = c₂ x) :
    ∃ G : (range (fun x => (Φ (adjunctionLower (i := i) φ (c₂ x))).val) ∪
        range (fun y => (Φ (adjunctionCell i φ (c₃ y))).val) : Set W) ≃ₜ (range b₂ ∪ range b₃ : Set Y),
      (∀ x, (G ⟨(Φ (adjunctionLower (i := i) φ (c₂ x))).val, Or.inl ⟨x, rfl⟩⟩).val = b₂ x) ∧
      (∀ y, (G ⟨(Φ (adjunctionCell i φ (c₃ y))).val, Or.inr ⟨y, rfl⟩⟩).val = b₃ y) := by
  let a₂ : Q2 → W := fun x => (Φ (adjunctionLower (i := i) φ (c₂ x))).val
  let a₃ : Q3 → W := fun y => (Φ (adjunctionCell i φ (c₃ y))).val
  have ha₂ : Continuous a₂ := continuous_subtype_val.comp (Φ.continuous.comp
    ((DifferentialGeometry.Topology.continuous_adjunctionLower i φ).comp hc₂))
  have ha₃ : Continuous a₃ := continuous_subtype_val.comp (Φ.continuous.comp
    ((DifferentialGeometry.Topology.continuous_adjunctionCell i φ).comp hc₃))
  have ia₂ : Function.Injective a₂ := fun x x' h =>
    ic₂ (adjunctionLower_injective i φ hi (Φ.injective (Subtype.val_injective h)))
  have ia₃ : Function.Injective a₃ := fun y y' h =>
    ic₃ (adjunctionCell_injective i φ hφ (Φ.injective (Subtype.val_injective h)))
  -- the actual seam: pairs of whole-cell parameters whose actual points agree
  let Z := {p : Q2 × Q3 // a₂ p.1 = a₃ p.2}
  have ca : ∀ x y, a₂ x = a₃ y ↔ ∃ z : Z, z.val.1 = x ∧ z.val.2 = y := by
    intro x y
    constructor
    · intro h
      exact ⟨⟨(x, y), h⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨x', y'⟩, h⟩, rfl, rfl⟩
      exact h
  have hact : ∀ x y, a₂ x = a₃ y ↔ ∃ a, i a = c₃ y ∧ φ a = c₂ x := by
    intro x y
    constructor
    · intro h
      exact (adjunctionCell_eq_lower_iff i φ hi (c₃ y) (c₂ x)).mp (Φ.injective (Subtype.val_injective h)).symm
    · intro h
      exact congrArg Subtype.val (congrArg Φ ((adjunctionCell_eq_lower_iff i φ hi (c₃ y) (c₂ x)).mpr h).symm)
  have cb : ∀ x y, b₂ x = b₃ y ↔ ∃ z : Z, z.val.1 = x ∧ z.val.2 = y := fun x y =>
    ((hfib x y).trans (hact x y).symm).trans (ca x y)
  obtain ⟨Q0, hQ0⟩ := exists_union_homeomorph (fun z : Z => z.val.1) (fun z : Z => z.val.2) ha₂ ha₃ hb₂ hb₃
    ia₂ ia₃ ib₂ ib₃ ca cb
  refine ⟨Q0, fun x => ?_, fun y => ?_⟩
  · show (Q0 (toUnion a₂ a₃ (Sum.inl x))).val = _
    rw [hQ0]
    rfl
  · show (Q0 (toUnion a₂ a₃ (Sum.inr y))).val = _
    rw [hQ0]
    rfl

end Poincare4D.ActualMovedWholeThreeHandleProof
