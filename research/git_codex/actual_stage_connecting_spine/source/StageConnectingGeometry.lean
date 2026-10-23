import KinkyBlockCylinderMain
import CorrectedFiniteConsumers
import Poincare4D.ExplicitFiniteTubeProtection

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageConnectingSpine
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualKinkyBlockCorner
open CoreFramedTubeBridge
variable {n : ℕ}

abbrev CoreCircle (m : ℕ) := sphere (0 : Plane) (FiniteKinkPorts.outerRadius m)

theorem attach_not_negative (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus m) :
    explicitAttachMap sign (fun _ => m) k a ∉ negativeFace sign := by
  intro ha
  rw [negativeFace_eq_raw] at ha
  obtain ⟨b,hb⟩ := ha
  apply ExplicitFiniteGeneratorTubes.tube_avoids_outerCollar sign k
    (FiniteOuterCoordinates.torusCoordinates m
      (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) a)
  exact ⟨(b,0),(FiniteChildOuterCollar.collar_zero sign b).trans hb⟩

theorem attach_mem_positive (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (a : FiniteKinkPorts.OuterTorus m) :
    explicitAttachMap sign (fun _ => m) k a ∈ positiveBoundary sign :=
  subset_closure ⟨explicitAttachMap_mem_boundary sign (fun _ => m) k a,
    attach_not_negative sign m k a⟩

def attachingCoreCircle (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    C(CoreCircle m,PositiveBoundary sign) where
  toFun z := ⟨explicitAttachMap sign (fun _ => m) k (z,GlobalPlumbingCore.normalZero),
    attach_mem_positive sign m k _⟩
  continuous_toFun := ((explicitAttachMap sign (fun _ => m) k).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

theorem injective_attachingCoreCircle (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    Injective (attachingCoreCircle sign m k) := by
  intro a b h
  exact congrArg Prod.fst ((isClosedEmbedding_explicitAttachMap sign (fun _ => m) k).injective
    (congrArg Subtype.val h))

def childCoreBoundary (sign : Fin n → Bool) : C(CoreCircle n,ActualCore sign) where
  toFun z := ⟨FiniteCorrectedOuterMark.correctedMark sign (z,GlobalPlumbingCore.normalZero),
    coreBoundary_subset_core sign ⟨z,rfl⟩⟩
  continuous_toFun := (((FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark sign).continuous).comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

theorem injective_childCoreBoundary (sign : Fin n → Bool) :
    Injective (childCoreBoundary sign) := by
  intro a b h
  exact congrArg Prod.fst ((FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark sign).injective
    (congrArg Subtype.val h))

theorem correctedMark_mem_core_iff (sign : Fin n → Bool)
    (a : FiniteKinkPorts.OuterTorus n) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ range (FiniteKinkCore.coreDisk sign) ↔
      a.2 = GlobalPlumbingCore.normalZero := by
  change FiniteKinkPlumbing.outsideInclusion sign
    (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign a)) ∈ _ ↔ _
  rw [outside_mem_core_iff]
  change ((FiniteCorrectedOuterMark.markingTwist sign a).2 : Plane) = 0 ↔ _
  constructor
  · intro h
    have hh := FiniteCorrectedOuterMark.markingTwist_norm sign a
    rw [h,norm_zero] at hh
    exact Subtype.ext ((norm_eq_zero.mp hh.symm))
  · intro h
    rcases a with ⟨z,w⟩
    dsimp at h
    subst w
    rw [FiniteCorrectedOuterMark.markingTwist_center]
    rfl

/-- The actual parent projection restricted to the original attached child core circle. -/
def connectorProjection (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    C(CoreCircle m,ActualCore sign) :=
  (blockProjection sign).comp (attachingCoreCircle sign m k)

abbrev Connector (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :=
  MappingCylinder (connectorProjection sign m k)

def connectorRay (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    C(CoreCircle m × I,Block sign) :=
  (blockRay sign).comp ⟨fun p => (attachingCoreCircle sign m k p.1,p.2),
    ((attachingCoreCircle sign m k).continuous.comp continuous_fst).prodMk continuous_snd⟩

def connectorIn (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    C(Connector sign m k,Block sign) :=
  mappingCylinderDesc (connectorProjection sign m k) (connectorRay sign m k)
    ⟨Subtype.val,continuous_subtype_val⟩ (fun _ => blockRay_zero sign _)

@[simp] theorem connectorIn_core (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (c : ActualCore sign) :
    connectorIn sign m k (mappingCylinderOriginal (connectorProjection sign m k) c) = c.val := rfl

@[simp] theorem connectorIn_product (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (z : CoreCircle m) (t : I) :
    connectorIn sign m k (mappingCylinderProduct (connectorProjection sign m k) (z,t)) =
      FiniteKinkRetraction.homotopyFun sign (unitInterval.symm t,
        explicitAttachMap sign (fun _ => m) k (z,GlobalPlumbingCore.normalZero)) := rfl

@[simp] theorem connectorIn_freeEnd (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (z : CoreCircle m) :
    connectorIn sign m k (MappingCylinderHomotopy.freeEnd (connectorProjection sign m k) z) =
      explicitAttachMap sign (fun _ => m) k (z,GlobalPlumbingCore.normalZero) :=
  blockRay_one sign _

instance compactConnector (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    CompactSpace (Connector sign m k) :=
  (isQuotientMap_adjunctionMk (fun a : CoreCircle m => (a,(0:I)))
    (connectorProjection sign m k)).surjective.compactSpace (continuous_adjunctionMk _ _)

end Poincare4D.ActualStageConnectingSpine
