import OriginalCutGeometry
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

theorem local_relation_global (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ)
    (p q : LocalDomain G i a r) (h : (localSetoid G i a r).r p q) :
    (prescribedPlumbingSetoid G r).r p.val q.val := by
  change Relation.EqvGen (fun p q : LocalDomain G i a r=>stepAt G i p.val.val q.val.val) p q at h
  induction h with
  | rel p q hpq => exact Relation.EqvGen.rel p.val q.val ⟨i,hpq⟩
  | refl p => exact Relation.EqvGen.refl p.val
  | symm p q hpq ih => exact Relation.EqvGen.symm _ _ ih
  | trans p q t hpq hqt ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

def localToGlobal (G : CompatiblePlumbingData d S P) (i : P.representatives) (a r : ℝ) :
    LocalPiece G i a r → PrescribedPlumbingQuotient G r :=
  Quotient.lift (fun p : LocalDomain G i a r=>Quotient.mk _ p.val)
    (fun p q h=>Quotient.sound (local_relation_global G i a r p q h))
def localsToGlobal (G : CompatiblePlumbingData d S P) (a r : ℝ) (p : LocalPieces G a r) :
    PrescribedPlumbingQuotient G r := localToGlobal G p.1 a r p.2
def outsideToGlobal (G : CompatiblePlumbingData d S P) (a r : ℝ) (p : Outside G a r) :
    PrescribedPlumbingQuotient G r := Quotient.mk _ (outsideParameter G p)

theorem actual_port_coherence (G : CompatiblePlumbingData d S P) {a r : ℝ} (ha : CutRadius G a)
    (t : Trace P a r) : localsToGlobal G a r (localPort G ha t)=outsideToGlobal G a r (outsidePort G ha t) := rfl

def cutToGlobal (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a) :
    ActualCutAdjunction G r ha → PrescribedPlumbingQuotient G r :=
  Quot.lift (Sum.elim (localsToGlobal G a r) (outsideToGlobal G a r)) (by
    rintro u v ⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> rfl)

theorem continuous_cut_to_global (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a) :
    Continuous (cutToGlobal G r ha) := by
  apply continuous_adjunction_lift
  apply continuous_sum_dom.mpr
  constructor
  · apply continuous_sigma
    intro i
    have hq : Continuous (Quotient.mk (prescribedPlumbingSetoid G r)) := continuous_quotient_mk'
    have hv : Continuous (Subtype.val : LocalDomain G i a r → CompactParameters S r) := continuous_subtype_val
    have hh := (hq.comp hv).quotient_lift (fun p q h=>Quotient.sound (local_relation_global G i a r p q h))
    simpa only [localToGlobal,localsToGlobal,Function.comp_apply,Sum.elim_inl] using! hh
  · exact continuous_quotient_mk'.comp (continuous_outside_parameter G a r)

theorem cut_to_global_outside (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (p : Outside G a r) : cutToGlobal G r ha (adjunctionLower (i:=localPort G ha) (outsidePort G ha) p)=
      Quotient.mk _ (outsideParameter G p) := rfl

theorem cut_to_global_local (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (i : P.representatives) (p : LocalDomain G i a r) :
    cutToGlobal G r ha (adjunctionCell _ _ ⟨i,Quotient.mk _ p⟩)=Quotient.mk _ p.val := rfl

theorem cut_to_global_boundary (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (p : CompactParameters S r) (hp : p.val.1∈frontier S) :
    cutToGlobal G r ha (adjunctionLower (i:=localPort G ha) (outsidePort G ha)
      (originalBoundaryOutside G ha p hp))=Quotient.mk _ p := rfl

theorem cut_to_global_surjective (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a) :
    Surjective (cutToGlobal G r ha) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  rcases original_parameters_cover G a r p with ⟨o,ho⟩ | ⟨i,hi⟩
  · exact ⟨adjunctionLower (i:=localPort G ha) (outsidePort G ha) o,congrArg (Quotient.mk _) ho⟩
  · exact ⟨adjunctionCell _ _ ⟨i,Quotient.mk _ (⟨p,hi⟩ : LocalDomain G i a r)⟩,rfl⟩

end Poincare4D.ActualPlumbingCutPresentation
