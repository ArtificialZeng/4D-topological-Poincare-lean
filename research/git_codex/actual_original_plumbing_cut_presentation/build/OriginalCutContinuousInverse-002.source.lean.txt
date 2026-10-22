import OriginalCutCoverQuotient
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

def chosenCover (G : CompatiblePlumbingData d S P) (a r : ℝ) (p : CompactParameters S r) :
    LocalSources G a r ⊕ Outside G a r := Classical.choose (coverParameter_surjective G a r p)

theorem chosenCover_parameter (G : CompatiblePlumbingData d S P) (a r : ℝ) (p : CompactParameters S r) :
    coverParameter G a r (chosenCover G a r p)=p := Classical.choose_spec (coverParameter_surjective G a r p)

def parameterToCut (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (p : CompactParameters S r) : ActualCutAdjunction G r ha :=
  coverCut G r ha (chosenCover G a r p)

theorem parameter_to_cut_cover (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ) (ha : CutRadius G a)
    (p : LocalSources G a r ⊕ Outside G a r) :
    parameterToCut G r ha (coverParameter G a r p)=coverCut G r ha p :=
  coverCut_fiber_equal G r ha _ _ (chosenCover_parameter G a r _)

theorem parameter_to_cut_continuous (G : CompatiblePlumbingData d S P) (hS : IsCompact S)
    {a : ℝ} (r : ℝ) (ha : CutRadius G a) : Continuous (parameterToCut G r ha) := by
  apply (coverParameter_quotient G hS a r).continuous_iff.mpr
  have he : parameterToCut G r ha ∘ coverParameter G a r=coverCut G r ha :=
    funext (parameter_to_cut_cover G r ha)
  rw [he]
  exact coverCut_continuous G r ha

/-- Each actual global generator lies in ONE actual local quotient and is
therefore identified by the constructed continuous parameter map. -/
theorem parameter_to_cut_step (G : CompatiblePlumbingData d S P) {a r : ℝ}
    (ha : CutRadius G a) (hc : Confined G a r) (i : P.representatives)
    (p q : CompactParameters S r) (hs : stepAt G i p.val q.val) :
    parameterToCut G r ha p=parameterToCut G r ha q := by
  have hp : p∈localDomainSet G i a r := Or.inl ((hc i p q hs).1.trans (half_lt_self ha.positive)).le
  have hq : q∈localDomainSet G i a r := Or.inr ((hc i p q hs).2.trans (half_lt_self ha.positive)).le
  let pl : LocalDomain G i a r := ⟨p,hp⟩
  let ql : LocalDomain G i a r := ⟨q,hq⟩
  have hrel : (localSetoid G i a r).r pl ql := Relation.EqvGen.rel pl ql hs
  have he : Quotient.mk (localSetoid G i a r) pl=Quotient.mk _ ql := Quotient.sound hrel
  calc
    parameterToCut G r ha p=coverCut G r ha (Sum.inl ⟨i,pl⟩) := parameter_to_cut_cover G r ha (Sum.inl ⟨i,pl⟩)
    _=coverCut G r ha (Sum.inl ⟨i,ql⟩) := congrArg
      (fun c : LocalPiece G i a r=>adjunctionCell (localPort G ha) (outsidePort G ha) (⟨i,c⟩ : LocalPieces G a r)) he
    _=parameterToCut G r ha q := (parameter_to_cut_cover G r ha (Sum.inl ⟨i,ql⟩)).symm

theorem parameter_to_cut_respects (G : CompatiblePlumbingData d S P) {a r : ℝ}
    (ha : CutRadius G a) (hc : Confined G a r) (p q : CompactParameters S r)
    (h : (prescribedPlumbingSetoid G r).r p q) : parameterToCut G r ha p=parameterToCut G r ha q := by
  change Relation.EqvGen (fun p q : CompactParameters S r=>originalPlumbingStep G p.val q.val) p q at h
  induction h with
  | rel p q hpq =>
    obtain ⟨i,hi⟩ := hpq
    exact parameter_to_cut_step G ha hc i p q hi
  | refl p => rfl
  | symm p q hpq ih => exact ih.symm
  | trans p q t hpq hqt ih1 ih2 => exact ih1.trans ih2

def globalToCut (G : CompatiblePlumbingData d S P) {a : ℝ} (r : ℝ)
    (ha : CutRadius G a) (hc : Confined G a r) :
    PrescribedPlumbingQuotient G r → ActualCutAdjunction G r ha :=
  Quotient.lift (parameterToCut G r ha) (parameter_to_cut_respects G ha hc)

theorem global_to_cut_continuous (G : CompatiblePlumbingData d S P) (hS : IsCompact S)
    {a : ℝ} (r : ℝ) (ha : CutRadius G a) (hc : Confined G a r) : Continuous (globalToCut G r ha hc) :=
  (parameter_to_cut_continuous G hS r ha).quotient_lift _

end Poincare4D.ActualPlumbingCutPresentation
