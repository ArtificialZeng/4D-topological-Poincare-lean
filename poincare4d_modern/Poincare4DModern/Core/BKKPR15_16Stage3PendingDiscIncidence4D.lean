import Poincare4DModern.Core.BKKPR15_16Stage3PendingPairBookkeeping4D
import Poincare4DModern.Core.BKKPR15_16Stage3ForeignWhitneyHits4D

/-! Fixed control-envelope incidence throughout the Casson iteration.
Stationary-disc push-off supports avoid every foreign pending Whitney
core. Hence every pending W--disc intersection still comes from its
original source point, and only labels eligible for its fixed envelope
can acquire new supported disc pieces. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' δ'' δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}
  (T : Stage3SelectedMixedWhitneyFamily D δW)

namespace Stage3SelectedMixedWhitneyFamily

/-- Exact disc source coincidences with every still-pending original
Whitney core are invariant. This is stronger than mere finiteness or
preservation of the set of incidence labels. -/
def PendingDiscHitAgreement (V : Stage2BalancedDETData P δ') (L : Set D.κ) : Prop :=
  ∀ k ∈ L, ∀ p ∈ parabLens2D, ∀ i (x : ClosedD2),
    (V.F₁ i).core x = (T.framed k).wCore p ↔
    (S.F₁ i).core x = (T.framed k).wCore p

lemma pendingDiscHitAgreement_initial (L : Set D.κ) : T.PendingDiscHitAgreement S L :=
  fun _ _ _ _ _ _ => Iff.rfl

/-- Whenever the actual disc edit support misses the original pending
Whitney core, its entire source coincidence relation is unchanged. -/
theorem pendingDiscHitAgreement_of_supported_edit
    {V : Stage2BalancedDETData P δ'} {V' : Stage2BalancedDETData P δ''}
    {L L' : Set D.κ} {C : Set M}
    (h : T.PendingDiscHitAgreement V L) (hsub : L' ⊆ L)
    (hC : ∀ k ∈ L', Disjoint C (T.coreCarrier k))
    (hF : ∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core C) :
    T.PendingDiscHitAgreement V' L' := by
  intro k hk p hp i x
  have hNot : (T.framed k).wCore p ∉ C := fun hx =>
    Set.disjoint_left.mp (hC k hk) hx (T.wCore_mem_coreCarrier k p hp)
  refine Iff.trans ?_ (h k (hsub hk) p hp i x)
  constructor
  · intro he
    have heq := (hF i).eq_of_new_outside (x := x) (by rw [he]; exact hNot)
    exact heq.symm.trans he
  · intro he
    have heq := (hF i).eq_of_old_outside (x := x) (by rw [he]; exact hNot)
    exact heq.trans he

/-- An actual current disc hit has its fixed original incidence, so all
of the corresponding preselected Whitney carrier is in the original
controlled envelope for that sheet. -/
theorem incident_of_pending_disc_hit
    {V : Stage2BalancedDETData P δ'} {L : Set D.κ}
    (h : T.PendingDiscHitAgreement V L) {k : D.κ} (hk : k ∈ L)
    {p : Euc 2} (hp : p ∈ parabLens2D) (i : ι) (x : ClosedD2)
    (he : (V.F₁ i).core x = (T.framed k).wCore p) :
    k ∈ stage3WhitneyIncidence (Stage3InitialCarrier S) T.carrier i := by
  have he' := (h k hk p hp i x).mp he
  refine ⟨(S.F₁ i).core x,Or.inl ((S.F₁ i).range_core_subset ⟨x,rfl⟩),?_⟩
  rw [he']
  have hcore := T.wCore_mem_coreCarrier k p hp
  exact (T.coreCarrier_sub_carrier k) hcore

/-- The total current disc-core union of labels not originally incident
to the active carrier. This is a closed obstacle for the geometrical
cleanup of the active Whitney disc. It can be added to the active
normal exclusion set without assuming new disjointness. -/
def nonincidentDiscUnion (V : Stage2BalancedDETData P δ') (k : D.κ) : Set M :=
  ⋃ i : {i : ι // k ∉ stage3WhitneyIncidence (Stage3InitialCarrier S) T.carrier i},
    Set.range (V.F₁ i.1).core

theorem nonincidentDiscUnion_closed (V : Stage2BalancedDETData P δ') (k : D.κ) :
    IsClosed (T.nonincidentDiscUnion V k) := by
  let I := {i : ι // k ∉ stage3WhitneyIncidence (Stage3InitialCarrier S) T.carrier i}
  have hl : LocallyFinite (fun i : I => Set.range (V.F₁ i.1).core) :=
    ((V.FG_lf.subset (fun i => (V.F₁ i).range_core_subset.trans Set.subset_union_left)).comp_injective Subtype.val_injective)
  exact hl.isClosed_iUnion (fun i => (isCompact_range (V.F₁ i.1).core.continuous).isClosed)

theorem pending_core_disjoint_nonincidentDiscUnion
    {V : Stage2BalancedDETData P δ'} {L : Set D.κ}
    (h : T.PendingDiscHitAgreement V L) {k : D.κ} (hk : k ∈ L) :
    Disjoint ((T.framed k).wCore '' parabLens2D) (T.nonincidentDiscUnion V k) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ hx
  obtain ⟨i,⟨x,he⟩⟩ := Set.mem_iUnion.mp hx
  exact i.2 (T.incident_of_pending_disc_hit h hk hp i.1 x he)

/-- If a locally cleaned active Whitney misses the just-constructed
closed exclusion set, every new disc hit still lies in the correct
fixed original envelope. -/
theorem carrier_subset_envelope_of_nonincident_avoidance
    {V : Stage2BalancedDETData P δ'} {k : D.κ} {α : Euc 2 → M}
    (hAvoid : Disjoint (α '' parabLens2D) (T.nonincidentDiscUnion V k))
    {p : Euc 2} (hp : p ∈ parabLens2D) (i : ι) (x : ClosedD2)
    (he : α p = (V.F₁ i).core x) :
    T.carrier k ⊆ stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier i := by
  have hInc : k ∈ stage3WhitneyIncidence (Stage3InitialCarrier S) T.carrier i := by
    by_contra hNot
    exact Set.disjoint_left.mp hAvoid ⟨p,hp,rfl⟩
      (Set.mem_iUnion.mpr ⟨⟨i,hNot⟩,⟨x,he.symm⟩⟩)
  exact carrier_subset_stage3WhitneyEnvelope hInc

end Stage3SelectedMixedWhitneyFamily

#print axioms Stage3SelectedMixedWhitneyFamily.pendingDiscHitAgreement_of_supported_edit
#print axioms Stage3SelectedMixedWhitneyFamily.pending_core_disjoint_nonincidentDiscUnion
#print axioms Stage3SelectedMixedWhitneyFamily.carrier_subset_envelope_of_nonincident_avoidance

end Poincare4DModern.Core
