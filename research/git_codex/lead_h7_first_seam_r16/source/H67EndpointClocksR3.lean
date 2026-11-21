import H67IncomingSideR3
import H67RootedItineraryR3

/-! Use the physical height of each even endpoint for its stop. This
eliminates separate choices of strictly ordered endpoint clocks. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6 H7S

variable {P : Type} [TopologicalSpace P] {U : Opens P}

def TopClockReadLeaf (S : ChunkSystem U) : Prop :=
  ∀ i (x : W U), x ∈ (S.Z i).carrier → x.val.2 = 1 → x ∈ (S.Z i).upper

def physicalStops (S : ChunkSystem U) : Stops S :=
  fun i => ⟨fun y => ((S.product i).e.symm (y,1)).val.val.2,
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).comp
      ((S.product i).e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩

private theorem endpoint_upper (S : ChunkSystem U) (i : ℕ) (y : (S.Z i).lower) :
    ((S.product i).e.symm (y,1)).val ∈ (S.Z i).upper :=
  ((S.product i).upper _).mpr (congrArg Prod.snd ((S.product i).e.apply_symm_apply (y,1)))

theorem physicalStops_positive (S : ChunkSystem U) (bottom : BottomReadLeaf S) :
    EvenStopPositiveLeaf S (physicalStops S) := by
  intro i _ y
  let x := (S.product i).e.symm (y,1)
  have hn : physicalStops S i y ≠ 0 := by
    intro e
    have hb := (mem_physicalBottom_iff x.val).mpr e
    exact (S.certificate i).ends_disjoint.notMem_of_mem_left
      (bottom i x.val x.property hb) (endpoint_upper S i y)
  exact lt_of_le_of_ne (physicalStops S i y).property.1 hn.symm

theorem physicalStops_incoming_before_one (S : ChunkSystem U) (top : TopClockReadLeaf S) :
    IncomingStopBeforeOneLeaf S (physicalStops S) := by
  intro i j _ y
  by_contra! h
  have e : physicalStops S i.val (firstRead (S.product i.val) y) = 1 :=
    le_antisymm (physicalStops S i.val (firstRead (S.product i.val) y)).property.2 h
  change ((S.product i.val).e.symm (firstRead (S.product i.val) y,1)).val.val.2 = 1 at e
  rw [firstRead_ends_at] at e
  exact (S.certificate j).ends_disjoint.notMem_of_mem_left y.val.property
    (top j y.val.val ((S.Z j).lower_in y.val.property) e)

/-- The continuation obligation refers only to physical non-top even endpoints. -/
def EvenNonTopHasExit (S : ChunkSystem U) : Prop :=
  ∀ i, i % 2 = 0 → ∀ x : W U, x ∈ (S.Z i).upper → x.val.2 ≠ 1 →
    ∃ j, x ∈ (S.Z j).lower

theorem physicalStops_exits (S : ChunkSystem U) (exits : EvenNonTopHasExit S) :
    EvenEarlyExitLeaf S (physicalStops S) := by
  intro i hi y h
  exact exits i hi _ (endpoint_upper S i y) (ne_of_lt h)

private theorem physicalStops_on_side_endpoint (S : ChunkSystem U)
    (i : FirstLayer) (x : (S.Z i.val).side) (upper : x.val ∈ (S.Z i.val).upper) :
    physicalStops S i.val (edgeLower (S.Z i.val) ((S.Z i.val).side_chart x).1) =
      x.val.val.2 := by
  let z : (S.Z i.val).carrier := ⟨x.val,(S.Z i.val).side_in x.property⟩
  let p := S.product i.val
  have low : (p.e z).1 = edgeLower (S.Z i.val) ((S.Z i.val).side_chart x).1 :=
    Subtype.ext (congrArg (fun q : W U × unitInterval => q.1) (p.side x))
  have high : (p.e z).2 = 1 := (p.upper z).mp upper
  change (p.e.symm (edgeLower _ ((S.Z i.val).side_chart x).1,1)).val.val.2 = z.val.val.2
  rw [← low, ← high, Prod.eta, p.e.symm_apply_apply]

/-- Distinct even charts agree on the physical base point of a shared
side endpoint. The clock component is already determined by the endpoint. -/
def EvenEndpointBaseAgreement (S : ChunkSystem U) : Prop :=
  ∀ (i i' : FirstLayer) (x : W U) (hi : x ∈ (S.Z i.val).side) (hi' : x ∈ (S.Z i'.val).side),
    i ≠ i' → x ∈ (S.Z i.val).upper → x ∈ (S.Z i'.val).upper →
      (((S.Z i.val).side_chart ⟨x,hi⟩).1).val.val.1 =
        (((S.Z i'.val).side_chart ⟨x,hi'⟩).1).val.val.1

theorem physicalStops_evenAgreement (S : ChunkSystem U) (bases : EvenEndpointBaseAgreement S) :
    EvenSideEndpointAgreement S (physicalStops S) := by
  intro i i' x hi hi' ne u u'
  apply Prod.ext
  · exact bases i i' x hi hi' ne u u'
  · exact (physicalStops_on_side_endpoint S i ⟨x,hi⟩ u).trans
      (physicalStops_on_side_endpoint S i' ⟨x,hi'⟩ u').symm

end Poincare4D.H67.R3
