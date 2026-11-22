import H2JStatements
import H2LSharpGap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J H2R5 A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The choice is made in the stronger ball-and-clearance interface. -/
def designedFit (O : AnchoredOutput seed) (i : ℕ) : SharpFittedPatches (canonicalWindows O) i :=
  Classical.choice (sharpFittedPatches_at O i)

def squeezeScale (O : AnchoredOutput seed) (i : ℕ) : ℝ :=
  (designedFit O i).b / 2

theorem squeezeScale_pos (O : AnchoredOutput seed) (i : ℕ) :
    0 < squeezeScale O i := by
  unfold squeezeScale
  positivity [(designedFit O i).b_pos]

theorem squeezeScale_le (O : AnchoredOutput seed) (i : ℕ) :
    squeezeScale O i ≤ 1/8 := by
  unfold squeezeScale
  linarith [(designedFit O i).b_le]

/-- A short slab ends at level-distance b/4. The squeezed shell starts
at distance b/2, leaving an open gap for every raw correction. -/
def shortDepth (O : AnchoredOutput seed) (i : ℕ) : WidthTwo :=
  ⟨2*squeezeScale O i,⟨by linarith [squeezeScale_pos O i],by linarith [squeezeScale_le O i]⟩⟩

theorem shortDepth_pos (O : AnchoredOutput seed) (i : ℕ) :
    collarZero < shortDepth O i := by
  change 0 < 2*squeezeScale O i
  linarith [squeezeScale_pos O i]

def baseFor (O : AnchoredOutput seed) (i : ℕ) : SlabRole → Set (P ⊕ U)
  | .yAway => (designedFit O i).yAway
  | .yToward => (designedFit O i).yToward
  | .qAway => (designedFit O i).qAway
  | .qToward => (designedFit O i).qToward

theorem baseFor_compact (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    IsCompact (baseFor O i j) := by
  let D := designedFit O i
  cases j
  · exact D.yAway_compact
  · exact D.yToward_compact
  · exact D.qAway_compact
  · exact D.qToward_compact

theorem baseFor_side (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    baseFor O i j ⊆ endBases U (slabSide O i j) := by
  let D := designedFit O i
  cases j
  · exact D.yAway_side
  · exact D.yToward_side
  · exact D.qAway_side
  · exact D.qToward_side

theorem baseFor_resident (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    (interior (baseFor O i j)).Nonempty := by
  let D := designedFit O i
  cases j
  · obtain ⟨x,hx,_⟩ := D.yAway_resident
    exact ⟨x,hx⟩
  · exact D.yToward_interior
  · exact D.qAway_interior
  · exact D.qToward_interior

theorem bases_at_different_ends {s t : H1.Handle.Side} (h : s ≠ t) :
    Disjoint (endBases U s) (endBases U t) := by
  cases s <;> cases t
  · exact False.elim (h rfl)
  · exact disjoint_left.2 (by rintro _ ⟨p,rfl⟩ ⟨q,hq⟩; cases hq)
  · exact disjoint_left.2 (by rintro _ ⟨p,rfl⟩ ⟨q,hq⟩; cases hq)
  · exact False.elim (h rfl)

theorem lowerSide_ne_upper (O : AnchoredOutput seed) (i : ℕ) :
    lowerSide (canonicalWindows O) i ≠ upperSide (canonicalWindows O) i := by
  rcases sides_opposite (canonicalWindows O) i with h | h <;> rw [h.1,h.2] <;> decide

theorem away_off_upper (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (h : slabSide O i j = upperSide (canonicalWindows O) i) :
    Disjoint (baseFor O i .yAway) (baseFor O i j) :=
  (bases_at_different_ends (U := U) (by rw [h]; exact lowerSide_ne_upper O i)).mono
    (baseFor_side O i .yAway) (baseFor_side O i j)

theorem baseFor_pairwise (O : AnchoredOutput seed) (i : ℕ) :
    Pairwise (fun j k => Disjoint (baseFor O i j) (baseFor O i k)) := by
  intro j k h
  let D := designedFit O i
  cases j <;> cases k
  all_goals try exact False.elim (h rfl)
  · exact away_off_upper O i _ rfl
  · exact away_off_upper O i _ rfl
  · exact away_off_upper O i _ rfl
  · exact (away_off_upper O i _ rfl).symm
  · exact D.yToward_disjoint_qAway
  · exact D.yToward_disjoint_qToward
  · exact (away_off_upper O i _ rfl).symm
  · exact D.yToward_disjoint_qAway.symm
  · exact D.qAway_disjoint_qToward
  · exact (away_off_upper O i _ rfl).symm
  · exact D.yToward_disjoint_qToward.symm
  · exact D.qAway_disjoint_qToward.symm

def slabTriad (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) : RelTriad U :=
  footprintTriad (boundaryCollar U) (baseFor O i j) (baseFor_compact O i j)
    collarZero (shortDepth O i) (shortDepth_pos O i)

def slabCarving (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    CarvedSlab (boundaryCollar U) (slabTriad O i j) :=
  carveFootprint (boundaryCollar U) (baseFor O i j) (baseFor_compact O i j)
    collarZero (shortDepth O i) (shortDepth_pos O i)

def Yslabs (O : AnchoredOutput seed) (i : ℕ) : SlabPair (boundaryCollar U) :=
  ⟨slabTriad O i .yAway,slabTriad O i .yToward,slabCarving O i .yAway,slabCarving O i .yToward⟩

def Qslabs (O : AnchoredOutput seed) (i : ℕ) : SlabPair (boundaryCollar U) :=
  ⟨slabTriad O i .qAway,slabTriad O i .qToward,slabCarving O i .qAway,slabCarving O i .qToward⟩

def slabsFor (O : AnchoredOutput seed) (L : Layout (canonicalWindows O)) : SlabLayout L :=
  ⟨boundaryCollar U,Yslabs O,Qslabs O⟩

def freeBand (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  level U ⁻¹' Ioo (3*squeezeScale O i/8) (1-3*squeezeScale O i/8)

theorem freeBand_open (O : AnchoredOutput seed) (i : ℕ) : IsOpen (freeBand O i) :=
  isOpen_Ioo.preimage (continuous_level U)

theorem freeBand_off_slab (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    Disjoint (freeBand O i) (slabTriad O i j).carrier := by
  apply disjoint_left.2
  rintro _ hx ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
  have hlev := level_of_footprint (baseFor_side O i j hp) a
  have hdepth : (a : ℝ) ≤ 2*squeezeScale O i := ha.2
  have h := squeezeScale_pos O i
  change level U ((boundaryCollar U).map (p,a)) ∈
    Ioo (3*squeezeScale O i/8) (1-3*squeezeScale O i/8) at hx
  rw [hlev] at hx
  split at hx
  · linarith [hx.1]
  · linarith [hx.2]

theorem freeBand_off_slabs (O : AnchoredOutput seed) (i : ℕ) :
    Disjoint (freeBand O i) ((Yslabs O i).carrier ∪ (Qslabs O i).carrier) :=
  (disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨freeBand_off_slab O i .yAway,
    freeBand_off_slab O i .yToward⟩,disjoint_union_right.2 ⟨freeBand_off_slab O i .qAway,
    freeBand_off_slab O i .qToward⟩⟩)

theorem slab_carriers_pairwise (O : AnchoredOutput seed) (i : ℕ) :
    Pairwise (fun j k => Disjoint (slabTriad O i j).carrier (slabTriad O i k).carrier) := by
  intro j k h
  apply disjoint_left.2
  rintro x ⟨p,hp,rfl⟩ ⟨q,hq,hqp⟩
  have he := (boundaryCollar U).embedding.injective hqp
  subst q
  exact (disjoint_left.1 (baseFor_pairwise O i h)) hp.1 hq.1

theorem zero_middle_base_free (O : AnchoredOutput seed) (p : P)
    (hp : bottom (U : Set P) p ∈ frontier (tail (canonicalWindows O) ((canonicalWindows O).middle 0))) :
    Sum.inl p ∉ baseFor O 0 .yAway := by
  intro h
  have hc := (designedFit O 0).lower_clear (Sum.inl p) h
  rw [show foot U (Sum.inl p) = bottom (U : Set P) p from (boundaryCollar U).base_bottom p] at hc
  have hcl := (O.ends.raw.closed _).frontier_subset hp
  have hfm := ((canonical_selection O).1.2.2.1 0).1
  rcases hc with h' | h'
  · exact h'.2 hcl
  · exact h' (interior_subset (e1a_nested_interior O hfm hcl))

end Poincare4D.H2K
