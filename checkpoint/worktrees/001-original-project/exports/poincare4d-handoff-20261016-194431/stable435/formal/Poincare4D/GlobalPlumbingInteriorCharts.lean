import Poincare4D.GlobalSelfPlumbing

/-!
Actual open charts away from the two gluing seams.  Both chart domains are
open subsets of the physical ambient complex plane squared.  Openness in the
whole gluing quotient is proved from the full quotient preimages.
-/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.GlobalPlumbingInteriorCharts

abbrev localSource : Set Ambient :=
  KinkyPlumbing.crossSet normalRadius portRadius

theorem isOpen_localSource : IsOpen localSource :=
  KinkyPlumbing.isOpen_crossSet _ _

theorem localSource_subset_closedCross :
    localSource ⊆ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  rintro p (h | h)
  · exact Or.inl ⟨h.1.le, h.2.le⟩
  · exact Or.inr ⟨h.1.le, h.2.le⟩

def localLift (negative : Bool) : localSource → LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm ∘
      Set.inclusion localSource_subset_closedCross

theorem isEmbedding_localLift (negative : Bool) : IsEmbedding (localLift negative) :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius ≤ portRadius)).symm.isEmbedding.comp
      (IsEmbedding.inclusion localSource_subset_closedCross)

@[simp] theorem realization_localLift (negative : Bool) (p : localSource) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (localLift negative p) = (p : Ambient) := by
  exact congrArg Subtype.val
    ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

def localRegion (negative : Bool) : Set (LocalPatch negative) :=
  KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) ⁻¹'
    localSource

theorem isOpen_localRegion (negative : Bool) : IsOpen (localRegion negative) :=
  isOpen_localSource.preimage (continuous_subtype_val.comp
    (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).continuous)

theorem range_localLift (negative : Bool) : range (localLift negative) = localRegion negative := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    change KinkyPlumbing.closedRealization negative _ (localLift negative x) ∈ localSource
    rw [realization_localLift]
    exact x.2
  · intro hp
    refine ⟨⟨KinkyPlumbing.closedRealization negative _ p, hp⟩, ?_⟩
    exact (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).symm_apply_apply p

theorem localPorts_not_mem_localRegion (negative : Bool) (a : Ports) :
    localPorts negative a ∉ localRegion negative := by
  have hr : normalRadius < portRadius := by norm_num
  have hz : ‖(a.2.1 : Plane)‖ = portRadius := mem_sphere_zero_iff_norm.mp a.2.1.2
  cases a with
  | mk b p =>
    cases b <;>
      simp only [localRegion, mem_preimage, localPorts, Bool.false_eq_true, ↓reduceIte,
        leftOuter, KinkyPlumbing.closedRealization_outerSolidTorus,
        realization_rightOuter, KinkyPlumbing.crossSet, mem_union,
        KinkyPlumbing.tube, mem_ofPred_eq, KinkyPlumbing.signedSwap_apply,
        KinkyPlumbing.norm_planeTwist] <;>
      intro h <;> rcases h with h | h
    · exact (not_lt_of_ge hz.ge) h.1
    · exact (not_lt_of_ge (hr.le.trans hz.ge)) h.1
    · exact (not_lt_of_ge (hr.le.trans hz.ge)) h.2
    · exact (not_lt_of_ge hz.ge) h.2

theorem preimage_localInclusion_image (negative : Bool) {V : Set (LocalPatch negative)}
    (hV : ∀ a, localPorts negative a ∉ V) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹' (localInclusion negative '' V) =
      Sum.inl '' V := by
  ext p
  cases p with
  | inl x =>
    constructor
    · rintro ⟨y, hy, he⟩
      have hyx := (isClosedEmbedding_localInclusion negative).injective he
      exact ⟨x, hyx ▸ hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      cases he
      exact ⟨x, hy, rfl⟩
  | inr x =>
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨a, ha, _⟩ :=
        (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts
          injective_outsidePorts y x).mp he
      exact (hV a (ha ▸ hy)).elim
    · rintro ⟨_, _, h⟩
      cases h

theorem isOpen_localInclusion_image (negative : Bool) {V : Set (LocalPatch negative)}
    (hopen : IsOpen V) (hV : ∀ a, localPorts negative a ∉ V) :
    IsOpen (localInclusion negative '' V) := by
  rw [← (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).isCoinducing.isOpen_preimage,
    preimage_localInclusion_image negative hV]
  exact isOpenMap_inl _ hopen

def localChart (negative : Bool) : localSource → Space negative :=
  localInclusion negative ∘ localLift negative

theorem range_localChart (negative : Bool) :
    range (localChart negative) = localInclusion negative '' localRegion negative := by
  rw [localChart, range_comp, range_localLift]

theorem preimage_range_localChart (negative : Bool) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹' range (localChart negative) =
      Sum.inl '' localRegion negative := by
  rw [range_localChart]
  exact preimage_localInclusion_image negative (localPorts_not_mem_localRegion negative)

theorem isOpenEmbedding_localChart (negative : Bool) :
    IsOpenEmbedding (localChart negative) := by
  refine ⟨(isClosedEmbedding_localInclusion negative).isEmbedding.comp
    (isEmbedding_localLift negative), ?_⟩
  rw [range_localChart]
  exact isOpen_localInclusion_image negative (isOpen_localRegion negative)
    (localPorts_not_mem_localRegion negative)

def outsideSource : Set Ambient :=
  {p | ‖p.1‖ < 3 ∧ portRadius < dist p.1 1 ∧
    portRadius < dist p.1 (-1) ∧ ‖p.2‖ < normalRadius}

theorem isOpen_outsideSource : IsOpen outsideSource :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_fst.dist continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_fst.dist continuous_const)).inter
        (isOpen_lt continuous_snd.norm continuous_const)))

def outsideLift : outsideSource → Outside := fun p =>
  (⟨p.1.1, ⟨mem_closedBall_zero_iff.mpr p.2.1.le, by
    rintro (h | h)
    · exact (not_lt_of_ge p.2.2.1.le) h
    · exact (not_lt_of_ge p.2.2.2.1.le) h⟩⟩,
   ⟨p.1.2, mem_closedBall_zero_iff.mpr p.2.2.2.2.le⟩)

theorem continuous_outsideLift : Continuous outsideLift :=
  ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

def outsideCoordinates : Outside → Ambient := fun p => (p.1, p.2)

theorem isEmbedding_outsideCoordinates : IsEmbedding outsideCoordinates :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

theorem isEmbedding_outsideLift : IsEmbedding outsideLift :=
  .of_comp continuous_outsideLift isEmbedding_outsideCoordinates.continuous
    IsEmbedding.subtypeVal

def outsideRegion : Set Outside := outsideCoordinates ⁻¹' outsideSource

theorem isOpen_outsideRegion : IsOpen outsideRegion :=
  isOpen_outsideSource.preimage isEmbedding_outsideCoordinates.continuous

theorem range_outsideLift : range outsideLift = outsideRegion := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2
  · intro hp
    refine ⟨⟨outsideCoordinates p, hp⟩, ?_⟩
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem outsidePorts_not_mem_outsideRegion (a : Ports) : outsidePorts a ∉ outsideRegion := by
  have hz : ‖(a.2.1 : Plane)‖ = portRadius := mem_sphere_zero_iff_norm.mp a.2.1.2
  intro h
  change ‖center a.1 + (a.2.1 : Plane)‖ < 3 ∧
    portRadius < dist (center a.1 + (a.2.1 : Plane)) 1 ∧
    portRadius < dist (center a.1 + (a.2.1 : Plane)) (-1) ∧
    ‖(a.2.2 : Plane)‖ < normalRadius at h
  cases hb : a.1
  · have hd1 : dist (center a.1 + (a.2.1 : Plane)) 1 = portRadius := by
      simp [hb, GlobalSelfPlumbing.center, dist_eq_norm, hz]
    exact (not_lt_of_ge hd1.le) h.2.1
  · have hd1 : dist (center a.1 + (a.2.1 : Plane)) (-1) = portRadius := by
      simp [hb, GlobalSelfPlumbing.center, dist_eq_norm, hz]
    exact (not_lt_of_ge hd1.le) h.2.2.1

theorem preimage_outsideInclusion_image (negative : Bool) {V : Set Outside}
    (hV : ∀ a, outsidePorts a ∉ V) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹' (outsideInclusion negative '' V) =
      Sum.inr '' V := by
  ext p
  cases p with
  | inl x =>
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨a, _, ha⟩ :=
        (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts
          injective_outsidePorts x y).mp he.symm
      exact (hV a (ha ▸ hy)).elim
    · rintro ⟨_, _, h⟩
      cases h
  | inr x =>
    constructor
    · rintro ⟨y, hy, he⟩
      have hyx := (isClosedEmbedding_outsideInclusion negative).injective he
      exact ⟨x, hyx ▸ hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      cases he
      exact ⟨x, hy, rfl⟩

theorem isOpen_outsideInclusion_image (negative : Bool) {V : Set Outside}
    (hopen : IsOpen V) (hV : ∀ a, outsidePorts a ∉ V) :
    IsOpen (outsideInclusion negative '' V) := by
  rw [← (isQuotientMap_adjunctionMk (localPorts negative) outsidePorts).isCoinducing.isOpen_preimage,
    preimage_outsideInclusion_image negative hV]
  exact isOpenMap_inr _ hopen

def outsideChart (negative : Bool) : outsideSource → Space negative :=
  outsideInclusion negative ∘ outsideLift

theorem range_outsideChart (negative : Bool) :
    range (outsideChart negative) = outsideInclusion negative '' outsideRegion := by
  rw [outsideChart, range_comp, range_outsideLift]

theorem preimage_range_outsideChart (negative : Bool) :
    adjunctionMk (localPorts negative) outsidePorts ⁻¹' range (outsideChart negative) =
      Sum.inr '' outsideRegion := by
  rw [range_outsideChart]
  exact preimage_outsideInclusion_image negative outsidePorts_not_mem_outsideRegion

theorem isOpenEmbedding_outsideChart (negative : Bool) :
    IsOpenEmbedding (outsideChart negative) := by
  refine ⟨(isClosedEmbedding_outsideInclusion negative).isEmbedding.comp
    isEmbedding_outsideLift, ?_⟩
  rw [range_outsideChart]
  exact isOpen_outsideInclusion_image negative isOpen_outsideRegion
    outsidePorts_not_mem_outsideRegion

end Poincare4D.GlobalPlumbingInteriorCharts
