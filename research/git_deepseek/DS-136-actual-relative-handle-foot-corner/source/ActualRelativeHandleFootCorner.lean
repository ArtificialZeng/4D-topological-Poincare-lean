import OriginalBoundaryCompatibleNeatFamily
import ActualEnlargedTailConnectivity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualRelativeHandleFootCorner
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily OriginalCollaredNeatTubeFamily BoundaryCompatibleNeatFamily
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart ActualEnlargedTailConnectivity
  RetainedClosedComponents NeatTubeAmbientChart
variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]
variable {f : M → ℝ} {a : ℝ} {n : ℕ} {D : Set M}
  {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
  {T : ∀ i, RegularArcTube D (p i) (q i)}
  {B : TransverseTubeFamily f a D p q γ V T}
  {g : X → ℝ} {ι : M → X}
  {C : RetainedTubeFamily B {x : M | ι x ∈ retained {y : X | a ≤ g y}}}
-- F:BoundaryCompatibleFamily C g ι has true halfspaces on WHOLE parent foot disks.
-- Construct half-radius family internally; prove the actual two-foot corner membership below.

/-- The literal parent neat tube of `F` at a finite index. -/
def parentTube (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    NeatTube ((C.pieces x.1).piece x.2) f a
      {x : M | ι x ∈ retained {y : X | a ≤ g y}} :=
  (F.charted.collars x).neat

@[simp] theorem parentTube_eq (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    parentTube F x = (F.charted.collars x).neat := rfl

/-- Exact half of the parent radius: `R_x / 2`. -/
def halfRadius (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) : ℝ :=
  (parentTube F x).radius / 2

theorem halfRadius_pos (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) : 0 < halfRadius F x :=
  half_pos (parentTube F x).radius_pos

theorem halfRadius_le (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    halfRadius F x ≤ (parentTube F x).radius :=
  half_le_self (parentTube F x).radius_pos.le

/-- The SAME parent correction, chart labels and protected regions, with the
literal half radius `R_x/2` obtained by `restrictRadius`. -/
def halfTube (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    NeatTube ((C.pieces x.1).piece x.2) f a
      {x : M | ι x ∈ retained {y : X | a ≤ g y}} :=
  NeatTubeAmbientChart.restrictRadius (parentTube F x) (halfRadius F x)
    (halfRadius_pos F x) (halfRadius_le F x)

/-- CP1: the genuine finite neat family obtained from the same parent data by
restricting each parent normal radius to exactly `R_x/2`. Protected regions,
corrections and chart labels are the parent ones, so actual disjointness is
inherited from the whole parent closed images. -/
def halfFamily (F : BoundaryCompatibleFamily C g ι) : FiniteNeatTubeFamily C where
  regions := F.charted.family.regions
  open_regions := F.charted.family.open_regions
  old_ranges := F.charted.family.old_ranges
  regions_subset := F.charted.family.regions_subset
  regions_disjoint := F.charted.family.regions_disjoint
  tubes := halfTube F
  ranges := by
    intro x
    refine (NeatTubeAmbientChart.restrictRadius_range_subset (parentTube F x)
      (halfRadius F x) (halfRadius_pos F x) (halfRadius_le F x)).trans ?_
    change range ((F.charted.collars x).neat).map ⊆ F.charted.family.regions x
    rw [F.charted.same_neat x]
    exact F.charted.family.ranges x
  disjoint := by
    intro x y hxy
    have hx : range ((halfTube F x).map) ⊆
        range (F.charted.family.tubes x).map := by
      refine (NeatTubeAmbientChart.restrictRadius_range_subset (parentTube F x)
        (halfRadius F x) (halfRadius_pos F x) (halfRadius_le F x)).trans ?_
      change range ((F.charted.collars x).neat).map ⊆
        range (F.charted.family.tubes x).map
      rw [F.charted.same_neat x]
    have hy : range ((halfTube F y).map) ⊆
        range (F.charted.family.tubes y).map := by
      refine (NeatTubeAmbientChart.restrictRadius_range_subset (parentTube F y)
        (halfRadius F y) (halfRadius_pos F y) (halfRadius_le F y)).trans ?_
      change range ((F.charted.collars y).neat).map ⊆
        range (F.charted.family.tubes y).map
      rw [F.charted.same_neat y]
    exact (F.charted.family.disjoint hxy).mono hx hy

/-- The new tube radius is EXACTLY `R_x/2`. -/
@[simp] theorem halfFamily_radius (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    ((halfFamily F).tubes x).radius = (parentTube F x).radius / 2 := rfl

theorem halfFamily_radius_pos (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    0 < ((halfFamily F).tubes x).radius := by
  rw [halfFamily_radius]
  exact half_pos (parentTube F x).radius_pos

/-- Whole new ranges lie in the whole parent closed image. -/
theorem halfFamily_range_subset_parent (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    range ((halfFamily F).tubes x).map ⊆ range (parentTube F x).map :=
  NeatTubeAmbientChart.restrictRadius_range_subset (parentTube F x) (halfRadius F x)
    (halfRadius_pos F x) (halfRadius_le F x)

/-- Whole new ranges lie in the SAME bare parent tube range. -/
theorem halfFamily_range_subset_family (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    range ((halfFamily F).tubes x).map ⊆ range (F.charted.family.tubes x).map := by
  refine (halfFamily_range_subset_parent F x).trans ?_
  change range ((F.charted.collars x).neat).map ⊆
    range (F.charted.family.tubes x).map
  rw [F.charted.same_neat x]

/-- The literal map of the own new tube is the parent map through the literal
normal inclusion. -/
theorem halfFamily_map_eq (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count)
    (z : ClosedArcTubeDomain (halfRadius F x)) :
    ((halfFamily F).tubes x).map z =
      (parentTube F x).map (NeatTubeAmbientChart.tubeDomainInclusion
        (halfRadius_le F x) z) :=
  NeatTubeAmbientChart.restrictRadius_map (parentTube F x) (halfRadius F x)
    (halfRadius_pos F x) (halfRadius_le F x) z

/-- The source-safe parent chart reads the same point as the whole parent tube
map, restricted only through the SAME global formula. -/
theorem parentChart_eq_map (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count)
    (z : ClosedArcTubeDomain (parentTube F x).radius) :
    (F.halfspaces x).chart ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) =
      (parentTube F x).map z := by
  rw [F.same_chart x]
  exact (F.charted.global_formula x ((z.1 : ℝ), (z.2 : Fin 3 → ℝ))).trans rfl

/-- Literal enlargement membership, unfolded. -/
theorem mem_enlargedTail_iff (F : BoundaryCompatibleFamily C g ι) (y : M) :
    y ∈ enlargedTail (halfFamily F) ↔
      y ∈ ({x : M | ι x ∈ retained {y : X | a ≤ g y}} : Set M) ∨
        ∃ x : Σ i : Fin n, Fin (C.pieces i).count,
          y ∈ range ((halfFamily F).tubes x).map := by
  rw [enlargedTail]
  simp only [mem_union, mem_iUnion]

/-- A parent point with time in `[0,1]` and norm at most the parent radius is
literally in the whole parent closed image. -/
theorem parentChart_mem_range (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) (t : ℝ) (v : Fin 3 → ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : ‖v‖ ≤ (parentTube F x).radius) :
    (F.halfspaces x).chart (t, v) ∈ range (parentTube F x).map := by
  let z : ClosedArcTubeDomain (parentTube F x).radius :=
    (⟨t, ⟨ht0, ht1⟩⟩, ⟨v, by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩)
  refine ⟨z, ?_⟩
  simpa [z] using (parentChart_eq_map F x z).symm

/-- A parent point with time in `[0,1]` and norm at most `R_x/2` is literally in
the own half-radius closed image. -/
theorem halfTube_mem_range (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) (t : ℝ) (v : Fin 3 → ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : ‖v‖ ≤ halfRadius F x) :
    (F.halfspaces x).chart (t, v) ∈ range ((halfFamily F).tubes x).map := by
  let z : ClosedArcTubeDomain (halfRadius F x) :=
    (⟨t, ⟨ht0, ht1⟩⟩, ⟨v, by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩)
  refine ⟨z, ?_⟩
  rw [halfFamily_map_eq]
  simpa [z, NeatTubeAmbientChart.tubeDomainInclusion] using
    (parentChart_eq_map F x
      (NeatTubeAmbientChart.tubeDomainInclusion (halfRadius_le F x) z)).symm

/-- Converse normal bound: an own half-tube point that is also the parent image
of the SAME time and vector has norm at most `R_x/2`. -/
theorem halfTube_mem_range_normal_le (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) (t : ℝ) (v : Fin 3 → ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : ‖v‖ ≤ (parentTube F x).radius)
    (hp : (F.halfspaces x).chart (t, v) ∈
      range ((halfFamily F).tubes x).map) :
    ‖v‖ ≤ halfRadius F x := by
  obtain ⟨z, hz⟩ := hp
  have hz' : (parentTube F x).map
      (NeatTubeAmbientChart.tubeDomainInclusion (halfRadius_le F x) z) =
      (F.halfspaces x).chart (t, v) :=
    (halfFamily_map_eq F x z).symm.trans hz
  let zx : ClosedArcTubeDomain (parentTube F x).radius :=
    (⟨t, ⟨ht0, ht1⟩⟩, ⟨v, by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩)
  have hzx : (parentTube F x).map zx = (F.halfspaces x).chart (t, v) := by
    simpa [zx] using (parentChart_eq_map F x zx).symm
  have heq : NeatTubeAmbientChart.tubeDomainInclusion (halfRadius_le F x) z = zx :=
    (parentTube F x).embedding.toIsEmbedding.injective (hz'.trans hzx.symm)
  have hvz : (z.2 : Fin 3 → ℝ) = v := by
    have h := congrArg (fun w : ClosedArcTubeDomain (parentTube F x).radius =>
      (w.2 : Fin 3 → ℝ)) heq
    simpa [NeatTubeAmbientChart.tubeDomainInclusion, zx] using h
  have hzr : ‖(z.2 : Fin 3 → ℝ)‖ ≤ halfRadius F x := by
    have h := Metric.mem_closedBall.mp z.2.property
    rw [dist_zero_right] at h
    calc ‖(z.2 : Fin 3 → ℝ)‖ ≤ ((halfFamily F).tubes x).radius := h
      _ = halfRadius F x := halfFamily_radius F x
  calc ‖v‖ = ‖(z.2 : Fin 3 → ℝ)‖ := by rw [hvz]
    _ ≤ halfRadius F x := hzr

/-- The own parent point cannot be in the closed image of any OTHER new tube:
the whole parent images are disjoint. -/
theorem not_mem_other_half_range (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count)
    {y : Σ i : Fin n, Fin (C.pieces i).count} (hxy : x ≠ y) {w : M}
    (hwx : w ∈ range (parentTube F x).map) :
    w ∉ range ((halfFamily F).tubes y).map := by
  intro hwy
  have hwy' : w ∈ range (F.charted.family.tubes y).map :=
    halfFamily_range_subset_family F y hwy
  have hwx' : w ∈ range (F.charted.family.tubes x).map := by
    have h := hwx
    rw [show (parentTube F x) = F.charted.family.tubes x by
      rw [parentTube_eq, F.charted.same_neat x]] at h
    exact h
  exact (Set.disjoint_left.mp (F.charted.family.disjoint hxy)) hwx' hwy'

/-- Source and `D` safety on the initial collar, from the parent halfspace. -/
theorem source_safe_initial (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) (t : ℝ) (v : Fin 3 → ℝ)
    (hv : ‖v‖ ≤ (parentTube F x).radius)
    (ht : |t| < (F.halfspaces x).width) :
    (t, v) ∈ (F.halfspaces x).chart.source ∧
      (F.halfspaces x).chart (t, v) ∈ D := by
  have h := (F.halfspaces x).initial t v hv ht
  exact ⟨h.1, h.2.1⟩

/-- Source and `D` safety on the terminal collar, from the parent halfspace. -/
theorem source_safe_terminal (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) (t : ℝ) (v : Fin 3 → ℝ)
    (hv : ‖v‖ ≤ (parentTube F x).radius)
    (ht : |t - 1| < (F.halfspaces x).width) :
    (t, v) ∈ (F.halfspaces x).chart.source ∧
      (F.halfspaces x).chart (t, v) ∈ D := by
  have h := (F.halfspaces x).terminal t v hv ht
  exact ⟨h.1, h.2.1⟩

/-- CP2: literal endpoint corner equation for the enlarged tail built from the
half-radius family, on BOTH collars of every original foot disk. The same
positive `ε_x ≤ 1/4` works for the membership equivalences and for source/`D`
safety. -/
theorem exists_actual_foot_corner (F : BoundaryCompatibleFamily C g ι)
    (x : Σ i : Fin n, Fin (C.pieces i).count) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧
      (∀ (t : ℝ) (v : Fin 3 → ℝ), ‖v‖ ≤ (parentTube F x).radius → |t| < ε →
        ((F.halfspaces x).chart (t, v) ∈ enlargedTail (halfFamily F) ↔
          t ≤ 0 ∨ ‖v‖ ≤ halfRadius F x)) ∧
      (∀ (t : ℝ) (v : Fin 3 → ℝ), ‖v‖ ≤ (parentTube F x).radius → |t - 1| < ε →
        ((F.halfspaces x).chart (t, v) ∈ enlargedTail (halfFamily F) ↔
          1 ≤ t ∨ ‖v‖ ≤ halfRadius F x)) ∧
      (∀ (t : ℝ) (v : Fin 3 → ℝ), ‖v‖ ≤ (parentTube F x).radius → |t| < ε →
        (t, v) ∈ (F.halfspaces x).chart.source ∧
          (F.halfspaces x).chart (t, v) ∈ D) ∧
      (∀ (t : ℝ) (v : Fin 3 → ℝ), ‖v‖ ≤ (parentTube F x).radius → |t - 1| < ε →
        (t, v) ∈ (F.halfspaces x).chart.source ∧
          (F.halfspaces x).chart (t, v) ∈ D) := by
  refine ⟨min (F.halfspaces x).width (1/4),
    lt_min (F.halfspaces x).width_pos (by norm_num), min_le_right _ _, ?_, ?_, ?_, ?_⟩
  · intro t v hv ht
    constructor
    · intro hmem
      rcases (mem_enlargedTail_iff F ((F.halfspaces x).chart (t, v))).mp hmem with
        hS | ⟨y, hy⟩
      · left
        exact ((F.halfspaces x).initial t v hv
          (ht.trans_le (min_le_left _ _))).2.2.mp hS
      · by_cases ht0 : t ≤ 0
        · exact Or.inl ht0
        · right
          have htpos : 0 < t := lt_of_not_ge ht0
          have ht1 : t ≤ 1 := by
            have hlt : t < 1 / 4 := (abs_lt.mp ht).2.trans_le (min_le_right _ _)
            linarith
          have hpx : (F.halfspaces x).chart (t, v) ∈ range (parentTube F x).map :=
            parentChart_mem_range F x t v htpos.le ht1 hv
          by_cases hyx : y = x
          · rw [hyx] at hy
            exact halfTube_mem_range_normal_le F x t v htpos.le ht1 hv hy
          · exact False.elim ((not_mem_other_half_range F x (Ne.symm hyx) hpx) hy)
    · intro hcorner
      rcases hcorner with ht0 | hvn
      · have hS : (F.halfspaces x).chart (t, v) ∈
            ({x : M | ι x ∈ retained {y : X | a ≤ g y}} : Set M) :=
          ((F.halfspaces x).initial t v hv
            (ht.trans_le (min_le_left _ _))).2.2.mpr ht0
        exact (mem_enlargedTail_iff F _).mpr (Or.inl hS)
      · by_cases ht0 : t ≤ 0
        · have hS : (F.halfspaces x).chart (t, v) ∈
              ({x : M | ι x ∈ retained {y : X | a ≤ g y}} : Set M) :=
            ((F.halfspaces x).initial t v hv
              (ht.trans_le (min_le_left _ _))).2.2.mpr ht0
          exact (mem_enlargedTail_iff F _).mpr (Or.inl hS)
        · have htpos : 0 < t := lt_of_not_ge ht0
          have ht1 : t ≤ 1 := by
            have hlt : t < 1 / 4 := (abs_lt.mp ht).2.trans_le (min_le_right _ _)
            linarith
          exact (mem_enlargedTail_iff F _).mpr
            (Or.inr ⟨x, halfTube_mem_range F x t v htpos.le ht1 hvn⟩)
  · intro t v hv ht
    constructor
    · intro hmem
      rcases (mem_enlargedTail_iff F ((F.halfspaces x).chart (t, v))).mp hmem with
        hS | ⟨y, hy⟩
      · left
        exact ((F.halfspaces x).terminal t v hv
          (ht.trans_le (min_le_left _ _))).2.2.mp hS
      · by_cases ht1 : 1 ≤ t
        · exact Or.inl ht1
        · right
          have htlt : t < 1 := lt_of_not_ge ht1
          have ht0 : 0 ≤ t := by
            have hle : min (F.halfspaces x).width (1/4) ≤ 1/4 := min_le_right _ _
            have hlow := (abs_lt.mp ht).1
            linarith
          have hpx : (F.halfspaces x).chart (t, v) ∈ range (parentTube F x).map :=
            parentChart_mem_range F x t v ht0 htlt.le hv
          by_cases hyx : y = x
          · rw [hyx] at hy
            exact halfTube_mem_range_normal_le F x t v ht0 htlt.le hv hy
          · exact False.elim ((not_mem_other_half_range F x (Ne.symm hyx) hpx) hy)
    · intro hcorner
      rcases hcorner with ht1 | hvn
      · have hS : (F.halfspaces x).chart (t, v) ∈
            ({x : M | ι x ∈ retained {y : X | a ≤ g y}} : Set M) :=
          ((F.halfspaces x).terminal t v hv
            (ht.trans_le (min_le_left _ _))).2.2.mpr ht1
        exact (mem_enlargedTail_iff F _).mpr (Or.inl hS)
      · by_cases ht1 : 1 ≤ t
        · have hS : (F.halfspaces x).chart (t, v) ∈
              ({x : M | ι x ∈ retained {y : X | a ≤ g y}} : Set M) :=
            ((F.halfspaces x).terminal t v hv
              (ht.trans_le (min_le_left _ _))).2.2.mpr ht1
          exact (mem_enlargedTail_iff F _).mpr (Or.inl hS)
        · have htlt : t < 1 := lt_of_not_ge ht1
          have ht0 : 0 ≤ t := by
            have hle : min (F.halfspaces x).width (1/4) ≤ 1/4 := min_le_right _ _
            have hlow := (abs_lt.mp ht).1
            linarith
          exact (mem_enlargedTail_iff F _).mpr
            (Or.inr ⟨x, halfTube_mem_range F x t v ht0 htlt.le hvn⟩)
  · intro t v hv ht
    exact source_safe_initial F x t v hv (ht.trans_le (min_le_left _ _))
  · intro t v hv ht
    exact source_safe_terminal F x t v hv (ht.trans_le (min_le_left _ _))

end Poincare4D.ActualRelativeHandleFootCorner
