import Poincare4D.AdmissibleDiagram
import Poincare4D.FlatReplacementCellMap

/-!
# An actual local replacement of an admissible sphere diagram

The inverse-image-cell map and its boundary identity are constructed from the
actual flat chart and stretching map. Explicit replacement maps, exact singular
part identities, proved part regularity, and the glued exact common graph
then construct the new admissible diagram. No replacement step is a field.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D

open LocalReplacementAdmissibility LocalReplacementCommonGraph FlatReplacementCellMap

namespace AdmissibleDiagram

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- The sphere of an actual full Euclidean chart misses the interior of its
closed cell. This remains true for the expanded chart. -/
theorem chart_sphere_disjoint_interior
    {φ : EuclideanSpace ℝ (Fin 4) → Z} (hφ : IsOpenEmbedding φ) :
    Disjoint (φ '' sphere 0 1) (interior (φ '' closedBall 0 1)) := by
  apply disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ hxin
  have hxpre : x ∈ φ ⁻¹' interior (φ '' closedBall 0 1) := hxin
  rw [hφ.isOpenMap.preimage_interior_eq_interior_preimage hφ.continuous,
    preimage_image_eq _ hφ.injective, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)] at hxpre
  exact (mem_ball_zero_iff.mp hxpre).ne (mem_sphere_zero_iff_norm.mp hx)

/-- A concrete flat-cell local replacement preserves every primitive property
of an admissible diagram. The actual stretching map is an input; the cell map,
new base map, new relation, and exact common-part homeomorphism are constructed.
No global fiber-diameter hypothesis is imposed on this local operation. -/
theorem localReplacement (d : AdmissibleDiagram X Y Z)
    {φ : EuclideanSpace ℝ (Fin 4) → Z} (hφ : IsOpenEmbedding φ)
    (i : Z ≃ₜ Z) {U : Set Z} (hU : IsClosed U)
    (hUB : U ⊆ interior (φ '' closedBall 0 1))
    (hiU : ∀ a ∈ U, i a = a)
    (hboundaryU : Disjoint (frontier U) (SingularValues d.r ∪ SingularValues d.s))
    (hBF : Disjoint (φ '' closedBall 0 1) (closure (SingularValues d.s)))
    (hbig : closure (SingularValues d.r ∪ SingularValues d.s) ⊆
      interior (i '' (φ '' closedBall 0 1)))
    (hperturb : MutuallySeparated (SingularValues d.r \ U)
      ((i ⁻¹' SingularValues d.r) \ U))
    {N : Relation X Y} (hRN : d.relation ⊆ N)
    (hrect : (d.r ⁻¹' (φ '' closedBall 0 1)) ×ˢ
      (d.s ⁻¹' (φ '' closedBall 0 1)) ⊆ N) :
    ∃ d' : AdmissibleDiagram X Y Z,
      d'.r = d.r ∧ d'.relation ⊆ N ∧
      (SingularValues d'.r \ SingularValues d'.s =
        (SingularValues d.r \ SingularValues d.s) \ U) ∧
      (SingularValues d'.s \ SingularValues d'.r =
        (SingularValues d.s \ SingularValues d.r) ∪ ((i ⁻¹' SingularValues d.r) \ U)) ∧
      (SingularValues d'.r ∩ SingularValues d'.s =
        (SingularValues d.r ∩ SingularValues d.s) ∪
          ((SingularValues d.r \ SingularValues d.s) ∩ U)) ∧
      ∀ P : Set Z, Disjoint P (φ '' closedBall 0 1) →
        EqOn d'.s d.s (d.s ⁻¹' P) ∧ d'.s ⁻¹' P = d.s ⁻¹' P ∧
        d'.relation ∩ ((d.r ⁻¹' P) ×ˢ (univ : Set Y)) =
          d.relation ∩ ((d.r ⁻¹' P) ×ˢ (univ : Set Y)) := by
  classical
  let : CompactSpace X := d.sourceSphere.symm.compactSpace
  let : CompactSpace Y := d.targetSphere.symm.compactSpace
  let B : Set Z := φ '' closedBall 0 1
  let B' : Set Z := i '' B
  let A : Set Z := SingularValues d.r \ SingularValues d.s
  let Beta : Set Z := SingularValues d.s \ SingularValues d.r
  let C : Set Z := SingularValues d.r ∩ SingularValues d.s
  have hE : A ∪ C = SingularValues d.r := by
    ext a
    constructor
    · exact fun h => h.elim (fun hx => hx.1) (fun hx => hx.1)
    · intro ha
      by_cases hb : a ∈ SingularValues d.s
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inl ⟨ha, hb⟩
  have hF : Beta ∪ C = SingularValues d.s := by
    ext a
    constructor
    · exact fun h => h.elim (fun hx => hx.1) (fun hx => hx.2)
    · intro ha
      by_cases hb : a ∈ SingularValues d.r
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨ha, hb⟩
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hφ.continuous).isClosed
  have hB' : IsClosed B' := i.isClosedMap _ hB
  have hclEr : closure (SingularValues d.r) ⊆ interior B' :=
    (closure_mono subset_union_left).trans hbig
  have hsourceBoundary : Disjoint (i '' (φ '' sphere 0 1)) (closure (SingularValues d.r)) := by
    have hdisj := chart_sphere_disjoint_interior (i.isOpenEmbedding.comp hφ)
    have hball : (i ∘ φ) '' closedBall 0 1 = B' := by
      change (fun x => i (φ x)) '' closedBall 0 1 = i '' (φ '' closedBall 0 1)
      exact (image_image i φ _).symm
    have hsphere : (i ∘ φ) '' sphere 0 1 = i '' (φ '' sphere 0 1) :=
      (image_image i φ _).symm
    rw [hball, hsphere] at hdisj
    exact hdisj.mono_right hclEr
  have hsregular : Disjoint B (SingularValues d.s) := hBF.mono_right subset_closure
  obtain ⟨j, hjboundary⟩ := exists_localReplacement_map_of_flat_geometry
    d.sourceSphere d.r d.s d.r_continuous d.s_continuous d.r_surjective d.s_surjective
    hφ i hsregular hsourceBoundary
  let s' : Y → Z := localReplacementBase d.r d.s B B' i j
  let R' : Relation X Y := localReplacementRelation d.r d.s B B' U i j d.relation
  have hs' : Continuous s' := continuous_localReplacementBase d.r d.s B B' i j
    d.r_continuous d.s_continuous hB hjboundary
  have hUB' : U ⊆ B := hUB.trans interior_subset
  have hrB' : SingularValues d.r ⊆ B' := subset_closure.trans (hclEr.trans interior_subset)
  have hparts := singularPartition_localReplacementBase d.r d.s B B' i j U hUB' hiU
    rfl hrB' hsregular.symm
    (hperturb.1.mono_left subset_closure)
  have hinner : Disjoint (frontier U) (A ∪ C) := by
    rw [hE]
    exact hboundaryU.mono_right subset_union_left
  have hsmall : Disjoint B (closure (Beta ∪ C)) := by rw [hF]; exact hBF
  have hlarge : closure (A ∪ C) ⊆ interior (i '' B) := by rw [hE]; exact hclEr
  have hperturb' : MutuallySeparated ((A ∪ C) \ U) ((i ⁻¹' (A ∪ C)) \ U) := by
    rw [hE]
    exact hperturb
  obtain ⟨hAnew, hBetanew, hCnew, hABnew, hACnew, hBCnew⟩ :=
    replacement_parts_regular_and_separated i d.left_regular d.right_regular d.common_regular
      d.left_right_separated d.left_common_separated d.right_common_separated
      hB hU hinner hsmall hlarge hperturb'
  change RegularPart (Beta ∪ ((i ⁻¹' (A ∪ C)) \ U)) at hBetanew
  change MutuallySeparated (A \ U) (Beta ∪ ((i ⁻¹' (A ∪ C)) \ U)) at hABnew
  change MutuallySeparated (Beta ∪ ((i ⁻¹' (A ∪ C)) \ U)) (C ∪ (A ∩ U)) at hBCnew
  rw [hE] at hBetanew hABnew hBCnew
  have hCB : Disjoint C B := hsregular.symm.mono_left inter_subset_right
  have hsingle : ∀ x x', d.r x ∈ U → d.r x ∉ interior U → d.r x = d.r x' → x = x' := by
    intro x x' hx hxI hxx'
    by_contra hne
    exact disjoint_left.mp hboundaryU
      ((mem_frontier_iff_notMem_interior hx).mpr hxI)
      (Or.inl ⟨x, x', hne, rfl, hxx'.symm⟩)
  let k := localReplacementCommonHomeomorph d.r d.s B B' U A C i j
    d.r_continuous hs' hUB' hiU rfl hCB d.left_common_separated d.commonHomeomorph
  have hk := localReplacementCommonHomeomorph_graph d.r d.s B B' U A C i j
    d.r_continuous hs' hUB hiU rfl hCB d.left_common_separated hjboundary hsingle
    d.relation d.relation_base d.commonHomeomorph d.common_graph
  let k' : (d.r ⁻¹' (SingularValues d.r ∩ SingularValues s')) ≃ₜ
      (s' ⁻¹' (SingularValues d.r ∩ SingularValues s')) :=
    ((Homeomorph.setCongr (congrArg (fun T : Set Z => d.r ⁻¹' T) hparts.2.2)).trans k).trans
      (Homeomorph.setCongr (congrArg (fun T : Set Z => s' ⁻¹' T) hparts.2.2)).symm
  have hfull := localReplacementRelation_full d.r d.s B B' U i j d.r_surjective
    hUB' hiU rfl d.relation_base d.relation_left_full d.relation_right_full
  let d' : AdmissibleDiagram X Y Z := {
    sourceSphere := d.sourceSphere
    targetSphere := d.targetSphere
    baseSphere := d.baseSphere
    r := d.r
    s := s'
    r_continuous := d.r_continuous
    s_continuous := hs'
    r_surjective := d.r_surjective
    s_surjective := surjective_localReplacementBase d.r d.s B B' U i j d.r_surjective
      hUB' hiU rfl hjboundary d.relation_base d.relation_left_full d.relation_right_full
    relation := R'
    relation_closed := isClosed_localReplacementRelation d.r d.s B B' U i j
      d.r_continuous d.s_continuous hB hB' hU d.relation_closed
    relation_left_full := hfull.1
    relation_right_full := hfull.2
    relation_base := localReplacementRelation_base d.r d.s B B' U i j hiU hjboundary d.relation_base
    left_regular := by rw [hparts.1]; exact hAnew
    right_regular := by rw [hparts.2.1]; exact hBetanew
    common_regular := by rw [hparts.2.2]; exact hCnew
    left_right_separated := by rw [hparts.1, hparts.2.1]; exact hABnew
    left_common_separated := by rw [hparts.1, hparts.2.2]; exact hACnew
    right_common_separated := by rw [hparts.2.1, hparts.2.2]; exact hBCnew
    commonHomeomorph := k'
    common_graph := by
      intro x y
      exact hk ⟨x.1, by rw [← hparts.2.2]; exact x.2⟩
        ⟨y.1, by rw [← hparts.2.2]; exact y.2⟩ }
  refine ⟨d', rfl, ?_, hparts.1, hparts.2.1, hparts.2.2, ?_⟩
  · exact localReplacementRelation_subset d.r d.s B B' U i j hUB' hRN hrect
  · intro P hPB
    exact ⟨localReplacementBase_eqOn_protected d.r d.s B B' i j P hPB,
      localReplacementBase_preimage_protected d.r d.s B B' i j rfl P hPB,
      localReplacementRelation_protected d.r d.s B B' i j U P hUB' hPB d.relation⟩

end AdmissibleDiagram

end Poincare4D
