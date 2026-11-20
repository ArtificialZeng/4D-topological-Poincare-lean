import A2XCollar
import H2FStatementsR2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

private def segmentInReal (lo hi : WidthTwo) :
    Set.Icc lo hi ≃ₜ Set.Icc (lo : ℝ) (hi : ℝ) where
  toFun a := ⟨a.val.val, a.property⟩
  invFun r :=
    ⟨⟨r, lo.property.1.trans r.property.1, r.property.2.trans hi.property.2⟩, r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def segmentToUnit (lo hi : WidthTwo) (h : lo < hi) :
    Set.Icc lo hi ≃ₜ unitInterval :=
  (segmentInReal lo hi).trans (iccHomeoI (lo : ℝ) (hi : ℝ) h)

private theorem segmentToUnit_zero (lo hi : WidthTwo) (h : lo < hi) (a : Set.Icc lo hi) :
    segmentToUnit lo hi h a = 0 ↔ a.val = lo := by
  constructor
  · intro he
    have hr := congrArg (fun t : unitInterval => (t : ℝ)) he
    change ((a.val : ℝ) - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) = 0 at hr
    have hn : (hi : ℝ) - (lo : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (show (lo : ℝ) < (hi : ℝ) from h))
    exact Subtype.ext (sub_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right hn))
  · intro he
    apply Subtype.ext
    change ((a.val : ℝ) - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) = 0
    rw [he, sub_self, zero_div]

private theorem segmentToUnit_one (lo hi : WidthTwo) (h : lo < hi) (a : Set.Icc lo hi) :
    segmentToUnit lo hi h a = 1 ↔ a.val = hi := by
  have hp : 0 < (hi : ℝ) - (lo : ℝ) := sub_pos.mpr h
  constructor
  · intro he
    have hr := congrArg (fun t : unitInterval => (t : ℝ)) he
    change ((a.val : ℝ) - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) = 1 at hr
    have heq := (div_eq_iff hp.ne').mp hr
    exact Subtype.ext (by linarith)
  · intro he
    apply Subtype.ext
    change ((a.val : ℝ) - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ)) = 1
    rw [he, div_self hp.ne']

private def slabEdgeHomeo (K : BoundaryCollar U) (D : Set (P ⊕ U)) (lo : WidthTwo) :
    D ≃ₜ K.map '' (D ×ˢ {lo}) :=
  ((K.embedding.comp (isEmbedding_prodMkLeft lo)).homeomorphImage D).trans
    (Homeomorph.setCongr (by
      ext x
      constructor
      · rintro ⟨m,hm,rfl⟩
        exact ⟨(m,lo), ⟨hm, rfl⟩, rfl⟩
      · rintro ⟨⟨m,a⟩, ⟨hm, ha⟩, rfl⟩
        have he : a = lo := ha
        subst a
        exact ⟨m,hm,rfl⟩))

private def slabSideHomeo (K : BoundaryCollar U) (D : Set (P ⊕ U)) (lo hi : WidthTwo)
    (h : lo < hi) :
    (K.map '' (D ×ˢ Icc lo hi)) ≃ₜ (K.map '' (D ×ˢ {lo})) × unitInterval :=
  ((K.embedding.homeomorphImage (D ×ˢ Icc lo hi)).symm.trans
    (Homeomorph.Set.prod D (Icc lo hi))).trans
      ((slabEdgeHomeo K D lo).prodCongr (segmentToUnit lo hi h))

private theorem slabSideHomeo_height (K : BoundaryCollar U) (D : Set (P ⊕ U))
    (lo hi : WidthTwo) (h : lo < hi) (q : ↥(D ×ˢ Icc lo hi)) :
    (slabSideHomeo K D lo hi h ((K.embedding.homeomorphImage _) q)).2 =
      segmentToUnit lo hi h ⟨q.val.2,q.property.2⟩ := by
  simp only [slabSideHomeo, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

/-- The product over a compact patch, with its two endpoint marks and
its genuine vertical frontier side, carried by the fixed collar. -/
def footprintTriad (K : BoundaryCollar U) (B : Set (P ⊕ U)) (hB : IsCompact B)
    (lo hi : WidthTwo) (h : lo < hi) : RelTriad U where
  carrier := K.map '' (B ×ˢ Icc lo hi)
  lower := K.map '' (B ×ˢ {lo})
  upper := K.map '' (B ×ˢ {hi})
  side := K.map '' (frontier B ×ˢ Icc lo hi)
  edge := K.map '' (frontier B ×ˢ {lo})
  boundary := K.map '' (B ×ˢ {lo}) ∪ K.map '' (frontier B ×ˢ Icc lo hi) ∪
    K.map '' (B ×ˢ {hi})
  compact := (hB.prod isClosed_Icc.isCompact).image K.map.continuous
  lower_compact := (hB.prod isCompact_singleton).image K.map.continuous
  upper_compact := (hB.prod isCompact_singleton).image K.map.continuous
  side_compact := ((hB.of_isClosed_subset isClosed_frontier hB.isClosed.frontier_subset).prod
    isClosed_Icc.isCompact).image K.map.continuous
  lower_in := image_mono (Set.prod_mono_right (singleton_subset_iff.mpr ⟨le_rfl,h.le⟩))
  upper_in := image_mono (Set.prod_mono_right (singleton_subset_iff.mpr ⟨h.le,le_rfl⟩))
  side_in := image_mono (Set.prod_mono_left hB.isClosed.frontier_subset)
  boundary_eq := rfl
  edge_eq := by
    rw [← Set.image_inter K.embedding.injective]
    congr 1
    ext x
    constructor
    · rintro ⟨hm, ha⟩
      have he : x.2 = lo := ha
      exact ⟨⟨hm, ⟨he.ge, he.trans_le h.le⟩⟩,
        ⟨hB.isClosed.frontier_subset hm,ha⟩⟩
    · exact fun hx => ⟨hx.1.1,hx.2.2⟩
  side_chart := slabSideHomeo K (frontier B) lo hi h
  side_lower := by
    intro x
    obtain ⟨q,rfl⟩ := (K.embedding.homeomorphImage (frontier B ×ˢ Icc lo hi)).surjective x
    rw [slabSideHomeo_height, segmentToUnit_zero]
    change K.map q.val ∈ K.map '' (B ×ˢ {lo}) ↔ q.val.2 = lo
    rw [K.embedding.injective.mem_set_image]
    exact ⟨fun hq => hq.2, fun ha => ⟨hB.isClosed.frontier_subset q.property.1,ha⟩⟩
  side_upper := by
    intro x
    obtain ⟨q,rfl⟩ := (K.embedding.homeomorphImage (frontier B ×ˢ Icc lo hi)).surjective x
    rw [slabSideHomeo_height, segmentToUnit_one]
    change K.map q.val ∈ K.map '' (B ×ˢ {hi}) ↔ q.val.2 = hi
    rw [K.embedding.injective.mem_set_image]
    exact ⟨fun hq => hq.2, fun ha => ⟨hB.isClosed.frontier_subset q.property.1,ha⟩⟩

def carveFootprint (K : BoundaryCollar U) (B : Set (P ⊕ U)) (hB : IsCompact B)
    (lo hi : WidthTwo) (h : lo < hi) : CarvedSlab K (footprintTriad K B hB lo hi h) where
  base := B
  lo := lo
  hi := hi
  lo_lt := h
  base_compact := hB
  carrier_eq := rfl
  faces_eq := Or.inl ⟨rfl,rfl⟩
  side_lines := by
    intro m a hm a' ha'
    change K.map (m,a) ∈ K.map '' (frontier B ×ˢ Icc lo hi) at hm
    rw [K.embedding.injective.mem_set_image] at hm
    exact ⟨(m,a'), ⟨hm.1,ha'⟩, rfl⟩

end Poincare4D.A2X
