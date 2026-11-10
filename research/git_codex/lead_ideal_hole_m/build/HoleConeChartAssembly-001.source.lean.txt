import StarLikeSubtype
import StarLikeEmbed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking

/-- The NOTE 4 construction: a compact-star embedding whose open star has open
image gives a star-like chart of the prescribed closed star. -/
theorem chart_of_star_embedding {Z X : Type} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [TopologicalSpace X] {q r : Z → ℝ} (hq : UpperSemicontinuous q) (hq0 : ∀ z, 0 ≤ q z)
    (hr : Continuous r) (hqr : ∀ z, q z < r z) (f : ↥(closedStar r) → X)
    (hf : Topology.IsEmbedding f)
    (hopen : IsOpen (f '' {w : ↥(closedStar r) | w.val ∈ openStar r})) {T : Set X}
    (himg : f '' {w : ↥(closedStar r) | w.val ∈ starLike q} = T) : Nonempty (StarLikeChart T) := by
  have hrpos : ∀ z, 0 < r z := fun z => (hq0 z).trans_lt (hqr z)
  have hqs : starLike q ⊆ openStar r := closedStar_subset_openStar hqr
  have hTo : (starLike q).Nonempty := by
    let z : Z := Classical.choice inferInstance
    exact ⟨Cone.mk (z,0),mk_mem_closedStar (hq0 z)⟩
  let c0 : StarLikeChart (starLike q) :=
    { Z := Z
      k := (Homeomorph.refl (Cone Z)).toPartialHomeomorph
      isOpen_source := isOpen_univ
      isOpen_target := isOpen_univ
      q := q
      usc_q := hq
      nonneg_q := hq0
      subset_source := subset_univ _
      image_eq := by simp }
  obtain ⟨cSub⟩ := Poincare4D.StarLikeSubtype.starLikeSubtype_holds.1 (isOpen_openStar hr hrpos)
    hqs (subset_refl (openStar r)) hTo ⟨c0⟩
  let inc : ↥(openStar r) → ↥(closedStar r) := Set.inclusion (openStar_subset_closedStar r)
  have hi : Topology.IsOpenEmbedding inc := Topology.IsOpenEmbedding.inclusion
    (openStar_subset_closedStar r) ((isOpen_openStar hr hrpos).preimage continuous_subtype_val)
  let fO : ↥(openStar r) → X := f ∘ inc
  have hrange : range fO = f '' {w : ↥(closedStar r) | w.val ∈ openStar r} := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨inc w,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w.val,hw⟩,rfl⟩
  have hfO : Topology.IsOpenEmbedding fO := ⟨hf.comp hi.isEmbedding,hrange ▸ hopen⟩
  have hTsub : (Subtype.val ⁻¹' starLike q : Set ↥(openStar r)).Nonempty := by
    obtain ⟨w,hw⟩ := hTo
    exact ⟨⟨w,hqs hw⟩,hw⟩
  have himage : fO '' (Subtype.val ⁻¹' starLike q : Set ↥(openStar r)) = T := by
    rw [← himg]
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨inc w,hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w.val,hqs hw⟩,hw,rfl⟩
  rw [← himage]
  exact Poincare4D.StarLikeSubtype.starLikeEmbed_holds fO hfO hTsub ⟨cSub⟩

end Poincare4D.IdealDesign.HoleParam
