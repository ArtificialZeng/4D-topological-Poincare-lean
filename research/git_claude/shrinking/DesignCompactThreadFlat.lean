import DesignCompactStep2

/-!
# CL-003-COMPACTTHREADFLAT, Delivery B — the original compact quotient map and flatness of the images

For any compact `K` containing the core `D.stage e 0`, the literal restriction
`restrictPiece (D.designQuotMap e he) K : K → D.designQuotMap e he '' K` of the original quotient map is used. It is
continuous by `continuous_restrictPiece` and onto by `surjective_restrictPiece`, both existing APIs.

* `nearHomeomorphismRel_threadDisk_on_compact`: per-disk Lemma 8.1 on `K`, by `nearHomeomorphismRel_restrictPiece`
  with `C = K`. The root disk uses `shrinksInside_rel_stage`; a high child uses `shrinksInside_rel_disk` with the
  shifted defining sequence `shiftAdd`, as in `DesignDiskLemma81.lean`. The stages lie in `K` by
  `stage_subset_stage_zero` and the hypothesis `hcore`. No ambient approximation is restricted, and no image equality
  is presumed.
* **`exists_compact_thread_flat_images`**: for the concrete `K` of Delivery A, every selected disk is an interior
  flat 2-cell of `K`, the restricted map is a relative near-homeomorphism rel each disk, and the image of each disk
  is an interior flat 2-cell of the compact image `π '' K`, by `NearHomeomorphismRel.image_flatTwoCell`.
* Also on any `K`: `threadDisk_image_null_on_compact`, `threadDisk_image_pairwise_disjoint_on_compact`,
  `compactSpace_image_of_compact`.

Honest limit: this is not `hflat₂` for a second quotient. That needs the original second quotient and the
identification of its nontrivial fibres with these image disks, which is not done here. Also not done: Step 3, the
actual Freedman `α`, arbitrary Casson standardness, DET, Poincaré.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.DesignTree

open Set Metric Topology Function

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

include he

/-- **Per-disk Lemma 8.1 on any compact enlargement `K` of the core.** -/
theorem nearHomeomorphismRel_threadDisk_on_compact {K : Set X} (hK : IsCompact K) (hcore : D.stage e 0 ⊆ K)
    (i : D.ThreadDiskIndex) :
    NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K) {x : K | (x : X) ∈ D.threadDisk e i} := by
  rcases i with ⟨⟩ | ⟨k, a⟩
  · exact nearHomeomorphismRel_restrictPiece (D.continuous_designQuotMap e he)
      (D.definingSequenceData_designQuotMap e he) (D.shrinksInside_rel_stage e he) hK
      (fun j => (D.stage_subset_stage_zero e j).trans hcore)
  · exact nearHomeomorphismRel_restrictPiece (D.continuous_designQuotMap e he)
      ((D.definingSequenceData_designQuotMap e he).shiftAdd (D.stage_succ_subset e) (k + 1))
      (D.shrinksInside_rel_disk e he (k + 1) a.val) hK
      (fun j => (D.stage_subset_stage_zero e (k + 1 + j)).trans hcore)

/-- The literal restriction is continuous (existing `continuous_restrictPiece`). -/
theorem continuous_restrictPiece_designQuotMap (K : Set X) :
    Continuous (restrictPiece (D.designQuotMap e he) K) :=
  continuous_restrictPiece (D.continuous_designQuotMap e he) K

/-- The compact image is a compact space. -/
theorem compactSpace_image_of_compact {K : Set X} (hK : IsCompact K) :
    CompactSpace (D.designQuotMap e he '' K) :=
  isCompact_iff_compactSpace.1 (hK.image (D.continuous_designQuotMap e he))

/-- **CL-003-COMPACTTHREADFLAT, Delivery B.** -/
theorem exists_compact_thread_flat_images :
    ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
      ∀ i : D.ThreadDiskIndex,
        IsFlatTwoCell {x : K | (x : X) ∈ D.threadDisk e i} ∧
        NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K)
          {x : K | (x : X) ∈ D.threadDisk e i} ∧
        IsFlatTwoCell
          ((restrictPiece (D.designQuotMap e he) K) '' {x : K | (x : X) ∈ D.threadDisk e i}) := by
  obtain ⟨δ, hδ, hδe⟩ := exists_cthickening_subset_source e he
  have hK := isCompact_compactNbhd e hδe
  have hint := D.stage_zero_subset_interior_compactNbhd e hδ hδe
  refine ⟨compactNbhd e δ, hK, hint, compactNbhd_subset_target e hδe, fun i => ?_⟩
  have hflat := D.threadDisk_flat_compactNbhd e he hδ hδe i
  have hrel := D.nearHomeomorphismRel_threadDisk_on_compact e he hK (hint.trans interior_subset) i
  exact ⟨hflat, hrel, hrel.image_flatTwoCell hflat⟩

/-- Nullity of the images in any compact image subtype. -/
theorem threadDisk_image_null_on_compact (K : Set X) :
    NullFamily (fun i => restrictPiece (D.designQuotMap e he) K '' {x : K | (x : X) ∈ D.threadDisk e i}) := by
  intro ε hε
  refine (D.threadDisk_image_null e he ε hε).subset ?_
  rintro i ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, hd⟩
  exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, hd⟩

/-- Pairwise disjointness of the images in any compact image subtype. -/
theorem threadDisk_image_pairwise_disjoint_on_compact (K : Set X) :
    Pairwise (fun i j : D.ThreadDiskIndex =>
      Disjoint (restrictPiece (D.designQuotMap e he) K '' {x : K | (x : X) ∈ D.threadDisk e i})
        (restrictPiece (D.designQuotMap e he) K '' {x : K | (x : X) ∈ D.threadDisk e j})) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  exact hij (D.threadDisk_fiber_unique e he hx hy (congrArg Subtype.val hyx).symm)

end Poincare4D.BingShrinking.Whitehead.DesignTree

#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nearHomeomorphismRel_threadDisk_on_compact
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_compact_thread_flat_images
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_image_null_on_compact
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_image_pairwise_disjoint_on_compact
