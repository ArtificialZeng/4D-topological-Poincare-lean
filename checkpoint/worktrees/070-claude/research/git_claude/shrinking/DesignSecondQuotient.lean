import NullDecomposition
import DesignCompactThreadFlat

/-!
# The Step 2 second quotient of the model design (proposal `bca09740`, route 1)

Let `K` be the compact neighbourhood of Delivery A, `π = D.designQuotMap e he`, `X₁ = π '' K`, and the image disks
`imageDisk K i = restrictPiece π K '' {x : K | ↑x ∈ D.threadDisk e i}`. In the compact metric space `X₁` they are
nonempty, closed, pairwise disjoint and null, so `exists_nullQuotient` (NullDecomposition.lean) gives an actual
metric decomposition space. Hence `exists_step2_model`:

* `α₂ : X₁ → X₂` is continuous and surjective onto a compact metric space, with fibres exactly "equal, or in a common
  image disk";
* every nontrivial fibre of `α₂` is one image disk (`fiber_eq_imageDisk`);
* `hnull₂`: `LargeFiberValues α₂ δ` is finite for every `δ > 0`, by the existing
  `largeFiberValues_finite_of_nullFamily` with the identity;
* `hflat₂`: every nontrivial fibre of `α₂` is an interior flat 2-cell of `X₁`;
* `α₁ = restrictPiece π K` is a relative near-homeomorphism rel each selected disk.

These are the Step 2 inputs `hα₂`, `hα₂s`, `hnull₂` and `hflat₂` of `theorem81_assembly`, for the model design.

Not claimed: `hdisj₂`, which needs root's choice of the relative set `A`; Step 3; identification with the actual
Freedman `α` and an arbitrary Casson handle; DET; Poincaré.
-/

noncomputable section
set_option autoImplicit false

universe u

namespace Poincare4D.BingShrinking.Whitehead.DesignTree

open Set Metric Topology Function

variable (D : DesignTree) {X : Type u} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

/-- The image of a selected disk in the compact image `π '' K`. -/
def imageDisk (K : Set X) (i : D.ThreadDiskIndex) : Set (D.designQuotMap e he '' K) :=
  restrictPiece (D.designQuotMap e he) K '' {x : K | (x : X) ∈ D.threadDisk e i}

omit he in
theorem threadDisk_nonempty (i : D.ThreadDiskIndex) : (D.threadDisk e i).Nonempty := by
  have hp : ((locθ₀, (cz, 0)) : Ambient) ∈ relPlane ∩ solidTorus 2 := by
    rw [mem_relPlane_inter_iff]
    refine ⟨rfl, rfl, ?_⟩
    simp
  rcases i with ⟨⟩ | ⟨k, a⟩
  · exact ⟨_, _, hp, rfl⟩
  · exact ⟨_, _, hp, rfl⟩

include he

theorem isCompact_threadDisk (i : D.ThreadDiskIndex) : IsCompact (D.threadDisk e i) := by
  have hPc : IsCompact (relPlane ∩ solidTorus 2) := (isCompact_solidTorus 2).inter_left isClosed_relPlane
  rcases i with ⟨⟩ | ⟨k, a⟩
  · exact hPc.image_of_continuousOn (e.continuousOn.mono (inter_subset_right.trans he))
  · exact hPc.image_of_continuousOn (((D.χ (k + 1) a.val).trans e).continuousOn.mono
      (inter_subset_right.trans (D.χe_source e he (k + 1) a.val)))

theorem isCompact_imageDisk {K : Set X} (hK : IsCompact K) (i : D.ThreadDiskIndex) :
    IsCompact (D.imageDisk e he K i) :=
  (hK.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage (D.isCompact_threadDisk e he i)).image
    (D.continuous_restrictPiece_designQuotMap e he K)

theorem imageDisk_nonempty {K : Set X} (hsub : ∀ i, D.threadDisk e i ⊆ K) (i : D.ThreadDiskIndex) :
    (D.imageDisk e he K i).Nonempty := by
  obtain ⟨x, hx⟩ := D.threadDisk_nonempty e i
  exact ⟨_, ⟨x, hsub i hx⟩, hx, rfl⟩

/-- A fibre of `α₂` through a point of an image disk is that disk. -/
theorem fiber_eq_imageDisk {K : Set X} {Y : Type*} {α₂ : D.designQuotMap e he '' K → Y}
    (hfib : ∀ y y', α₂ y = α₂ y' ↔ nullRel (D.imageDisk e he K) y y') {i : D.ThreadDiskIndex}
    {y : D.designQuotMap e he '' K} (hy : y ∈ D.imageDisk e he K i) :
    α₂ ⁻¹' {α₂ y} = D.imageDisk e he K i := by
  ext z
  rw [mem_preimage, mem_singleton_iff, hfib]
  constructor
  · rintro (rfl | ⟨j, hz, hyj⟩)
    · exact hy
    · by_cases hij : i = j
      · rw [hij]
        exact hz
      · exact absurd hyj (Set.disjoint_left.1 (D.threadDisk_image_pairwise_disjoint_on_compact e he K hij) hy)
  · intro hz
    exact Or.inr ⟨i, hz, hy⟩

/-- **The Step 2 second quotient of the model design**, with the Step 2 inputs of `theorem81_assembly`
(except `hdisj₂`). -/
theorem exists_step2_model :
    ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
      ∃ (X₂ : Type u) (_ : MetricSpace X₂) (α₂ : D.designQuotMap e he '' K → X₂),
        CompactSpace X₂ ∧ Continuous α₂ ∧ Surjective α₂ ∧
        (∀ y y', α₂ y = α₂ y' ↔ y = y' ∨ ∃ i, y ∈ D.imageDisk e he K i ∧ y' ∈ D.imageDisk e he K i) ∧
        (∀ y, (α₂ ⁻¹' {y}).Nontrivial → ∃ i, α₂ ⁻¹' {y} = D.imageDisk e he K i) ∧
        (∀ δ : ℝ, 0 < δ → (LargeFiberValues α₂ δ).Finite) ∧
        (∀ y, (α₂ ⁻¹' {y}).Nontrivial → IsFlatTwoCell (α₂ ⁻¹' {y})) ∧
        (∀ i, NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K)
          {x : K | (x : X) ∈ D.threadDisk e i}) := by
  obtain ⟨δ, hδ, hδe⟩ := exists_cthickening_subset_source e he
  have hK := isCompact_compactNbhd e hδe
  have hint := D.stage_zero_subset_interior_compactNbhd e hδ hδe
  have hsub : ∀ i, D.threadDisk e i ⊆ compactNbhd e δ := fun i => D.threadDisk_subset_compactNbhd e hδ hδe i
  have hcpt : CompactSpace (D.designQuotMap e he '' compactNbhd e δ) := D.compactSpace_image_of_compact e he hK
  obtain ⟨X₂, inst, α₂, hcont, hsurj, hfib⟩ := exists_nullQuotient
    (fun i => (D.isCompact_imageDisk e he hK i).isClosed)
    (D.threadDisk_image_pairwise_disjoint_on_compact e he (compactNbhd e δ))
    (D.threadDisk_image_null_on_compact e he (compactNbhd e δ))
  -- nontrivial fibres are image disks
  have hnt : ∀ w, (α₂ ⁻¹' {w}).Nontrivial → ∃ i, α₂ ⁻¹' {w} = D.imageDisk e he (compactNbhd e δ) i := by
    rintro w ⟨z₁, hz₁, z₂, hz₂, hne⟩
    have h12 : α₂ z₁ = α₂ z₂ := (mem_singleton_iff.1 hz₁).trans (mem_singleton_iff.1 hz₂).symm
    rcases (hfib z₁ z₂).1 h12 with h | ⟨i, h1, -⟩
    · exact absurd h hne
    · refine ⟨i, ?_⟩
      rw [← mem_singleton_iff.1 hz₁]
      exact D.fiber_eq_imageDisk e he hfib h1
  refine ⟨compactNbhd e δ, hK, hint, compactNbhd_subset_target e hδe, X₂, inst, α₂, ?_, hcont, hsurj,
    fun y y' => hfib y y', hnt, ?_, ?_, fun i => D.nearHomeomorphismRel_threadDisk_on_compact e he hK
      (hint.trans interior_subset) i⟩
  · exact ⟨by rw [← hsurj.range_eq]; exact isCompact_range hcont⟩
  · intro ε hε
    refine largeFiberValues_finite_of_nullFamily (D.threadDisk_image_null_on_compact e he (compactNbhd e δ))
      uniformContinuous_id (fun i => ?_) (fun w hw => ?_) hε
    · obtain ⟨y, hy⟩ := D.imageDisk_nonempty e he hsub i
      exact ⟨α₂ y, by rw [image_id]; exact D.fiber_eq_imageDisk e he hfib hy⟩
    · obtain ⟨i, hi⟩ := hnt w hw
      exact ⟨i, by rw [image_id]; exact hi⟩
  · intro w hw
    obtain ⟨i, hi⟩ := hnt w hw
    rw [hi]
    exact (D.nearHomeomorphismRel_threadDisk_on_compact e he hK (hint.trans interior_subset) i).image_flatTwoCell
      (D.threadDisk_flat_compactNbhd e he hδ hδe i)

end Poincare4D.BingShrinking.Whitehead.DesignTree

#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.fiber_eq_imageDisk
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.exists_step2_model
