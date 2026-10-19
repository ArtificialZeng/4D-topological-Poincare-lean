import ChartPlaneFlat

/-!
# CL-003-THREADFLATNESS — flatness of the selected threading disks and of their actual quotient images

* `DesignTree.threadDisk_flat`: every selected threading disk is a flat 2-cell of `X`. The root disk is the producer
  `isFlatTwoCell_chartPlane` for `e`; the disk of a high child `a : D.N (k + 1)` is the producer for the chart
  `(D.χ (k + 1) a).trans e`, whose source contains `solidTorus 2` (`χe_source`).
* `DesignTree.nearHomeomorphismRel_threadDisk`: the actual `designQuotMap` is approximated by homeomorphisms of the
  ambient `X` agreeing with it on the disk. This uses the AMBIENT `exists_ambient_homeomorph` for the root and
  `exists_ambient_homeomorph_disk` (`1473870d`) for the high children, not the compact-core lemma.
* `DesignTree.threadDisk_image_flat`: the images `designQuotMap '' threadDisk e i` are flat 2-cells of the actual
  quotient, by `NearHomeomorphismRel.image_flatTwoCell`.

Explicit next obligation, NOT claimed here: the compact-neighbourhood consumer for `theorem81_assembly`. The root
disk is not an interior flat cell of the compact core, whose frontier it touches. Also not claimed: the second
quotient and Step 3, identification with the actual `α`, arbitrary Casson standardness, DET, the main theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.DesignTree

open Set Metric Topology Function

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

include he

/-- **Every selected threading disk is a flat 2-cell of `X`.** -/
theorem threadDisk_flat (i : D.ThreadDiskIndex) : IsFlatTwoCell (D.threadDisk e i) := by
  rcases i with ⟨⟩ | ⟨k, a⟩
  · exact isFlatTwoCell_chartPlane e he
  · exact isFlatTwoCell_chartPlane ((D.χ (k + 1) a.val).trans e) (D.χe_source e he (k + 1) a.val)

/-- The actual design quotient map is approximated by homeomorphisms of the ambient `X` agreeing with it on each
selected disk. -/
theorem nearHomeomorphismRel_threadDisk (i : D.ThreadDiskIndex) :
    NearHomeomorphismRel (D.designQuotMap e he) (D.threadDisk e i) := by
  intro ε hε
  rcases i with ⟨⟩ | ⟨k, a⟩
  · obtain ⟨h, hd, -, hA⟩ := D.exists_ambient_homeomorph e he hε
    exact ⟨h, fun x => by rw [dist_comm]; exact hd x, fun x hx => hA x hx⟩
  · obtain ⟨h, hd, -, hA⟩ := D.exists_ambient_homeomorph_disk e he (k + 1) a.val hε
    exact ⟨h, fun x => by rw [dist_comm]; exact hd x, fun x hx => hA x hx⟩

/-- **The images of the selected disks under the actual design quotient map are flat 2-cells.** -/
theorem threadDisk_image_flat (i : D.ThreadDiskIndex) :
    IsFlatTwoCell (D.designQuotMap e he '' D.threadDisk e i) :=
  (D.nearHomeomorphismRel_threadDisk e he i).image_flatTwoCell (D.threadDisk_flat e he i)

end Poincare4D.BingShrinking.Whitehead.DesignTree

#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_flat
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nearHomeomorphismRel_threadDisk
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.threadDisk_image_flat
