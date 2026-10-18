import NullStarLikeRel

/-!
# Flat cells persist under relative near-homeomorphisms (the interface of Lemma 8.1)

Freedman 1982, p. 425: "the Bing Shrinking Criterion has a straightforward generalization to pairs of spaces. In §8
this will be exploited to establish that certain flat disks (the `d_i` of §6) stay flat under a decomposition map
(`π`)"; Lemma 8.1 (p. 427) is the statement that the disks `α₁(d_i)` are flat. In the toolbox the relative criterion
produces `NearHomeomorphismRel π A` — homeomorphisms approximating `π` and *agreeing with `π` on `A`*
(`RelativeBing`, CL-003-RELATIVE) — and flatness is a chart condition (`IsFlatCellOf`, CL-004-STARCELL) transported by
homeomorphisms. Hence: a flat cell `A` has flat image `π '' A` under any decomposition map which is ABH rel `A`.

* `IsFlatCellOf.image_homeomorph`: flat cells are carried to flat cells by homeomorphisms.
* `NearHomeomorphismRel.image_flat`, `…image_flatTwoCell`, `…image_flatFourCell`: the flatness persistence.

This is the only use of Lemma 8.1 in §8 (Step 2, p. 427: Theorem 7.2 is applied to the flat disks `α₁(d_i)`); the
geometric input — that `α₁` is ABH rel the disks — is the relative shrinking of the type I elements away from the
disks (`shrinksInside_of_partialBoxCharts_of_move` with `A ≠ ∅`, CL-003-STDSTAGES), still to be supplied by the design.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Topology

section Transport

variable {E : Type} [NormedAddCommGroup E]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism carries a flat cell (modelled on `W ∩ closedBall 0 1`) to a flat cell. -/
theorem IsFlatCellOf.image_homeomorph {W : Set E} {C : Set X} (hC : IsFlatCellOf W C) (e : X ≃ₜ Y) :
    IsFlatCellOf W (e '' C) := by
  obtain ⟨φ, hφ, rfl⟩ := hC
  exact ⟨e ∘ φ, e.isOpenEmbedding.comp hφ, by rw [image_comp]⟩

end Transport

section Persistence

variable {E : Type} [NormedAddCommGroup E]
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **Flatness persists** (the content of Lemma 8.1 given the relative Bing criterion): if `π` is approximable by
homeomorphisms agreeing with `π` on `A`, and `A` is a flat cell, then `π '' A` is a flat cell. -/
theorem NearHomeomorphismRel.image_flat {π : X → Y} {A : Set X} (hπ : NearHomeomorphismRel π A) {W : Set E}
    (hA : IsFlatCellOf W A) : IsFlatCellOf W (π '' A) := by
  obtain ⟨e, -, he⟩ := hπ 1 one_pos
  have : π '' A = e '' A := image_congr fun x hx => (he x hx).symm
  rw [this]
  exact hA.image_homeomorph e

theorem NearHomeomorphismRel.image_flatTwoCell {π : X → Y} {A : Set X} (hπ : NearHomeomorphismRel π A)
    (hA : IsFlatTwoCell A) : IsFlatTwoCell (π '' A) :=
  hπ.image_flat hA

theorem NearHomeomorphismRel.image_flatFourCell {π : X → Y} {A : Set X} (hπ : NearHomeomorphismRel π A)
    (hA : IsFlatFourCell A) : IsFlatFourCell (π '' A) :=
  hπ.image_flat hA

end Persistence

end Poincare4D.BingShrinking

end
