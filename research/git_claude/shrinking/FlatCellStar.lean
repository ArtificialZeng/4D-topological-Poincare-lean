import ConePolar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flat cells are "star-like"-equivalent

Freedman 1982, §8 uses Theorem 7.2 for null families of *flat* 2-cells (p. 428). A flat cell here is the
image of a standard cell `W ∩ closedBall 0 1` (`W` a closed cone of a finite-dimensional space `E`) under
an open embedding `E → X`, i.e. a cell with a full Euclidean chart; this matches the "collared"
flatness convention of the canonical `HasFlatCellNeighborhoods`. Composing the chart with polar
coordinates (`ConePolar`) exhibits the cell as a "star-like"-equivalent subset in Freedman's sense
(`IsFlatCellOf.nonempty_starLikeChart`). The standard 2-plane in `ℝ⁴` gives flat 2-cells
(`IsFlatTwoCell`), the input of `shrinkable_of_countableNull_of_starLike` for §8.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
  {X : Type*} [TopologicalSpace X]

/-- `C ⊆ X` is a flat `W`-cell: the image of the standard cell `W ∩ closedBall 0 1` under an open
embedding of the whole model space `E`. -/
def IsFlatCellOf (W : Set E) (C : Set X) : Prop :=
  ∃ φ : E → X, IsOpenEmbedding φ ∧ φ '' (W ∩ closedBall (0 : E) 1) = C

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- The inverse of an open embedding is continuous on its range. -/
theorem continuousOn_invFun_range {φ : E → X} (hφ : IsOpenEmbedding φ) :
    ContinuousOn (Function.invFun φ) (range φ) := by
  rw [continuousOn_iff_continuous_domRestrict, hφ.isEmbedding.continuous_iff]
  have : φ ∘ (range φ).domRestrict (Function.invFun φ) = Subtype.val := by
    funext y
    exact Function.invFun_eq y.2
  rw [this]
  exact continuous_subtype_val

/-- A flat cell of a closed cone is "star-like"-equivalent (Freedman p. 417): the chart is the inverse
of the embedding followed by polar coordinates. -/
theorem IsFlatCellOf.nonempty_starLikeChart {W : Set E} (hW : IsClosed W) (hW0 : (0 : E) ∈ W)
    (hWc : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ W, t • w ∈ W) {C : Set X} (hC : IsFlatCellOf W C) :
    Nonempty (StarLikeChart C) := by
  obtain ⟨φ, hφ, rfl⟩ := hC
  have hinj : Injective φ := hφ.isEmbedding.injective
  let k : PartialHomeomorph X (Cone (Dir E)) :=
    { toFun := fun x => polarInv (Function.invFun φ x)
      invFun := fun w => φ (polar w)
      source := range φ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun w _ => ⟨polar w, rfl⟩
      left_inv' := fun x hx => by
        show φ (polar (polarInv (Function.invFun φ x))) = x
        rw [polar_polarInv]
        exact Function.invFun_eq hx
      right_inv' := fun w _ => by
        show polarInv (Function.invFun φ (φ (polar w))) = w
        rw [Function.leftInverse_invFun hinj, polarInv_polar]
      continuousOn_toFun := continuous_polarInv.comp_continuousOn (continuousOn_invFun_range hφ)
      continuousOn_invFun := (hφ.continuous.comp continuous_polar).continuousOn }
  refine ⟨{ Z := Dir E
            k := k
            isOpen_source := hφ.isOpen_range
            isOpen_target := isOpen_univ
            q := coneRadius W
            usc_q := coneRadius_usc hW
            nonneg_q := coneRadius_nonneg W
            subset_source := ?_
            image_eq := ?_ }⟩
  · rintro x ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · show (fun x => polarInv (Function.invFun φ x)) '' (φ '' (W ∩ closedBall (0 : E) 1)) =
      starLike (coneRadius W)
    rw [image_image]
    have : (fun y : E => polarInv (Function.invFun φ (φ y))) = polarInv := by
      funext y
      rw [Function.leftInverse_invFun hinj]
    rw [this]
    exact polarInv_image_standardCell hW0 hWc

end General

/-! ### Flat 2-cells in `ℝ⁴` -/

section FourSpace

/-- The model space `ℝ⁴`. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinate 2-plane `{x | x₂ = x₃ = 0}`. -/
def plane : Set E4 := {x | x 2 = 0 ∧ x 3 = 0}

theorem isClosed_plane : IsClosed plane :=
  (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const)

theorem zero_mem_plane : (0 : E4) ∈ plane := ⟨rfl, rfl⟩

theorem plane_smul (t : ℝ) {x : E4} (hx : x ∈ plane) : t • x ∈ plane := by
  obtain ⟨h2, h3⟩ := hx
  refine ⟨?_, ?_⟩
  · show t * x 2 = 0
    rw [h2, mul_zero]
  · show t * x 3 = 0
    rw [h3, mul_zero]

variable {X : Type*} [TopologicalSpace X]

/-- A flat 2-cell in `X`: the image of the standard disk `plane ∩ closedBall 0 1 ⊆ ℝ⁴` under an open
embedding `ℝ⁴ → X`. -/
def IsFlatTwoCell (C : Set X) : Prop := IsFlatCellOf plane C

/-- Flat 2-cells are "star-like"-equivalent: the hypothesis of Freedman's Theorem 7.2 used in §8 for
null families of flat 2-cells (p. 428). -/
theorem IsFlatTwoCell.nonempty_starLikeChart {C : Set X} (hC : IsFlatTwoCell C) :
    Nonempty (StarLikeChart C) :=
  IsFlatCellOf.nonempty_starLikeChart isClosed_plane zero_mem_plane
    (fun t _ _ hx => plane_smul t hx) hC

end FourSpace

end Poincare4D.BingShrinking

end
