/-
Splitting the last coordinate off `EuclideanSpace ℝ (Fin 4)`.

DS-012 ambient radialization, worker module `Split`.

The bank's Mathlib has neither `ContinuousLinearEquiv.finSuccEquiv` nor
`LinearEquiv.piFinSucc`, so the splitting is built by hand from explicit
coordinate maps and the available `PiLp`/`Fin.snoc` API.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Basic

open Set

abbrev E4 := EuclideanSpace ℝ (Fin 4)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## The linear splitting -/

/-- The linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ)` that splits off the last
coordinate: `x ↦ (x 3, fun i : Fin 3 => x i.castSucc)`, with inverse
`(t, y) ↦ Fin.snoc y t`. -/
noncomputable def finFourProdLE : (Fin 4 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 3 → ℝ)) where
  toFun x := (x 3, fun i : Fin 3 => x i.castSucc)
  map_add' x y := by
    ext i <;> simp
  map_smul' c x := by
    ext i <;> simp
  invFun p := Fin.snoc p.2 p.1
  left_inv x := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · dsimp only
      rw [Fin.snoc_last]
      rfl
    · intro i
      dsimp only
      rw [Fin.snoc_castSucc]
  right_inv p := by
    ext i
    · dsimp only
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
    · dsimp only
      rw [Fin.snoc_castSucc]

/-- The linear equivalence `E4 ≃ₗ[ℝ] ℝ × E3` splitting off the last coordinate. -/
noncomputable def splitLE : E4 ≃ₗ[ℝ] (ℝ × E3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toLinearEquiv.trans <|
    finFourProdLE.trans <|
      LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv

/-- The continuous linear equivalence `E4 ≃L[ℝ] ℝ × E3` splitting off the last coordinate.
Continuity is automatic: the source is finite dimensional over `ℝ`. -/
noncomputable def splitCLE : E4 ≃L[ℝ] (ℝ × E3) :=
  splitLE.toContinuousLinearEquiv

/-- The linear homeomorphism splitting off the last coordinate. -/
noncomputable def splitHomeomorph : E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  splitCLE.toHomeomorph

theorem splitHomeomorph_zero : splitHomeomorph 0 = 0 := by
  show splitCLE 0 = 0
  exact splitCLE.map_zero

/-- First coordinate of `splitHomeomorph`: the last coordinate of the point. -/
@[simp]
theorem splitHomeomorph_apply_fst (x : E4) : (splitHomeomorph x).1 = x 3 := rfl

/-- Remaining coordinates of `splitHomeomorph`: the first three coordinates. -/
@[simp]
theorem splitHomeomorph_apply_snd (x : E4) (i : Fin 3) :
    (splitHomeomorph x).2 i = x i.castSucc := rfl

/-! ## The chart homeomorphism -/

/-- Translation of the first coordinate by `1` on `ℝ × E3`. -/
noncomputable def translateFirst : (ℝ × E3) ≃ₜ (ℝ × E3) :=
  Homeomorph.addRight ((1 : ℝ), 0)

/-- The chart homeomorphism sending `0` to `(1, 0)` (translation of the first coordinate). -/
noncomputable def chartHomeomorph : E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  splitHomeomorph.trans translateFirst

theorem chartHomeomorph_zero : chartHomeomorph 0 = ((1 : ℝ), 0) := by
  simp [chartHomeomorph, translateFirst, splitHomeomorph_zero]

/-- First coordinate of `chartHomeomorph`: the last coordinate translated by `1`. -/
@[simp]
theorem chartHomeomorph_apply_fst (x : E4) : (chartHomeomorph x).1 = x 3 + 1 := by
  simp [chartHomeomorph, translateFirst]

/-- Remaining coordinates of `chartHomeomorph`: the first three coordinates. -/
@[simp]
theorem chartHomeomorph_apply_snd (x : E4) (i : Fin 3) :
    (chartHomeomorph x).2 i = x i.castSucc := by
  simp [chartHomeomorph, translateFirst]
