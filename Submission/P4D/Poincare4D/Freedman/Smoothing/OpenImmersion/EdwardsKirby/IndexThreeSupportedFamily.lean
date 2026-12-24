import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexThreeBoundedLift

noncomputable section

/-! The actual original-Emb3 bounded producer is transported through the
proved isometric block coordinates and consumed by the complete accepted
parametric Alexander specification, including both central norm bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace EdwardsKirbyIndexThree
open Set Topology Function
open scoped ContinuousMap

abbrev Block3 := MultiCoordinateBlock.IndexThreeBlock

def boundedBlockLift3 (p : liftParameters3) : Block3 ≃ₜ Block3 :=
  indexThreeBlockHomeomorph.symm.trans ((boundedLift3 p).trans indexThreeBlockHomeomorph)

@[simp] theorem boundedBlockLift3_on_image (p : liftParameters3) (x : M3) :
    boundedBlockLift3 p (indexThreeBlockHomeomorph x) = indexThreeBlockHomeomorph (boundedLift3 p x) := by
  change indexThreeBlockHomeomorph (boundedLift3 p (indexThreeBlockHomeomorph.symm (indexThreeBlockHomeomorph x))) = _
  rw [Homeomorph.symm_apply_apply]

private theorem continuous_boundedBlockLift3 : Continuous
    (fun q : liftParameters3 × Block3 => boundedBlockLift3 q.1 q.2) :=
  indexThreeBlockHomeomorph.continuous.comp
    (continuous_boundedLift3.comp
      (continuous_fst.prodMk (indexThreeBlockHomeomorph.symm.continuous.comp continuous_snd)))
private theorem continuous_boundedBlockLift3_symm : Continuous
    (fun q : liftParameters3 × Block3 => (boundedBlockLift3 q.1).symm q.2) :=
  indexThreeBlockHomeomorph.continuous.comp
    (continuous_boundedLift3_symm.comp
      (continuous_fst.prodMk (indexThreeBlockHomeomorph.symm.continuous.comp continuous_snd)))

private theorem boundedBlockLift3_fixes (p : liftParameters3) (x : Block3)
    (hx : x ∈ MultiCoordinateBlock.boundary MultiCoordinateBlock.indexThree) : boundedBlockLift3 p x = x := by
  have hb : attachingBoundary (indexThreeBlockHomeomorph.symm x).1 :=
    (indexThreeBlockHomeomorph_boundary _).mpr (by simpa only [Homeomorph.apply_symm_apply] using hx)
  change indexThreeBlockHomeomorph (boundedLift3 p (indexThreeBlockHomeomorph.symm x)) = x
  rw [boundedLift3_fixes_sides p _ hb, Homeomorph.apply_symm_apply]

private theorem boundedBlockLift3_bound (p : liftParameters3) (x : Block3) :
    ‖(boundedBlockLift3 p x).val - x.val‖ ≤ (2 : ℝ) := by
  rw [← dist_eq_norm]
  change dist (indexThreeBlockHomeomorph (boundedLift3 p (indexThreeBlockHomeomorph.symm x))) x ≤ 2
  calc
    _ = dist (indexThreeBlockHomeomorph (boundedLift3 p (indexThreeBlockHomeomorph.symm x)))
        (indexThreeBlockHomeomorph (indexThreeBlockHomeomorph.symm x)) := by rw [Homeomorph.apply_symm_apply]
    _ = dist (boundedLift3 p (indexThreeBlockHomeomorph.symm x)) (indexThreeBlockHomeomorph.symm x) :=
      isometry_indexThreeBlockHomeomorph.dist_eq _ _
    _ ≤ 2 := boundedLift3_dist_bound p _

private theorem boundedBlockLift3_eq_refl (p : liftParameters3)
    (hp : boundedLift3 p = Homeomorph.refl M3) : boundedBlockLift3 p = Homeomorph.refl Block3 := by
  apply Homeomorph.ext
  intro x
  change indexThreeBlockHomeomorph (boundedLift3 p (indexThreeBlockHomeomorph.symm x)) = x
  rw [hp]
  exact indexThreeBlockHomeomorph.apply_symm_apply x

@[irreducible] def blockAlexander3 (p : liftParameters3) (t : unitInterval) : Block3 ≃ₜ Block3 :=
  MultiCoordinateBlock.alexander MultiCoordinateBlock.indexThree (boundedBlockLift3 p)
    (boundedBlockLift3_fixes p) (boundedBlockLift3_bound p) t

private theorem blockAlexander3_spec :
    Continuous (fun q : liftParameters3 × unitInterval × Block3 => blockAlexander3 q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : liftParameters3 × unitInterval × Block3 => (blockAlexander3 q.1 q.2.1).symm q.2.2) ∧
    (∀ p, blockAlexander3 p 0 = Homeomorph.refl Block3) ∧
    (∀ p t x, x ∈ MultiCoordinateBlock.boundary MultiCoordinateBlock.indexThree →
      blockAlexander3 p t x = x ∧ (blockAlexander3 p t).symm x = x) ∧
    (∀ p t x, 3 ≤ ‖x.val‖ → blockAlexander3 p t x = x ∧ (blockAlexander3 p t).symm x = x) ∧
    (∀ p x, ‖x.val‖ ≤ 3 / 2 → ‖(boundedBlockLift3 p x).val‖ ≤ 3 / 2 →
      blockAlexander3 p 1 x = boundedBlockLift3 p x) ∧
    (∀ p, boundedBlockLift3 p = Homeomorph.refl Block3 →
      ∀ t, blockAlexander3 p t = Homeomorph.refl Block3) := by
  unfold blockAlexander3
  exact MultiCoordinateBlock.parametric_alexander_spec MultiCoordinateBlock.indexThree
    boundedBlockLift3 continuous_boundedBlockLift3 continuous_boundedBlockLift3_symm
    boundedBlockLift3_fixes boundedBlockLift3_bound

def supportedFamily3 (p : liftParameters3) (t : unitInterval) : M3 ≃ₜ M3 :=
  indexThreeBlockHomeomorph.trans ((blockAlexander3 p t).trans indexThreeBlockHomeomorph.symm)

theorem supportedFamily3_spec :
    let A := supportedFamily3
    Continuous (fun q : liftParameters3 × unitInterval × M3 => A q.1 q.2.1 q.2.2) ∧
    Continuous (fun q : liftParameters3 × unitInterval × M3 => (A q.1 q.2.1).symm q.2.2) ∧
    (∀ p, A p 0 = Homeomorph.refl M3) ∧
    (∀ p t x, attachingBoundary x.1 → A p t x = x) ∧
    (∀ p t x, 3 ≤ ‖coordinateImage3 x‖ → A p t x = x ∧ (A p t).symm x = x) ∧
    (∀ p x, ‖coordinateImage3 x‖ ≤ 3 / 2 →
      ‖coordinateImage3 (boundedLift3 p x)‖ ≤ 3 / 2 → A p 1 x = boundedLift3 p x) ∧
    (∀ p, boundedLift3 p = Homeomorph.refl M3 → ∀ t, A p t = Homeomorph.refl M3) := by
  have hs := blockAlexander3_spec
  have hinput : Continuous (fun q : liftParameters3 × unitInterval × M3 =>
      (q.1, (q.2.1, indexThreeBlockHomeomorph q.2.2))) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (indexThreeBlockHomeomorph.continuous.comp (continuous_snd.comp continuous_snd)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun q : liftParameters3 × unitInterval × M3 =>
      indexThreeBlockHomeomorph.symm (blockAlexander3 q.1 q.2.1 (indexThreeBlockHomeomorph q.2.2)))
    exact indexThreeBlockHomeomorph.symm.continuous.comp (hs.1.comp hinput)
  · change Continuous (fun q : liftParameters3 × unitInterval × M3 =>
      indexThreeBlockHomeomorph.symm ((blockAlexander3 q.1 q.2.1).symm (indexThreeBlockHomeomorph q.2.2)))
    exact indexThreeBlockHomeomorph.symm.continuous.comp (hs.2.1.comp hinput)
  · intro p
    apply Homeomorph.ext
    intro x
    change indexThreeBlockHomeomorph.symm (blockAlexander3 p 0 (indexThreeBlockHomeomorph x)) = x
    rw [show blockAlexander3 p 0 = Homeomorph.refl Block3 from hs.2.2.1 p]
    exact indexThreeBlockHomeomorph.symm_apply_apply x
  · intro p t x hx
    have he := (hs.2.2.2.1 p t (indexThreeBlockHomeomorph x)
      ((indexThreeBlockHomeomorph_boundary x).mp hx)).1
    change indexThreeBlockHomeomorph.symm (blockAlexander3 p t (indexThreeBlockHomeomorph x)) = x
    rw [show blockAlexander3 p t (indexThreeBlockHomeomorph x) = indexThreeBlockHomeomorph x from he]
    exact indexThreeBlockHomeomorph.symm_apply_apply x
  · intro p t x hx
    have he := hs.2.2.2.2.1 p t (indexThreeBlockHomeomorph x) hx
    constructor
    · change indexThreeBlockHomeomorph.symm (blockAlexander3 p t (indexThreeBlockHomeomorph x)) = x
      rw [show blockAlexander3 p t (indexThreeBlockHomeomorph x) = indexThreeBlockHomeomorph x from he.1]
      exact indexThreeBlockHomeomorph.symm_apply_apply x
    · change indexThreeBlockHomeomorph.symm ((blockAlexander3 p t).symm (indexThreeBlockHomeomorph x)) = x
      rw [show (blockAlexander3 p t).symm (indexThreeBlockHomeomorph x) = indexThreeBlockHomeomorph x from he.2]
      exact indexThreeBlockHomeomorph.symm_apply_apply x
  · intro p x hx hhx
    have hhx' : ‖(boundedBlockLift3 p (indexThreeBlockHomeomorph x)).val‖ ≤ 3 / 2 := by
      rw [boundedBlockLift3_on_image]
      exact hhx
    have he := hs.2.2.2.2.2.1 p (indexThreeBlockHomeomorph x) hx hhx'
    change indexThreeBlockHomeomorph.symm (blockAlexander3 p 1 (indexThreeBlockHomeomorph x)) = boundedLift3 p x
    rw [show blockAlexander3 p 1 (indexThreeBlockHomeomorph x) = boundedBlockLift3 p (indexThreeBlockHomeomorph x) from he,
      boundedBlockLift3_on_image, Homeomorph.symm_apply_apply]
  · intro p hp t
    have he := hs.2.2.2.2.2.2 p (boundedBlockLift3_eq_refl p hp) t
    apply Homeomorph.ext
    intro x
    change indexThreeBlockHomeomorph.symm (blockAlexander3 p t (indexThreeBlockHomeomorph x)) = x
    rw [show blockAlexander3 p t = Homeomorph.refl Block3 from he]
    exact indexThreeBlockHomeomorph.symm_apply_apply x

theorem coordinateImage3_norm (x : M3) : ‖coordinateImage3 x‖ =
    max (max (max |(x.1.1.1 : ℝ)| |(x.1.1.2 : ℝ)|) |(x.1.2 : ℝ)|) |x.2| := by
  rw [coordinateImage3, indexThreeCoordinates.norm_map, Prod.norm_def, Prod.norm_def,
    Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]

theorem coordinateImage3_side_bound (x : M3) :
    max (max |(x.1.1.1 : ℝ)| |(x.1.1.2 : ℝ)|) |(x.1.2 : ℝ)| ≤ 1 :=
  max_le (max_le (abs_le.mpr x.1.1.1.property) (abs_le.mpr x.1.1.2.property))
    (abs_le.mpr x.1.2.property)

end EdwardsKirbyIndexThree
