import DesignLevelTubeTarget

/-!
# CL-ACTUAL-DESIGN-LEVEL-TUBE: proofs (standardness lane, leaf S4c)

* The unmirrored prototype tube lies in `levelTube (1/64)`. This is `tubeChart_mem_levelTube`, since the zero-framing
  twist `θ²` has norm one.
* The mirrored prototype is `mirrorP` of the unmirrored one, so it lies in `mirrorP '' levelTubeParams`.
* `signedChart` is `childChart` or `childChart ∘ mirrorP`. It inherits closed embedding, disjointness and the
  interior bound from S4b.
* The stage statement follows from `stdPath (D+1) = stdPath D parent ∘ stdPattern`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignLevelTube

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignDatum (childChart isClosedEmbedding_childChart disjoint_childChart childChart_interior
  continuous_childChart injective_childChart range_stdPattern_eq prototypeTube_holds)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

theorem mirrorP_involutive (b : Parameters) : mirrorP (mirrorP b) = b := by
  obtain ⟨θ, z⟩ := b
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [mirrorP]

theorem continuous_mirrorP : Continuous mirrorP :=
  continuous_fst.prodMk ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem injective_mirrorP : Injective mirrorP := fun a b h => by
  rw [← mirrorP_involutive a, h, mirrorP_involutive]

theorem signedTube_true (b : Parameters) : signedTubeParam₀ true b = mirrorP (signedTubeParam₀ false b) :=
  Prod.ext rfl (Subtype.ext rfl)

theorem tube_false_mem (b : Parameters) : signedTubeParam₀ false b ∈ levelTubeParams := by
  change ((signedTubeParam₀ false b).1, ((signedTubeParam₀ false b).2 : ℂ)) ∈
    Poincare4D.BingShrinking.Whitehead.levelTube (1 / 64)
  rw [prototypeTube_holds.1 b]
  apply Poincare4D.BingShrinking.Whitehead.tubeChart_mem_levelTube
  change ‖((b.1.toCircle : Circle) : ℂ) ^ 2 * (b.2 : ℂ)‖ ≤ 2
  rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  exact mem_closedBall_zero_iff.1 b.2.2

variable {n : ℕ} (sign : Fin n → Bool)

theorem signedChart_cases (k : Fin n) :
    signedChart sign k = childChart sign k ∘ mirrorP ∨ signedChart sign k = childChart sign k := by
  unfold signedChart
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem range_signedChart_subset (k : Fin n) : range (signedChart sign k) ⊆ range (childChart sign k) := by
  rcases signedChart_cases sign k with h | h <;> rw [h]
  · exact range_comp_subset_range _ _

theorem isClosedEmbedding_signedChart (k : Fin n) : IsClosedEmbedding (signedChart sign k) := by
  rcases signedChart_cases sign k with h | h <;> rw [h]
  · exact ((continuous_childChart sign k).comp continuous_mirrorP).isClosedEmbedding
      ((injective_childChart sign k).comp injective_mirrorP)
  · exact isClosedEmbedding_childChart sign k

theorem stdPattern_subset (k : Fin n) : range (stdPattern sign k) ⊆ signedChart sign k '' levelTubeParams := by
  rw [range_stdPattern_eq]
  unfold signedChart
  cases h : (sign k ^^ true)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact image_mono (range_subset_iff.2 tube_false_mem)
  · simp only [↓reduceIte]
    rw [image_comp]
    apply image_mono
    rintro _ ⟨b, rfl⟩
    exact ⟨signedTubeParam₀ false b, tube_false_mem b, (signedTube_true b).symm⟩

/-- **Signed charts and the level-tube containment of every standard child.** -/
theorem signedChart_holds : signedChartTarget := fun sign =>
  ⟨isClosedEmbedding_signedChart sign,
    fun _ _ h => (disjoint_childChart sign h).mono (range_signedChart_subset sign _) (range_signedChart_subset sign _),
    fun k => (range_signedChart_subset sign k).trans (by rintro _ ⟨b, rfl⟩; exact childChart_interior sign k b),
    stdPattern_subset sign⟩

/-- **Every standard stage lies in the parent's signed chart of the level tube.** -/
theorem stageLevelTube_holds : stageLevelTubeTarget := by
  intro T D w
  have he : stdPath T (D + 1) w = stdPath T D (T.children D w).1 ∘
      stdPattern (T.sign D (T.children D w).1) (T.children D w).2 := rfl
  rw [he, range_comp, image_comp]
  exact image_mono (stdPattern_subset _ _)

#print axioms signedChart_holds
#print axioms stageLevelTube_holds

end Poincare4D.ActualDesignLevelTube
