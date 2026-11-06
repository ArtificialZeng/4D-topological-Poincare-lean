import DesignDatum

/-!
# CL-ACTUAL-DESIGN-LEVEL-TUBE: frozen targets (standardness lane, leaf S4c)

Consumer: the `hcomp` hypothesis of `Whitehead.nearHomeomorphism_of_standardLevelStages` (Freedman 1982 Theorem 7.4,
chart form; Step 1 of §8, p. 426). Every nontrivial fibre must lie, at each stage, in a chart image of a level set
of the fixed-radius tube `levelTube (1/64)` around the standard level-clasped loop. See
`coord/handoffs/CL-STANDARDNESS-STEP1-CONSUMER-SPEC-20261107.md` (`3ca06d928`). This leaf proves the 3D shape of
that hypothesis for the standard frontier design.

* `mirrorP` is complex conjugation on the disk factor.
* `signedChart sign k` is the S4b child chart, precomposed with `mirrorP` for the mirrored sign.
* `levelTubeParams` is the set of coface parameters in `levelTube (1/64)`.
* **`signedChartTarget`.** Each signed chart is a closed embedding, and distinct children have disjoint charts.
  Every standard child tube `range (stdPattern sign k)` lies in `signedChart sign k '' levelTubeParams`.
* **`stageLevelTubeTarget`.** Along the ORIGINAL tree, every standard stage lies in its parent's parametrization
  composed with the signed chart, applied to `levelTubeParams`.

Not claimed: open-source chart extensions, the 4D level charts, the decomposition map, `hvert`/`hslab`, Theorem 7.4
for the design, Casson standardness, DET or Poincaré.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignLevelTube

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualDesignDatum (childChart)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- Complex conjugation on the disk factor of the coface parameters (the mirror). -/
def mirrorP (b : Parameters) : Parameters :=
  (b.1, ⟨(starRingEnd ℂ) (b.2 : ℂ), by
    have h := b.2.2
    rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
    rwa [Complex.norm_conj]⟩)

/-- The signed chart of child `k`: the S4b chart, mirrored for the opposite sign. -/
def signedChart {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : Parameters → Parameters :=
  if (sign k ^^ true) = true then childChart sign k ∘ mirrorP else childChart sign k

/-- The coface parameters in the fixed-radius level tube `levelTube (1/64)`. -/
def levelTubeParams : Set Parameters :=
  {b | (b.1, (b.2 : ℂ)) ∈ Poincare4D.BingShrinking.Whitehead.levelTube (1 / 64)}

/-- **Signed charts and the level-tube containment of every standard child.** -/
def signedChartTarget : Prop :=
  ∀ {n : ℕ} (sign : Fin n → Bool),
    (∀ k, IsClosedEmbedding (signedChart sign k)) ∧
    (∀ k j, k ≠ j → Disjoint (range (signedChart sign k)) (range (signedChart sign j))) ∧
    (∀ k, range (signedChart sign k) ⊆ interiorP) ∧
    (∀ k, range (stdPattern sign k) ⊆ signedChart sign k '' levelTubeParams)

/-- **Every standard stage lies in the parent's signed chart of the level tube.** -/
def stageLevelTubeTarget : Prop :=
  ∀ (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)),
    range (stdPath T (D + 1) w) ⊆
      (stdPath T D (T.children D w).1 ∘ signedChart (T.sign D (T.children D w).1) (T.children D w).2) ''
        levelTubeParams

end Poincare4D.ActualDesignLevelTube

#print axioms Poincare4D.ActualDesignLevelTube.signedChartTarget
#print axioms Poincare4D.ActualDesignLevelTube.stageLevelTubeTarget
