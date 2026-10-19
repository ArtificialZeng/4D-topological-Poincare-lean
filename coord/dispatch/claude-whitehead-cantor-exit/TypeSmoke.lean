import CantorGapIntervals
import WhiteheadSpanningDiskBoxHeight

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open DS045CantorGapIntervals
open Poincare4D.BingShrinking.Whitehead
namespace CLWhiteheadCantorExitSpec

-- Contract expressions only. No requested existence theorem is proved here.
def cantorExitLevels : Set ℝ := (cantorSet ∩ Ioo 0 1) \ (⋃ v : List Bool, closedGap v)
def gapCentre (v : List Bool) : ℝ := (leftEndpoint v + rightEndpoint v) / 2
def gapHalfWidth (v : List Bool) : ℝ := (rightEndpoint v - leftEndpoint v) / 2
def closedGapTube (R : ℝ) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ spanClosedTube R ∧ x.2.1 ∈ ⋃ v : List Bool, closedGap v}

def SymmetricExitGoal : Prop := ∀ (v : List Bool) (ε : ℝ), 0 < ε →
  ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < rightEndpoint v - leftEndpoint v ∧
    leftEndpoint v - η ∈ cantorExitLevels ∧
    rightEndpoint v + η ∈ cantorExitLevels

def OriginalBoxGoal : Prop := ∀ (R : ℝ) (v : List Bool),
  spanBox R (gapCentre v) (gapHalfWidth v) =
    {x | (x.1, x.2.2) ∈ spanClosedTube R ∧ x.2.1 ∈ closedGap v}

def InstantiatedDiskGoal : Prop := ∀ (v : List Bool) (R ε : ℝ),
  0 < R → R ≤ 2 → 0 < ε → ∃ W : ℝ,
    gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
    gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
    Continuous (boxHeight W) ∧
    (∀ p ∈ truncEdge R, boxHeight W p = 0) ∧
    (∀ p ∈ spanHatchLow R, boxHeight W p = -W) ∧
    (∀ p ∈ spanHatchHigh R, boxHeight W p = W) ∧
    (∀ p, |boxHeight W p| ≤ W) ∧
    IsClosedEmbedding (fun p : truncDisk R => boxLift W (gapCentre v) p) ∧
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ boxLift W (gapCentre v) '' truncDisk R) ∧
    boxLift W (gapCentre v) '' truncDisk R ∩ closedGapTube R =
      boxLift W (gapCentre v) '' truncEdge R ∧
    Disjoint (boxLift W (gapCentre v) '' truncDisk R)
      (spanOpenBox R (gapCentre v) (gapHalfWidth v))

#check SymmetricExitGoal
#check OriginalBoxGoal
#check InstantiatedDiskGoal
#check box_avoiding_height_contract
#check boxLift_image_inter_tube
#check boxLift_image_spanHatchLow
#check boxLift_image_spanHatchHigh
#check DS045CantorGapIntervals.wordMap_mem_cantorSet
#check DS045CantorGapIntervals.closedGap_pairwise_disjoint
#check quarter_mem_cantorSet
end CLWhiteheadCantorExitSpec
