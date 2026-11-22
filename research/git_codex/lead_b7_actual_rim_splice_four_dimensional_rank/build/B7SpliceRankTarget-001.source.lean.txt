import B7SectorOriginal
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.B7SpliceRank

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage SmoothStage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead
open SSRimCharts (rimChart)
open SSLeafCrossing (crossingPatch)
open B7SectorSplice (Scale Fits domain formula)
open B7FullRim (placementSourceCollar placementHostCollar placedRadius)

/-- Rank and smoothness for the previously pasted map on its exact open domain. -/
def rankTarget : Prop :=
  ∀ {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
    {s' : SeamIndex S n} {s : SeamIndex Q m} {P : Scale} {r η : ℝ}
    (C' : SeamCollar B' s') (C : SeamCollar B s), Fits P C' C r η →
    ∀ (A' : SmoothStage S n) (A : SmoothStage Q m),
      (∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas) →
      (∀ τ, (crossingPatch C τ).half ∈ A.charts.atlas) →
      letI := A'.charts
      letI := A.charts
      ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P r η) (domain C' η) ∧
        ∀ x ∈ domain C' η, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P r η) x)

/-- The same exact collars and formula as in the certified T42 sector embedding. -/
def originalRankTarget : Prop :=
  ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : PortIndex Q 0) {P : Scale} {η : ℝ},
    let C' := placementSourceCollar h41 G pin p
    let C := placementHostCollar Q p
    Fits P C' C (placedRadius p) η →
    ∀ (A' : SmoothStage (B7GraftSource.theorem42Tree h41 G pin) 3) (A : SmoothStage Q 3),
      (∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas) →
      (∀ τ, (crossingPatch C τ).half ∈ A.charts.atlas) →
      letI := A'.charts
      letI := A.charts
      ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' C P (placedRadius p) η) (domain C' η) ∧
        ∀ x ∈ domain C' η,
          Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' C P (placedRadius p) η) x)

end Poincare4D.B7SpliceRank
