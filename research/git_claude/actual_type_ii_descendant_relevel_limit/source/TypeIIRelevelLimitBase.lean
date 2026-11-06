import TypeIIRelevelLimitAnalysis

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT: the original base consumer (module Base)

`relevelBase_holds` is invoked ONCE. Its whole tuple is retained, and the sequence and limit are appended in its SAME
`ε₀`, with `θ 0 = θ₁` and `b 0 = a ∘ (id × eqDesc0)`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRelevelStep

open Set Metric Filter Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The original base consumer** (frozen `relevelLimitBaseTarget`). -/
theorem relevelLimitBase_holds : relevelLimitBaseTarget := by
  intro T D w e ε hε
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5⟩ :=
    relevelBase_holds T D w e ε hε
  exact ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    relevelLimit_holds T D w e θ₁ _ ε₀ hinv⟩

end Poincare4D.ActualTypeIIRelevelStep
