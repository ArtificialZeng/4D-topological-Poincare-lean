import TypeIIRefinedSameLimitAddress
import TypeIILimitGeometry
import TypeIISpatialExit

/-!
# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: the same refined uniform limit and its original marked graph

`refinedSameLimit_holds : originalRefinedSameUniformLimitTarget`.

1. **The width.** The internal width `εuse = min ε (min (leftEndpoint e) (1 − rightEndpoint e) / 4)` is chosen BEFORE
   the ONE call `refinedAllDepth_holds T D w e εuse`. Only `W < w₀ + εuse` is weakened to the caller's `ε`.
2. **The limit.** `same_limit` on the SAME `Θ, b, η` gives the limit, its bound, the fixed rooms and the stage gaps.
3. **Depth zero.** `K 0 = refinedK ⊆ refinedU ⊆ interior old(0)`, `Θ 0 = θ₂`, and the predecessor's θ₂-outside law give
   `Θinf = θ₁` off the old depth-zero interiors, hence off both hatch interiors.
4. **Marked geometry.** ONE `nine_outputs` at `Θinf`, with the original budget, marks, `E` and `Fdisk`. Then
   `mem_Ioo_of_budget` with `εuse`.
5. **The read and the addresses.** `read_point`, `trace_point` and the refined coverage give the physical read and the
   deep `stageBox` avoidance. `same_addresses` gives `Γ`, EXIT, the labels, separation and the fibre law.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedSameLimit

open Set Metric Topology Filter
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece eqDesc0)
open Poincare4D.ActualTypeIIRefinedAllDepth (RefinedAt pieceAt parentAt)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIFirstHeight (hatch tubeOf sourceRead)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-- **The SAME refined all-depth tuple with the uniform limit of the SAME sequence** (frozen
`originalRefinedSameUniformLimitTarget`). -/
theorem refinedSameLimit_holds : originalRefinedSameUniformLimitTarget := by
  intro T D w e ε hε
  set εuse := min ε (min (leftEndpoint e) (1 - rightEndpoint e) / 4) with hεuse_def
  have hm : 0 < min (leftEndpoint e) (1 - rightEndpoint e) :=
    lt_min (DS045CantorGapIntervals.zero_lt_leftEndpoint e)
      (by linarith [DS045CantorGapIntervals.rightEndpoint_lt_one e])
  have hεuse : 0 < εuse := lt_min hε (by linarith)
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm', c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    hKc, hKd, hUo, hKU, hUsub, hcov, θ₂, b₂, ε₂, r, hθ₂c, hb₂inj, hb₂ex, hb₂near, hθ₂K, hε₂pos, hε₂1, hr,
    hsep₂, hgap₂, hthick, hout, hout0, hM,
    hroute, hgK, hgD, hgC, hgN, Θ, b, η, rseq, hΘ0, hb0, hη0, hstage, htrans, hdecay, htele, hout0', hθbnd⟩ :=
    Poincare4D.ActualTypeIIRefinedAllDepth.refinedAllDepth_holds T D w e εuse hεuse
  have hle : εuse ≤ ε := min_le_left _ _
  have c2' : W < gapHalfWidth e + ε := by linarith
  -- (2) the analytic limit of the SAME sequence
  obtain ⟨hsum, htail, Θinf, hΘc, hunif, hbnd, hfixn, hgapInf⟩ :=
    same_limit (gapCentre e) e.length Θ b η hgN (fun n => (hstage n).1) (fun n => (hstage n).2.2.2.2.1)
      (fun n => (hstage n).2.2.2.1) (fun n => (hstage n).2.2.2.2.2.2) (fun n => (htrans n).2.2.2.2.1)
      (fun n => (htrans n).2.2.2.2.2.2) hdecay
  -- (3) depth zero
  have hfix0 : ∀ x : ℝ × ℝ, (∀ i : Bool × Desc T D w 0, x ∉ interior (descPiece T D w (gapCentre e) 0 i)) →
      Θinf x = θ₁ x := by
    intro x hx
    have hx0 : ∀ q : RefinedAt T D w 0, x ∉ interior (pieceAt T D w (gapCentre e) 0 q) := fun q hq =>
      hx (q.1.1.1, par T D w 0 q.1.1.2) (hUsub q (hKU q (interior_subset hq)))
    rw [hfixn 0 x hx0, hΘ0]
    exact hout0 x hx
  have hInf0 : ∀ x : ℝ × ℝ, |Θinf x - θ₁ x| ≤ 2 * ε₀ := by
    intro x
    have hb := hbnd 0 x
    rw [hΘ0, hη0] at hb
    have hθ := hM x
    calc |Θinf x - θ₁ x| ≤ |Θinf x - θ₂ x| + |θ₂ x - θ₁ x| := abs_sub_le _ _ _
      _ ≤ 2 * ε₂ + ε₀ := add_le_add hb hθ
      _ ≤ 2 * ε₀ := by linarith
  have hfixH : ∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) → Θinf p = θ₁ p := by
    intro p hH hL
    refine hfix0 p fun i hi => ?_
    have hint : p ∈ interior (hatch i.1) := interior_mono inter_subset_left hi
    cases hb : i.1
    · rw [hb] at hint; exact hL hint
    · rw [hb] at hint; exact hH hint
  -- (4) the nine marked geometry outputs of the SAME limit, and the range
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    Poincare4D.ActualTypeIILimitGeometry.nine_outputs (T := T) (D := D) (w := w) (e := e) (θInf := Θinf)
      hinv.2.2.2.1 h5 c12 c13 c15 c18 d4 d7 d10 hΘc hInf0 hfixH
  have hIoo : ∀ x : ℝ × ℝ, Θinf x ∈ Ioo (0 : ℝ) 1 :=
    Poincare4D.ActualTypeIISameLimitSpatialExit.mem_Ioo_of_budget c1 c2 h5 (min_le_right _ _) g1
  -- (5) the refined address classes
  have hsub0 : ∀ q : RefinedAt T D w 0, pieceAt T D w (gapCentre e) 0 q ⊆ truncDisk 2 := fun q =>
    (Poincare4D.ActualTypeIIRefinedAllDepth.pieceAt_sub T D w (gapCentre e) 0 q).trans
      (inter_subset_left.trans (Poincare4D.ActualTypeIIFirstHeight.hatch_subset_truncDisk _))
  obtain ⟨hΓc, hΓsub, hΓex, hΓlab, hsep4, hfib⟩ :=
    same_addresses (gapCentre e) e.length Θ b η Θinf hgK hgD hgN hsub0 (fun n => (hstage n).2.2.2.2.1)
      (fun n => (hstage n).2.2.2.1) (fun n => (hstage n).2.2.2.2.2.1) hdecay hbnd hgapInf hIoo
  -- (5′) the physical read of the SAME persistent source set
  have hread : ∀ x ∈ truncDisk 2, (stagePlacement T D w (heightLift Θinf x)).2.1 = Θinf x ∧
      ((stagePlacement T D w (heightLift Θinf x)).1, (stagePlacement T D w (heightLift Θinf x)).2.2) =
        sourceRead T D w (gapCentre e) x := fun x hx =>
    Poincare4D.ActualTypeIISameLimitSpatialExit.read_point T D w (gapCentre e) Θinf hx.1
  have hΓiff : ∀ x ∈ truncDisk 2,
      x ∈ (⋂ n : ℕ, ⋃ q : RefinedAt T D w n, pieceAt T D w (gapCentre e) n q) ↔
        ∀ n : ℕ, ∃ v : Desc T D w (n + 1),
          ((stagePlacement T D w (heightLift Θinf x)).1, (stagePlacement T D w (heightLift Θinf x)).2.2) ∈
            tubeOf T (D + 1 + ((n + 1) + 1)) v.val := by
    intro x hx
    constructor
    · intro hxΓ n
      obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 hxΓ n)
      exact ⟨q.1.1.2, (Poincare4D.ActualTypeIISameLimitSpatialExit.trace_point T D w (gapCentre e) Θinf (n + 1)
        q.1.1.2 hx).2 ⟨q.1.1.1, Poincare4D.ActualTypeIIRefinedAllDepth.pieceAt_sub T D w (gapCentre e) n q hq⟩⟩
    · intro hall
      refine mem_iInter.2 fun n => ?_
      obtain ⟨v, hv⟩ := hall n
      obtain ⟨h, hh⟩ := (Poincare4D.ActualTypeIISameLimitSpatialExit.trace_point T D w (gapCentre e) Θinf (n + 1)
        v hx).1 hv
      rw [hgC n (h, v)] at hh
      simp only [mem_iUnion] at hh
      obtain ⟨q, -, hq⟩ := hh
      exact mem_iUnion.2 ⟨q, hq⟩
  have hbox' : ∀ (n : ℕ) (v : Desc T D w (n + 1)) (u : List Bool), u.length < e.length + n + 4 →
      Disjoint (stagePlacement T D w '' (heightLift Θinf '' truncDisk 2))
        (stageBox T (D + 1 + (n + 1)) v.val (gapCentre u) (gapHalfWidth u)) := by
    intro n v u hu
    rw [Set.disjoint_left]
    rintro z ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨hz1, hz2⟩
    obtain ⟨h, hh⟩ := (Poincare4D.ActualTypeIISameLimitSpatialExit.trace_point T D w (gapCentre e) Θinf (n + 1)
      v hp).1 hz1
    rw [hgC n (h, v)] at hh
    simp only [mem_iUnion] at hh
    obtain ⟨q, -, hq⟩ := hh
    rw [(Poincare4D.ActualTypeIISameLimitSpatialExit.read_point T D w (gapCentre e) Θinf hp.1).1,
      CantorExit.gapCentre_sub, CantorExit.gapCentre_add] at hz2
    exact hgapInf n q p hq u hu hz2
  exact ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2', c3, c4, c5, c6, c7, c8, c9, hδ, hm', c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    hKc, hKd, hUo, hKU, hUsub, hcov, θ₂, b₂, ε₂, r, hθ₂c, hb₂inj, hb₂ex, hb₂near, hθ₂K, hε₂pos, hε₂1, hr,
    hsep₂, hgap₂, hthick, hout, hout0, hM,
    hroute, hgK, hgD, hgC, hgN, Θ, b, η, rseq, hΘ0, hb0, hη0, hstage, htrans, hdecay, htele, hout0', hθbnd,
    Θinf, hsum, htail, hΘc, hunif, hbnd, hfixn, hfix0, hInf0, hgapInf, g1, g2, g3, g4, g5, g6, g7, g8, g9, hIoo,
    hread, hΓiff, hbox', hΓc, hΓsub, hΓex, hΓlab, hsep4, hfib⟩

end Poincare4D.ActualTypeIIRefinedSameLimit
