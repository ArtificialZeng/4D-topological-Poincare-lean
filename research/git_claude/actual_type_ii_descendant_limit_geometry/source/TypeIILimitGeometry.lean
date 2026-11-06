import TypeIILimitGeometryTarget
import TypeIIRelevelLimitBase
import TypeIIFirstHeight

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-LIMIT-GEOMETRY: proof

`limitGeometry_holds` invokes the accepted `relevelLimitBase_holds` ONCE and keeps its entire tuple, sequence and
limit. `nine_outputs` derives the nine assertions about the SAME `θInf`. Its hypotheses are only fields of that SAME
tuple.

* **Bound.** The predecessor bound at index `0` (`θ 0 = θ₁`, `ε 0 = ε₀`) plus `|θ₁ − base| ≤ κ` gives `κ + 2 ε₀`.
* **Off the hatches.** `θInf = θ₁` outside both hatch interiors, and `θ₁` is the base there.
* **Clasp.** The first-height four-case argument with the strict budget `κ + 2 ε₀ < W − w₀`. On the lower hatch
  `θInf < L`, on the upper hatch `θInf > L`, and otherwise `θInf` is the base, which separates.
* **Edge and gap.** The edge misses both hatches, so `θInf = L` there. On a hatch the strict budget keeps `θInf` out
  of `closedGap e`.
* **Room and rim.** `norm_heightLift_le` gives the room. On the edge, `heightLift θInf = heightLift θ₁`, so the SAME
  first-height rim applies.
* **Flatness** comes from `isFlatTwoCell_heightLift_truncDisk` with the new clasp, transported by the genuine
  `IsFlatTwoCell.image_of_openOn` under the SAME `E`.
* **The box cut.** `E` is injective on its source and equals `P` on the region, so `P` is injective there. Then the
  gap biconditional and the edge image give the cut.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIILimitGeometry

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIFirstHeight (hatch hatch_true hatch_false not_mem_hatch_of_truncEdge
  clasp_not_mem_high clasp_shift_not_mem_low boxHeight_clasp_nonpos boxHeight_clasp_shift_nonneg
  truncEdge_eq_range norm_heightLift_le)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth)

/-- **The nine outputs about the SAME limit**, from fields of the SAME retained tuple only. -/
theorem nine_outputs {T : LevelTree} {D : ℕ} {w : Vertex T (D + 1)} {e : List Bool} {W κ ε₀ : ℝ}
    {θ₁ θInf : ℝ × ℝ → ℝ} {Fdisk : Parameters → Parameters} {E : OpenPartialHomeomorph Ambient Ambient}
    (hε₀ : 0 < ε₀) (hbudget : κ + 2 * ε₀ < W - gapHalfWidth e)
    (hθ₁base : ∀ p, |θ₁ p - (gapCentre e + boxHeight W p)| ≤ κ)
    (hθ₁out : ∀ p, p ∉ interior (hatch true) → p ∉ interior (hatch false) → θ₁ p = gapCentre e + boxHeight W p)
    (hθ₁edge : ∀ p ∈ truncEdge 2, θ₁ p = gapCentre e)
    (hbox : stagePlacement T D w '' spanBox 2 (gapCentre e) (gapHalfWidth e) =
      stageBox T D w (gapCentre e) (gapHalfWidth e))
    (hreg : {x : Ambient | ‖x.2.2‖ ≤ 2} ⊆ E.source)
    (heq : ∀ x : Ambient, ‖x.2.2‖ ≤ 2 → E x = stagePlacement T D w x)
    (hmark₁ : ∀ u : Real.Angle, stagePlacement T D w (heightLift θ₁ (innerCircleMap 2 u)) =
      ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)))
    (hcont : Continuous θInf) (hInf0 : ∀ p, |θInf p - θ₁ p| ≤ 2 * ε₀)
    (hfix : ∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) → θInf p = θ₁ p) :
    (∀ p : ℝ × ℝ, |θInf p - (gapCentre e + boxHeight W p)| ≤ κ + 2 * ε₀) ∧
    (∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) →
      θInf p = gapCentre e + boxHeight W p) ∧
    (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θInf (r, 0) ≠ θInf (r + 2 * Real.pi, 0)) ∧
    (∀ p ∈ truncEdge 2, θInf p = gapCentre e) ∧
    (∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ θInf p ∈ closedGap e) ↔ p ∈ truncEdge 2) ∧
    heightLift θInf '' spanDomain ⊆ E.source ∧
    (∀ u : Real.Angle, stagePlacement T D w (heightLift θInf (innerCircleMap 2 u)) =
      ((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ))) ∧
    Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θInf '' truncDisk 2)) ∧
    stagePlacement T D w '' (heightLift θInf '' truncDisk 2) ∩ stageBox T D w (gapCentre e) (gapHalfWidth e) =
      range (fun u : Real.Angle => (((Fdisk (u, two)).1, gapCentre e, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) := by
  set L := gapCentre e with hL
  set w₀ := gapHalfWidth e with hw₀def
  have hw₀ : 0 < w₀ := CantorExit.gapHalfWidth_pos e
  have hgap : Icc (L - w₀) (L + w₀) = closedGap e := by
    rw [hL, hw₀def, CantorExit.gapCentre_sub, CantorExit.gapCentre_add]
    rfl
  have hκ : 0 ≤ κ := (abs_nonneg _).trans (hθ₁base (0, 0))
  have hKW : κ + 2 * ε₀ < W := by linarith
  -- 1. global bound
  have h1 : ∀ p, |θInf p - (L + boxHeight W p)| ≤ κ + 2 * ε₀ := by
    intro p
    calc |θInf p - (L + boxHeight W p)| ≤ |θInf p - θ₁ p| + |θ₁ p - (L + boxHeight W p)| := abs_sub_le _ _ _
      _ ≤ 2 * ε₀ + κ := add_le_add (hInf0 p) (hθ₁base p)
      _ = κ + 2 * ε₀ := by ring
  -- 2. off-hatch base equality
  have h2 : ∀ p : ℝ × ℝ, p ∉ interior (spanHatchHigh 2) → p ∉ interior (spanHatchLow 2) →
      θInf p = L + boxHeight W p := fun p hH hL' => (hfix p hH hL').trans (hθ₁out p hH hL')
  have hnot : ∀ p, p ∉ hatch true → p ∉ hatch false → θInf p = L + boxHeight W p := fun p h1' h2' =>
    h2 p (fun h => h1' (interior_subset h)) (fun h => h2' (interior_subset h))
  have hlowb : ∀ p ∈ hatch false, θInf p ≤ L - W + (κ + 2 * ε₀) := by
    intro p hp
    have hb := (abs_le.1 (h1 p)).2
    rw [hatch_false] at hp
    rw [boxHeight_of_hatchLow W le_rfl hp] at hb
    linarith
  have hhighb : ∀ p ∈ hatch true, L + W - (κ + 2 * ε₀) ≤ θInf p := by
    intro p hp
    have hb := (abs_le.1 (h1 p)).1
    rw [hatch_true] at hp
    rw [boxHeight_of_hatchHigh W le_rfl hp] at hb
    linarith
  -- 3. clasp
  have hWpos : 0 < W := by linarith
  have h3 : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θInf (r, 0) ≠ θInf (r + 2 * Real.pi, 0) := by
    intro r hr
    have hb1 := boxHeight_clasp_nonpos hWpos.le hr
    have hb2 := boxHeight_clasp_shift_nonneg hWpos.le hr
    have hb3 := boxHeight_clasp_lt hWpos hr
    apply ne_of_lt
    by_cases hA : ((r, 0) : ℝ × ℝ) ∈ hatch false
    · have e1 := hlowb _ hA
      by_cases hB : ((r + 2 * Real.pi, 0) : ℝ × ℝ) ∈ hatch true
      · have e2 := hhighb _ hB
        linarith
      · have e2 := hnot _ hB (clasp_shift_not_mem_low hr)
        linarith
    · have e1 := hnot _ (clasp_not_mem_high hr) hA
      by_cases hB : ((r + 2 * Real.pi, 0) : ℝ × ℝ) ∈ hatch true
      · have e2 := hhighb _ hB
        linarith
      · have e2 := hnot _ hB (clasp_shift_not_mem_low hr)
        linarith
  -- 4. edge
  have h4 : ∀ p ∈ truncEdge 2, θInf p = L := by
    intro p hp
    rw [hnot p (not_mem_hatch_of_truncEdge hp true) (not_mem_hatch_of_truncEdge hp false),
      boxHeight_of_truncEdge W (by norm_num) le_rfl hp, add_zero]
  -- 5. closed gap
  have h5 : ∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ θInf p ∈ closedGap e) ↔ p ∈ truncEdge 2 := by
    intro p hp
    constructor
    · rintro ⟨htube, hg⟩
      rw [← hgap] at hg
      have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hp, htube⟩
      rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
      rcases hmem with (he | hl) | hh
      · exact he
      · have := hlowb p hl; linarith [hg.1]
      · have := hhighb p hh; linarith [hg.2]
    · intro he
      have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := by
        rw [truncDisk_inter_preimage (by norm_num) le_rfl]; exact Or.inl (Or.inl he)
      refine ⟨hmem.2, ?_⟩
      rw [h4 p he]
      exact CantorExit.gapCentre_mem_closedGap e
  -- 6. room
  have h6 : heightLift θInf '' spanDomain ⊆ E.source := by
    rintro _ ⟨p, hp, rfl⟩
    exact hreg (norm_heightLift_le hp)
  -- 7. rim
  have h7 : ∀ u : Real.Angle, stagePlacement T D w (heightLift θInf (innerCircleMap 2 u)) =
      ((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) := by
    intro u
    have hu : innerCircleMap 2 u ∈ truncEdge 2 := truncEdge_eq_range ▸ mem_range_self u
    have e1 : heightLift θInf (innerCircleMap 2 u) = heightLift θ₁ (innerCircleMap 2 u) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show θInf (innerCircleMap 2 u) = θ₁ (innerCircleMap 2 u)
      rw [h4 _ hu, hθ₁edge _ hu]
    rw [e1, hmark₁]
  -- 8. flatness
  have hregion : heightLift θInf '' truncDisk 2 ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact norm_heightLift_le hp.1
  have h8 : Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θInf '' truncDisk 2)) := by
    have f0 := isFlatTwoCell_heightLift_truncDisk (R := 2) (by norm_num) le_rfl hcont h3
    have f1 := Poincare4D.BingShrinking.Whitehead.IsFlatTwoCell.image_of_openOn f0 E.open_source
      (hregion.trans hreg) E.continuousOn E.injOn (fun V hV hVs => E.isOpen_image_of_subset_source hV hVs)
    have himg : E '' (heightLift θInf '' truncDisk 2) = stagePlacement T D w '' (heightLift θInf '' truncDisk 2) :=
      Set.image_congr fun x hx => heq x (hregion hx)
    rwa [himg] at f1
  -- 9. box cut
  have hinj : InjOn (stagePlacement T D w) {x : Ambient | ‖x.2.2‖ ≤ 2} := by
    intro x hx y hy hxy
    exact E.injOn (hreg hx) (hreg hy) (by rw [heq x hx, heq y hy]; exact hxy)
  have h9 : stagePlacement T D w '' (heightLift θInf '' truncDisk 2) ∩ stageBox T D w L w₀ =
      range (fun u : Real.Angle => (((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) := by
    rw [← hbox, ← hinj.image_inter hregion (Poincare4D.ActualTypeIIStagePlacement.spanBox_subset_region L w₀)]
    have hcut : heightLift θInf '' truncDisk 2 ∩ spanBox 2 L w₀ = heightLift θInf '' truncEdge 2 := by
      ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hbx⟩
        have hpe : p ∈ truncEdge 2 := by
          refine (h5 p hp).1 ⟨hbx.1, ?_⟩
          rw [← hgap]
          exact hbx.2
        exact ⟨p, hpe, rfl⟩
      · rintro ⟨p, hpe, rfl⟩
        have hp := truncEdge_subset_truncDisk (R := 2) (by norm_num) le_rfl hpe
        obtain ⟨k1, k2⟩ := (h5 p hp).2 hpe
        refine ⟨⟨p, hp, rfl⟩, k1, ?_⟩
        rw [hgap]
        exact k2
    rw [hcut, truncEdge_eq_range, ← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext fun u => h7 u)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **The SAME original continuous limit: clasp, marked rim, flat disk and exact box cut** (frozen
`limitGeometryTarget`). -/
theorem limitGeometry_holds : limitGeometryTarget := by
  intro T D w e ε hε
  obtain ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    θ, b, εs, r, θInf, hθ0, hb0, hε0, hinvs, hsteps, hsum, htail, hcont, hunif, hbound, hfix, hgap⟩ :=
    Poincare4D.ActualTypeIIRelevelStep.relevelLimitBase_holds T D w e ε hε
  have hInf0 : ∀ p, |θInf p - θ₁ p| ≤ 2 * ε₀ := by
    intro p
    have := hbound 0 p
    rwa [hθ0, hε0] at this
  exact ⟨h1, h2, h3, W, κ, θ₁, a, δ, c1, c2, c3, c4, c5, c6, c7, c8, c9, hδ, hm, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, J, Fdisk, E, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hid, ε₀, hinv, h4, h5,
    θ, b, εs, r, θInf, hθ0, hb0, hε0, hinvs, hsteps, hsum, htail, hcont, hunif, hbound, hfix, hgap,
    nine_outputs hinv.2.2.2.1 h5 c12 c13 c15 c18 d4 d7 d10 hcont hInf0 hfix⟩

end Poincare4D.ActualTypeIILimitGeometry
