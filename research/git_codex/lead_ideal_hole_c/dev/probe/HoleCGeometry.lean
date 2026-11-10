import HoleCWindows
import HoleCSmallness

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (stageT Ambient solidTorus)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint closedGap)

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
  {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step}

/-- The quotient parametrization is injective off the crushed faces and disk. -/
theorem holeCParam_inj (hP : IsPathDesign P) {Xc : Type} [MetricSpace Xc]
    (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc) {r₀ L lam lam' : ℝ}
    (hr : r₀ ≤ 2) (hLr : L ≤ 1 + (2 - r₀) / 4)
    (h0 : 0 < lam) (hL : lam ≤ L) (h0' : 0 < lam') (hL' : lam' ≤ L)
    {X Y : Ambient} (hX : X ∈ faceModel e) (hY : Y ∈ faceModel e)
    (hXr : ‖X.2.2‖ ≤ r₀) (hYr : ‖Y.2.2‖ ≤ r₀)
    (hS : holeRay e p lam X ∈ holeCSingletonLocus P θ e p)
    (hcoreY : holeRay e p lam' Y ∈ coreK)
    (heq : holeCParam qc e p lam X = holeCParam qc e p lam' Y) : lam = lam' ∧ X = Y := by
  have hcoreX := coreU_subset_coreK hS.1.1
  unfold holeCParam at heq
  rw [coreProj_of_mem hcoreX, coreProj_of_mem hcoreY] at heq
  exact holeRay_inj e p hr hLr h0 hL h0' hL' hX hY hXr hYr
    (holeCRel_eq_of_mem_singletonLocus hP hS ((hqc.2.2 _ _).1 heq))

/-- A face charted over a unit solid torus lies in its model tube, within the common norm margin. -/
theorem holeCChartFace_mem (hP : IsPathDesign P) (hp : p ∈ P e) {r₀ : ℝ}
    (hmargin : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀)
    {d : Bool} {K : ℕ} {r : List Step} (hr : r ∈ holeCModelIdx P e p d K) (st : Step)
    {q : Ambient} (hq : q ∈ solidTorus 1) :
    chartFace r st (holeCFaceLevel e d) q ∈ faceModel e ∧
      ‖(chartFace r st (holeCFaceLevel e d) q).2.2‖ ≤ r₀ := by
  have hnorm : ‖q.2.2‖ ≤ 1 := (norm_snd_le q.2).trans hq
  have hout := outer_unit_mem_openT st (x := (q.1, q.2.2)) hnorm
  have htube : pathMap r (outer st (q.1, q.2.2)) ∈ tube3 r :=
    mem_image_of_mem _ (openT_subset_stageT hout)
  exact ⟨holeCFace_mem e d (tube3_subset_stageT r htube), holeCModel_norm_le hP hp hmargin hr htube⟩

/-- A single model level chart passes through the C quotient over any window avoiding ratio one. -/
theorem exists_holeCLevelChart (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hp : p ∈ P e) {r₀ δ : ℝ} (hr₀ : r₀ < 2)
    (hmargin : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀)
    (hdisk : ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p '' stageT →
      X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ ≤ |X.2.1 - y|) (hδ : 0 < δ)
    {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc)
    {d : Bool} {K : ℕ} {r : List Step} (hr : r ∈ holeCModelIdx P e p d K) (st : Step)
    (hc : holeCFaceLevel e d ≠ gapCentre e) (h : ℝ ≃ₜ ℝ)
    (hwindow : ∀ t : ℝ, |t| ≤ 1 → 0 < h t ∧ h t < 1 + (2 - r₀) / 4 ∧ h t ≤ 2 ∧
      (h t - 1) * gapHalfWidth e < δ ∧ h t ≠ 1) :
    ∃ Φ : OpenPartialHomeomorph Ambient Xc, solidTorus 1 ⊆ Φ.source ∧
      ∀ q : Ambient, Φ q = holeCParam qc e p (h q.2.1) (chartFace r st (holeCFaceLevel e d) q) := by
  obtain ⟨k, hkS, hk⟩ := exists_holeCQuotientChart hP hne hρ hF hp qc hqc
  refine ⟨(holeChart e p r st (holeCFaceLevel e d) hc h).trans k, ?_, ?_⟩
  · intro q hq
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨holeChart_source e p r st _ hc h hr₀
      (fun x hx => holeCModel_norm_le hP hp hmargin hr (mem_image_of_mem _ hx))
      (fun t ht => ⟨(hwindow t ht).1, (hwindow t ht).2.1⟩) hq, ?_⟩
    rw [hkS]
    change holeChart e p r st (holeCFaceLevel e d) hc h q ∈ holeCSingletonLocus P θ e p
    rw [holeChart_apply]
    have ht : |q.2.1| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le q.2).trans hq
    obtain ⟨hpos, hbound, htwo, hd, hn⟩ := hwindow q.2.1 ht
    obtain ⟨hface, hnorm⟩ := holeCChartFace_mem hP hp hmargin hr st hq
    exact holeRay_mem_singletonLocus hP hr₀.le hdisk hδ hpos hbound.le htwo hd hn hface hnorm
  · intro q
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hk, holeChart_apply]
    rfl

end Poincare4D.IdealDesign
