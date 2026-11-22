import H3OriginalCorners
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)

namespace Poincare4D.H3.OriginalCorner

def tangentPlane : (ℝ × ℝ) →L[ℝ] Four :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

def normalQuotient (L : Four ≃L[ℝ] Four) :
    (Four ⧸ LinearMap.ker (normalCoordinates L).toLinearMap) ≃ₗ[ℝ] ℝ × ℝ :=
  LinearMap.quotKerEquivOfSurjective _ (normalCoordinates_surjective L)

section Level
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 4) S]
  {e : LevelChart (S := S)} {d a : ℂ → S} {q : S}

/-- These are the quotient classes of the derivatives of the actual two sheets
in the unused directions of their straightening charts. -/
theorem CornerChart.quotient_basis (M : CornerChart e d a q) :
    normalQuotient M.derivative (Submodule.Quotient.mk (fderiv ℝ (e ∘ d) 0 Complex.I)) = (1, 0) ∧
    normalQuotient M.derivative (Submodule.Quotient.mk (fderiv ℝ (e ∘ a) 0 Complex.I)) = (0, 1) :=
  ⟨M.normal_desc, M.normal_asc⟩

theorem CornerChart.quadrant_derivative (M : CornerChart e d a q) :
    HasFDerivAt (e ∘ M.chart ∘ outwardPlane)
      (M.derivative.toContinuousLinearMap.comp tangentPlane) (0 : ℝ × ℝ) := by
  have ho : (0 : Four) ∈ M.chart.source :=
    M.square_mem 0 (mem_ball_self M.radius_pos) 0 (mem_ball_self M.radius_pos)
  have hc : (e ∘ M.chart) =ᶠ[𝓝 (0 : Four)] M.branch := by
    filter_upwards [M.chart.open_source.mem_nhds ho] with z hz
    rw [M.chart_eq] at hz ⊢
    change e (e.symm (M.branch z)) = M.branch z
    exact e.toPartialEquiv.right_inv hz.2
  have hbranch : HasFDerivAt M.branch M.derivative.toContinuousLinearMap 0 :=
    M.derivative_eq.congr_of_eventuallyEq (Filter.Eventually.of_forall M.branch_formula)
  have ht : HasFDerivAt outwardPlane tangentPlane (0 : ℝ × ℝ) := tangentPlane.hasFDerivAt
  have hzero : outwardPlane (0 : ℝ × ℝ) = 0 := by simp [outwardPlane]
  have hmain : HasFDerivAt (e ∘ M.chart) M.derivative.toContinuousLinearMap (outwardPlane 0) := by
    rw [hzero]
    exact hbranch.congr_of_eventuallyEq hc
  exact hmain.comp 0 ht

/- Capture the full sheet near the corner by an actual chart on its source.
This uses the original embedding, so returns of the same sheet from outside
the source chart are excluded. -/
omit [ChartedSpace (EuclideanHalfSpace 4) S] in
theorem sourceRoom {f : Sphere2 → S} (hf : IsEmbedding f)
    (D : PartialDiffeomorph 𝓘(ℝ, ℂ) SphereModel ℂ Sphere2 ∞)
    (h0 : (0 : ℂ) ∈ D.source) {r : ℝ} (hr : 0 < r) :
    ∃ O : Set S, IsOpen O ∧ f (D 0) ∈ O ∧
      ∀ x, f x ∈ O → ∃ z ∈ ball (0 : ℂ) r, D z = x := by
  let V := ball (0 : ℂ) r ∩ D.source
  have hV : IsOpen V := isOpen_ball.inter D.open_source
  have hU : IsOpen (D '' V) :=
    (D.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source inter_subset_right).mpr hV
  obtain ⟨O, hO, hEq⟩ := hf.isInducing.isOpen_iff.mp hU
  refine ⟨O, hO, ?_, ?_⟩
  · change D 0 ∈ f ⁻¹' O
    rw [hEq]
    exact ⟨0, ⟨mem_ball_self hr, h0⟩, rfl⟩
  · intro x hx
    change x ∈ f ⁻¹' O at hx
    rw [hEq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz.1, rfl⟩

theorem CornerChart.selectedSheetGerm (M : CornerChart e d a q) {f g : Sphere2 → S}
    (hf : IsEmbedding f) (hg : IsEmbedding g)
    (D A : PartialDiffeomorph 𝓘(ℝ, ℂ) SphereModel ℂ Sphere2 ∞)
    (hD : (0 : ℂ) ∈ D.source) (hA : (0 : ℂ) ∈ A.source)
    (hd : ∀ z, d z = f (D z)) (ha : ∀ z, a z = g (A z)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ M.radius ∧ ε ≤ 1 ∧
      ∀ z ∈ ball (0 : ℂ) ε, ∀ w ∈ ball (0 : ℂ) ε,
        (M.chart (z, w) ∈ range f ↔ w = 0) ∧
        (M.chart (z, w) ∈ range g ↔ z = 0) := by
  have hr0 := mem_ball_self (x := (0 : ℂ)) M.radius_pos
  have hf0 : f (D 0) = q := (hd 0).symm.trans ((M.desc_axis 0 hr0).symm.trans M.center)
  have hg0 : g (A 0) = q := (ha 0).symm.trans ((M.asc_axis 0 hr0).symm.trans M.center)
  obtain ⟨O, hO, ho, hfO⟩ := sourceRoom hf D hD M.radius_pos
  obtain ⟨V, hV, hv, hgV⟩ := sourceRoom hg A hA M.radius_pos
  have h0 : (0 : Four) ∈ M.chart.source := M.square_mem 0 hr0 0 hr0
  have hc : ContinuousAt M.chart (0 : Four) :=
    M.chart.contMDiffOn.continuousOn.continuousAt (M.chart.open_source.mem_nhds h0)
  have hn : M.chart ⁻¹' (O ∩ V) ∈ 𝓝 (0 : Four) :=
    hc.preimage_mem_nhds ((hO.inter hV).mem_nhds ⟨M.center.symm ▸ hf0 ▸ ho, M.center.symm ▸ hg0 ▸ hv⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let ε := min (min δ M.radius) 1
  have hε : 0 < ε := lt_min (lt_min hδ M.radius_pos) zero_lt_one
  have heδ : ε ≤ δ := (min_le_left ..).trans (min_le_left ..)
  have her : ε ≤ M.radius := (min_le_left ..).trans (min_le_right ..)
  refine ⟨ε, hε, her, min_le_right .., ?_⟩
  intro z hz w hw
  have hz' := Metric.ball_subset_ball her hz
  have hw' := Metric.ball_subset_ball her hw
  have hm := M.square_mem z hz' w hw'
  have hOV := hball (show (z,w) ∈ ball (0 : Four) δ from
    max_lt ((mem_ball.mp hz).trans_le heδ) ((mem_ball.mp hw).trans_le heδ))
  constructor
  · constructor
    · rintro ⟨x, hx⟩
      obtain ⟨u, hu, hux⟩ := hfO x (hx.symm ▸ hOV.1)
      have hsame : M.chart (u,0) = M.chart (z,w) :=
        (M.desc_axis u hu).trans ((hd u).trans ((congrArg f hux).trans hx))
      exact (congrArg Prod.snd
        (M.chart.toPartialEquiv.injOn (M.square_mem u hu 0 hr0) hm hsame)).symm
    · rintro rfl
      exact ⟨D z, (hd z).symm.trans (M.desc_axis z hz').symm⟩
  · constructor
    · rintro ⟨x, hx⟩
      obtain ⟨u, hu, hux⟩ := hgV x (hx.symm ▸ hOV.2)
      have hsame : M.chart (0,u) = M.chart (z,w) :=
        (M.asc_axis u hu).trans ((ha u).trans ((congrArg g hux).trans hx))
      exact (congrArg Prod.fst
        (M.chart.toPartialEquiv.injOn (M.square_mem 0 hr0 u hu) hm hsame)).symm
    · rintro rfl
      exact ⟨A w, (ha w).symm.trans (M.asc_axis w hw').symm⟩

/- A genuine absence of third hits gives a uniform open neighborhood
avoiding their compact images. -/
omit [ChartedSpace (EuclideanHalfSpace 4) S] in
theorem neighborhoodOffOtherSheets [T2Space S] {κ ι : Type*} [Finite κ] [Finite ι]
    (d : κ → C(Sphere2, S)) (a : ι → C(Sphere2, S)) (k : κ) (j : ι)
    (p : S) (hd : ∀ k', k' ≠ k → p ∉ range (d k'))
    (ha : ∀ j', j' ≠ j → p ∉ range (a j')) :
    ∃ O : Set S, IsOpen O ∧ p ∈ O ∧
      (∀ k', k' ≠ k → Disjoint O (range (d k'))) ∧
      (∀ j', j' ≠ j → Disjoint O (range (a j'))) := by
  let D : Set S := ⋃ k' : {l // l ≠ k}, range (d k'.val)
  let A : Set S := ⋃ j' : {l // l ≠ j}, range (a j'.val)
  have hD : IsClosed D := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (d l.val).continuous).isClosed
  have hA : IsClosed A := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (a l.val).continuous).isClosed
  refine ⟨(D ∪ A)ᶜ, (hD.union hA).isOpen_compl, ?_, ?_, ?_⟩
  · rintro (h | h)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp h
      exact hd l.val l.property hl
    · obtain ⟨l, hl⟩ := mem_iUnion.mp h
      exact ha l.val l.property hl
  · intro l hl
    rw [Set.disjoint_left]
    exact fun _ hx hy => hx (Or.inl (mem_iUnion.mpr ⟨⟨l,hl⟩, hy⟩))
  · intro l hl
    rw [Set.disjoint_left]
    exact fun _ hx hy => hx (Or.inr (mem_iUnion.mpr ⟨⟨l,hl⟩, hy⟩))

end Level
end Poincare4D.H3.OriginalCorner
