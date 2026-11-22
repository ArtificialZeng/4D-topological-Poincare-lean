import H3OriginalCornersLiteral
import H3CornerOrientedReads
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalCorner

/-- The real determinant of the source frame `[r, I*r]`. This applies to the
actual outward velocity even when the endpoint parameter is reversed. -/
theorem sourceFrame_positive (r : ℂ) (hr : r ≠ 0) :
    0 < r.re * (Complex.I * r).im - (Complex.I * r).re * r.im := by
  simpa [Complex.mul_im, Complex.mul_re, Complex.normSq_apply, sub_neg_eq_add] using
    (Complex.normSq_pos.mpr hr)

/-- From `[D_t,D_u,A_t,A_u]` to `[D_t,A_t,D_u,A_u]`. -/
theorem diskComplement_swap :
    Equiv.Perm.sign (Equiv.swap (1 : Fin 4) (2 : Fin 4)) = -1 := by
  apply Equiv.Perm.sign_swap
  decide

private theorem unusedJet_eq {χ : NativeChart} {p q : Sphere2} {u v : ℂ}
    {A : ChartArc χ p q u v} {r : Bool} (D : SourceGerm A r)
    {F : ℂ → Four} (h : DifferentiableAt ℝ F (A.curve (outward r 0))) :
    fderiv ℝ (F ∘ sourceMap A.curve r) 0 Complex.I =
      fderiv ℝ F (A.curve (outward r 0)) (Complex.I * velocity A.curve r) := by
  have h₀ : sourceMap A.curve r 0 = A.curve (outward r 0) := by simp [sourceMap]
  have hF : HasFDerivAt F (fderiv ℝ F (A.curve (outward r 0))) (sourceMap A.curve r 0) := by
    rw [h₀]
    exact h.hasFDerivAt
  rw [(hF.comp 0 D.derivative_eq).fderiv]
  change fderiv ℝ F (A.curve (outward r 0)) (D.derivative Complex.I) = _
  rw [D.derivative_formula]

section Original
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

theorem ActualCorner.original_normal_jets
    {C : BPairCertificate B first second χd χa ud vd ua va} {r : Bool}
    {G : ActualGerms C r} (M : ActualCorner C r G) :
    letI := (T.Nsmooth i 7).charts
    normalQuotient M.model.derivative
      (Submodule.Quotient.mk (fderiv ℝ (G.chart ∘ B.d k ∘ χd.e.symm)
        (C.descending.curve (outward r 0)) (Complex.I * velocity C.descending.curve r))) = (1, 0) ∧
    normalQuotient M.model.derivative
      (Submodule.Quotient.mk (fderiv ℝ (G.chart ∘ B.a j ∘ χa.e.symm)
        (C.ascending.curve (outward (!r) 0)) (Complex.I * velocity C.ascending.curve (!r)))) = (0, 1) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  have hd := (G.desc_smooth.contDiffAt (G.desc_open.mem_nhds G.desc_mem)).differentiableAt (by simp)
  have ha := (G.asc_smooth.contDiffAt (G.asc_open.mem_nhds G.asc_mem)).differentiableAt (by simp)
  obtain ⟨hD,hA⟩ := M.model.quotient_basis
  change normalQuotient M.model.derivative (Submodule.Quotient.mk
    (fderiv ℝ ((G.chart ∘ B.d k ∘ χd.e.symm) ∘ sourceMap C.descending.curve r) 0 Complex.I)) = _ at hD
  change normalQuotient M.model.derivative (Submodule.Quotient.mk
    (fderiv ℝ ((G.chart ∘ B.a j ∘ χa.e.symm) ∘ sourceMap C.ascending.curve (!r)) 0 Complex.I)) = _ at hA
  rw [unusedJet_eq M.descSource hd] at hD
  rw [unusedJet_eq M.ascSource ha] at hA
  exact ⟨hD, hA⟩

theorem ActualCorner.third_sheet_room
    {C : BPairCertificate B first second χd χa ud vd ua va} {r : Bool}
    {G : ActualGerms C r} (M : ActualCorner C r G)
    (hd : ∀ k', k' ≠ k → cornerValue first second r ∉ range (B.d k'))
    (ha : ∀ j', j' ≠ j → cornerValue first second r ∉ range (B.a j')) :
    letI := (T.Nsmooth i 7).charts
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ M.model.radius ∧
      ∀ z ∈ ball (0 : ℂ) ε, ∀ w ∈ ball (0 : ℂ) ε,
        (∀ k', k' ≠ k → M.model.chart (z,w) ∉ range (B.d k')) ∧
        (∀ j', j' ≠ j → M.model.chart (z,w) ∉ range (B.a j')) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨O, hO, hq, hdO, haO⟩ := neighborhoodOffOtherSheets B.d B.a k j _ hd ha
  have h0 : (0 : Four) ∈ M.model.chart.source := M.model.square_mem _
    (mem_ball_self M.model.radius_pos) _ (mem_ball_self M.model.radius_pos)
  have hc := M.model.chart.contMDiffOn.continuousOn.continuousAt
    (M.model.chart.open_source.mem_nhds h0)
  have hn := hc.preimage_mem_nhds (hO.mem_nhds (M.model.center.symm ▸ hq))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min δ M.model.radius, lt_min hδ M.model.radius_pos, min_le_right .., ?_⟩
  intro z hz w hw
  have hz' := Metric.ball_subset_ball (min_le_left δ M.model.radius) hz
  have hw' := Metric.ball_subset_ball (min_le_left δ M.model.radius) hw
  have hmem := hball (show (z,w) ∈ ball (0 : Four) δ from max_lt (mem_ball.mp hz') (mem_ball.mp hw'))
  exact ⟨fun k' hk => (Set.disjoint_left.mp (hdO k' hk)) hmem,
    fun j' hj => (Set.disjoint_left.mp (haO j' hj)) hmem⟩

end Original
end Poincare4D.H3.OriginalCorner
