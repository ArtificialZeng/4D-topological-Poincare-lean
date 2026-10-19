import NativeFiberChartTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Genuine halfspace chart of the COMPLETE ORIGINAL level at an actual
bottom point. Its first coordinate is exactly original physical height. -/
theorem exists_actual_bottom_level_chart_with_depth
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : P)
    (hc : g (bottom (U : Set P) p)=c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => g (bottom (U : Set P) x)) p) :
    ∃ E : OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4),
      (⟨bottom (U : Set P) p,hc⟩ : FullLevel U g c)∈E.source ∧
      ∀ w∈E.source, (w.val.val.2 : ℝ)<1/2 ∧ (E w).val 0=(w.val.val.2 : ℝ) := by
  obtain ⟨V,hV,hp,hsub,G,hG,hGc,hs,heq⟩ :=
    exists_actual_regular_bottom_boundary_extension U g hg c p hc hr
  let VO : Opens (P × ℝ) := ⟨V,hV⟩
  let eD := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
    ⟨bottom (U : Set P) p⟩).symm
  let e := eD.toOpenPartialHomeomorph
  have hsrc (q : P × unitInterval) (hq : (q.2 : ℝ)<1/2) : q∈e.source := by
    change q∈(openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
      ⟨bottom (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inl (show (q.2 : ℝ)<1 by linarith)
  have hval (q : P × unitInterval) (hq : q∈e.source) : (e q).val=q := eD.left_inv hq
  have hpSrc : (p,0)∈e.source := hsrc (p,0) (by norm_num)
  have hanchor : e (p,0)=bottom (U : Set P) p := Subtype.ext (hval _ hpSrc)
  have hcf : (g ∘ e) (p,0)=c := by
    change g (e (p,0))=c
    rw [hanchor]
    exact hc
  have heqf (q : P × unitInterval) (hq : nativeProductCoordinates q∈VO) :
      G (nativeProductCoordinates q)=(g ∘ e) q := by
    have hqs : q∈e.source := hsrc q (hsub hq)
    have hw : ((e q).val.1,((e q).val.2 : ℝ))∈V := by rw [hval q hqs]; exact hq
    have hh := heq (e q) hw
    rw [hval q hqs] at hh
    exact hh
  obtain ⟨C,hC,hread⟩ := exists_native_product_level_chart_of_extension
    (g ∘ e) c p hcf VO hp hsub G hG heqf hs
  have hd (q : P × unitInterval) (hq : q∈e.source) :
      ((e q).val.2 : ℝ)=(q.2 : ℝ) := congrArg (fun z : P × unitInterval => (z.2 : ℝ)) (hval q hq)
  obtain ⟨E,hE,hEread⟩ := exists_fiber_chart_from_native_product e g c p hpSrc hcf
    (fun w => (w.val.2 : ℝ)) hd C hC hread
  refine ⟨E,?_,hEread⟩
  have hcenter : (⟨e (p,0),hcf⟩ : FullLevel U g c)=⟨bottom (U : Set P) p,hc⟩ :=
    Subtype.ext hanchor
  exact hcenter ▸ hE

/-- The halfspace chart boundary agrees EXACTLY with the physical two-end
boundary on its whole source, not only at the selected center point. -/
theorem exists_bottom_level_halfspace_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : P)
    (hc : g (bottom (U : Set P) p)=c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => g (bottom (U : Set P) x)) p) :
    ∃ E : OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4),
      (⟨bottom (U : Set P) p,hc⟩ : FullLevel U g c)∈E.source ∧
      ∀ w∈E.source, ((E w).val 0=0 ↔
        w.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P))) := by
  obtain ⟨E,hE,hread⟩ := exists_actual_bottom_level_chart_with_depth U g hg c p hc hr
  refine ⟨E,hE,?_⟩
  intro w hw
  obtain ⟨hsmall,hcoord⟩ := hread w hw
  rw [hcoord,actual_mem_ends_iff]
  constructor
  · exact Or.inl
  · rintro (h0|h1)
    · exact h0
    · linarith

end Poincare4D.ActualRegularMiddleLevelBoundary
