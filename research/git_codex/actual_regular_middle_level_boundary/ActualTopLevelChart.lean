import ActualBottomLevelChart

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

/-- Top halfspace chart of the literal FULL original level. The first
coordinate is the true inward depth 1-height, not a replacement model. -/
theorem exists_actual_top_level_chart_with_depth
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : U)
    (hc : g (top (U : Set P) p)=c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => g (top (U : Set P) x)) p) :
    ∃ E : OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4),
      (⟨top (U : Set P) p,hc⟩ : FullLevel U g c)∈E.source ∧
      ∀ w∈E.source, 1-(w.val.val.2 : ℝ)<1/2 ∧
        (E w).val 0=1-(w.val.val.2 : ℝ) := by
  obtain ⟨V,hV,hp,hsub,G,hG,hGc,hs,heq⟩ :=
    exists_actual_regular_top_boundary_extension U g hg c p hc hr
  let VO : Opens (U × ℝ) := ⟨V,hV⟩
  let R := DifferentialGeometry.Topology.Manifold.unitIntervalReflection
  let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨p⟩) R.toPartialDiffeomorph
  let eB := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
    ⟨top (U : Set P) p⟩).symm
  let eD := eA.trans eB
  let e := eD.toOpenPartialHomeomorph
  have hsrc (q : U × unitInterval) : q∈e.source := by
    change q∈eA.source ∧ eA q∈eB.source
    refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
    change (q.1.val,R q.2)∈(openSubtypePartialDiffeomorph nativeModel
      (CappedBoundary.cappedOpen U) ⟨top (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inr q.1.property
  have hval (q : U × unitInterval) : (e q).val=(q.1.val,R q.2) :=
    eB.left_inv (hsrc q).2
  have hreflect (t : unitInterval) : 1-(R t : ℝ)=(t : ℝ) := by
    change 1-(1-(t : ℝ))=(t : ℝ)
    ring
  have hanchor : e (p,0)=top (U : Set P) p := by
    apply Subtype.ext
    rw [hval]
    change (p.val,R 0)=(p.val,1)
    congr 1
    exact Subtype.ext (by change 1-(0:ℝ)=1; ring)
  have hcf : (g ∘ e) (p,0)=c := by
    change g (e (p,0))=c
    rw [hanchor]
    exact hc
  have heqf (q : U × unitInterval) (hq : nativeProductCoordinates q∈VO) :
      G (nativeProductCoordinates q)=(g ∘ e) q := by
    have hh := heq (q.1,R q.2) (by rw [hreflect]; exact hq)
    rw [hreflect] at hh
    have hsame : e q=topProductEmbedding U (q.1,R q.2) := Subtype.ext (hval q)
    exact hh.trans (congrArg g hsame).symm
  obtain ⟨C,hC,hread⟩ := exists_native_product_level_chart_of_extension
    (g ∘ e) c p hcf VO hp hsub G hG heqf hs
  have hd (q : U × unitInterval) (_hq : q∈e.source) :
      1-((e q).val.2 : ℝ)=(q.2 : ℝ) := by rw [hval]; exact hreflect q.2
  obtain ⟨E,hE,hEread⟩ := exists_fiber_chart_from_native_product e g c p (hsrc (p,0)) hcf
    (fun w => 1-(w.val.2 : ℝ)) hd C hC hread
  refine ⟨E,?_,hEread⟩
  have hcenter : (⟨e (p,0),hcf⟩ : FullLevel U g c)=⟨top (U : Set P) p,hc⟩ :=
    Subtype.ext hanchor
  exact hcenter ▸ hE

/-- On the whole top-chart source the halfspace boundary is precisely the
physical two-end boundary of the original native W. -/
theorem exists_top_level_halfspace_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : U)
    (hc : g (top (U : Set P) p)=c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => g (top (U : Set P) x)) p) :
    ∃ E : OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4),
      (⟨top (U : Set P) p,hc⟩ : FullLevel U g c)∈E.source ∧
      ∀ w∈E.source, ((E w).val 0=0 ↔
        w.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P))) := by
  obtain ⟨E,hE,hread⟩ := exists_actual_top_level_chart_with_depth U g hg c p hc hr
  refine ⟨E,hE,?_⟩
  intro w hw
  obtain ⟨hsmall,hcoord⟩ := hread w hw
  rw [hcoord,actual_mem_ends_iff]
  constructor
  · intro h
    right
    linarith
  · rintro (h0|h1) <;> linarith

end Poincare4D.ActualRegularMiddleLevelBoundary
