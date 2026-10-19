import NativeProductSmoothChart
import AmbientSmoothChartTransfer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Manifold DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev actualEnds (U : Opens P) (w : CappedCylinder (U : Set P)) : Prop :=
  w∈range (bottom (U : Set P)) ∪ range (top (U : Set P))

/-- Same original arbitrary native g and actual bottom derivative internally
produce every extension, pair coordinate, smooth chart and inverse formula. -/
theorem exists_actual_bottom_smooth_level_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : P)
    (hc : g (bottom (U : Set P) p)=c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => g (bottom (U : Set P) x)) p) :
    Nonempty (AmbientSmoothLevelChart nativeModel (fun w => g w=c) (actualEnds U)
      (⟨bottom (U : Set P) p,hc⟩ : FullLevel U g c)) := by
  obtain ⟨V,hV,hp,hsub,G,hG,_hGc,hs,heq⟩ :=
    exists_actual_regular_bottom_boundary_extension U g hg c p hc hr
  let VO : Opens (P × ℝ) := ⟨V,hV⟩
  let e : PartialDiffeomorph nativeModel nativeModel (P × unitInterval)
      (CappedCylinder (U : Set P)) ∞ :=
    (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
      ⟨bottom (U : Set P) p⟩).symm
  have hsrc (q : P × unitInterval) (hq : (q.2 : ℝ)<1/2) : q∈e.source := by
    change q∈(openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
      ⟨bottom (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inl (show (q.2 : ℝ)<1 by linarith)
  have hval (q : P × unitInterval) (hq : q∈e.source) : (e q).val=q := e.left_inv hq
  have hpSrc : (p,0)∈e.source := hsrc (p,0) (by norm_num)
  have hanchor : e (p,0)=bottom (U : Set P) p := Subtype.ext (hval _ hpSrc)
  have hcf : (g ∘ e) (p,0)=c := by change g (e (p,0))=c; rw [hanchor]; exact hc
  have heqf (q : P × unitInterval) (hq : nativeProductCoordinates q∈VO) :
      G (nativeProductCoordinates q)=(g ∘ e) q := by
    have hqs : q∈e.source := hsrc q (hsub hq)
    have hw : ((e q).val.1,((e q).val.2 : ℝ))∈V := by rw [hval q hqs]; exact hq
    have hh := heq (e q) hw
    rw [hval q hqs] at hh
    exact hh
  let D := ProductBoundarySliceData.ofExtension (g ∘ e) c p hcf VO hp hsub G hG heqf hs
  have hbd : actualEnds U (e (p,0)) := Or.inl ⟨p,hanchor.symm⟩
  let C := transferAmbientSmoothLevelChart e (g ∘ e) g c (fun _ _ => rfl) (p,0) hpSrc hcf
    (fun q : P × unitInterval => (q.2 : ℝ)=0) (actualEnds U) D.nativeSmoothChart
    (iff_of_true rfl hbd)
  have hcenter : (⟨e (p,0),hcf⟩ : FullLevel U g c)=⟨bottom (U : Set P) p,hc⟩ :=
    Subtype.ext hanchor
  exact ⟨hcenter ▸ C⟩

/-- Top mirror keeps the actual open cap U and true native interval
reflection, and produces smooth data rather than a topological-only chart. -/
theorem exists_actual_top_smooth_level_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : U)
    (hc : g (top (U : Set P) p)=c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => g (top (U : Set P) x)) p) :
    Nonempty (AmbientSmoothLevelChart nativeModel (fun w => g w=c) (actualEnds U)
      (⟨top (U : Set P) p,hc⟩ : FullLevel U g c)) := by
  obtain ⟨V,hV,hp,hsub,G,hG,_hGc,hs,heq⟩ :=
    exists_actual_regular_top_boundary_extension U g hg c p hc hr
  let VO : Opens (U × ℝ) := ⟨V,hV⟩
  let R := DifferentialGeometry.Topology.Manifold.unitIntervalReflection
  let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨p⟩) R.toPartialDiffeomorph
  let eB := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
    ⟨top (U : Set P) p⟩).symm
  let e : PartialDiffeomorph nativeModel nativeModel (U × unitInterval)
    (CappedCylinder (U : Set P)) ∞ := eA.trans eB
  have hsrc (q : U × unitInterval) : q∈e.source := by
    change q∈eA.source ∧ eA q∈eB.source
    refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
    change (q.1.val,R q.2)∈(openSubtypePartialDiffeomorph nativeModel
      (CappedBoundary.cappedOpen U) ⟨top (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inr q.1.property
  have hval (q : U × unitInterval) : (e q).val=(q.1.val,R q.2) := eB.left_inv (hsrc q).2
  have hreflect (t : unitInterval) : 1-(R t : ℝ)=(t : ℝ) := by
    change 1-(1-(t : ℝ))=(t : ℝ)
    ring
  have hanchor : e (p,0)=top (U : Set P) p := by
    apply Subtype.ext
    rw [hval]
    change (p.val,R 0)=(p.val,1)
    congr 1
    exact Subtype.ext (by change 1-(0:ℝ)=1; ring)
  have hcf : (g ∘ e) (p,0)=c := by change g (e (p,0))=c; rw [hanchor]; exact hc
  have heqf (q : U × unitInterval) (hq : nativeProductCoordinates q∈VO) :
      G (nativeProductCoordinates q)=(g ∘ e) q := by
    have hh := heq (q.1,R q.2) (by rw [hreflect]; exact hq)
    rw [hreflect] at hh
    have hsame : e q=topProductEmbedding U (q.1,R q.2) := Subtype.ext (hval q)
    exact hh.trans (congrArg g hsame).symm
  let D := ProductBoundarySliceData.ofExtension (g ∘ e) c p hcf VO hp hsub G hG heqf hs
  have hbd : actualEnds U (e (p,0)) := Or.inr ⟨p,hanchor.symm⟩
  let C := transferAmbientSmoothLevelChart e (g ∘ e) g c (fun _ _ => rfl) (p,0) (hsrc (p,0)) hcf
    (fun q : U × unitInterval => (q.2 : ℝ)=0) (actualEnds U) D.nativeSmoothChart
    (iff_of_true rfl hbd)
  have hcenter : (⟨e (p,0),hcf⟩ : FullLevel U g c)=⟨top (U : Set P) p,hc⟩ :=
    Subtype.ext hanchor
  exact ⟨hcenter ▸ C⟩

end Poincare4D.ActualRegularMiddleLevelSmooth
