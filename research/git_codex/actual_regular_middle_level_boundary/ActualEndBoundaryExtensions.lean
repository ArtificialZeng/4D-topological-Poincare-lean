import NativeProductBoundaryExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The SAME arbitrary native smooth g has a genuine smooth extension near
an original bottom point, agreeing with g on all actual W points in the
positive half neighborhood. It is not assumed constant on a collar. -/
theorem exists_actual_bottom_boundary_extension
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (p : P) :
    ∃ V : Set (P × ℝ), IsOpen V ∧ (p,0) ∈ V ∧
      V ⊆ {z : P × ℝ | z.2 < 1/2} ∧
      ∃ G : P × ℝ → ℝ, ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V ∧
        ∀ w : CappedCylinder (U : Set P), (w.val.1,(w.val.2 : ℝ)) ∈ V →
          G (w.val.1,(w.val.2 : ℝ)) = g w := by
  let e := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
    ⟨bottom (U : Set P) p⟩).symm
  have hsrc (q : P × unitInterval) (hq : q ∈ nativeHalfStrip) : q ∈ e.source := by
    change q ∈ (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
      ⟨bottom (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    apply Or.inl
    change (q.2 : ℝ) < 1
    have h : (q.2 : ℝ) < 1/2 := hq
    linarith
  have hf : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (g ∘ e) nativeHalfStrip :=
    (hg.comp_contMDiffOn e.contMDiffOn).mono hsrc
  obtain ⟨V,hV,hp,hVsub,G,hG,heq⟩ := exists_native_product_boundary_extension (g ∘ e) hf p
  refine ⟨V,hV,hp,hVsub,G,hG,?_⟩
  intro w hw
  have hr := heq ⟨hw,mem_univ _,w.val.2.property.1⟩
  change G (w.val.1,(w.val.2 : ℝ)) =
    g (e (w.val.1,projIcc (0 : ℝ) 1 zero_le_one (w.val.2 : ℝ))) at hr
  have hclip : projIcc (0 : ℝ) 1 zero_le_one (w.val.2 : ℝ) = w.val.2 := by
    exact (projIcc_of_mem zero_le_one w.val.2.property).trans (Subtype.ext rfl)
  rw [hclip] at hr
  have hws : w.val ∈ e.source := by
    change w.val ∈ (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
      ⟨bottom (U : Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact w.property
  have he : e w.val = w := Subtype.ext (e.left_inv hws)
  simpa only [he] using hr

/-- Original U×I embedding into the actual capped W, retaining physical time. -/
def topProductEmbedding (U : Opens P) (q : U × unitInterval) : CappedCylinder (U : Set P) :=
  ⟨(q.1.val,q.2),Or.inr q.1.property⟩

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem topProductEmbedding_smooth (U : Opens P) :
    ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) nativeModel ∞ (topProductEmbedding U) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  exact (contMDiff_subtype_val (U := U)).prodMap contMDiff_id

/-- Top mirror in actual inward depth 1-height, on the original U chart.
The extension is produced and agreement with the entire native top collar
is proved, rather than introducing an unexplained smooth double of W. -/
theorem exists_actual_top_boundary_extension
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (p : U) :
    ∃ V : Set (U × ℝ), IsOpen V ∧ (p,0) ∈ V ∧
      V ⊆ {z : U × ℝ | z.2 < 1/2} ∧
      ∃ G : U × ℝ → ℝ, ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V ∧
        ∀ q : U × unitInterval, (q.1,1-(q.2 : ℝ)) ∈ V →
          G (q.1,1-(q.2 : ℝ)) = g (topProductEmbedding U q) := by
  let R := DifferentialGeometry.Topology.Manifold.unitIntervalReflection
  let f : U × unitInterval → ℝ := fun q => g (topProductEmbedding U (q.1,R q.2))
  have hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f :=
    (hg.comp (topProductEmbedding_smooth U)).comp
      (contMDiff_fst.prodMk (R.contMDiff.comp contMDiff_snd))
  obtain ⟨V,hV,hp,hVsub,G,hG,heq⟩ := exists_native_product_boundary_extension f hf.contMDiffOn p
  refine ⟨V,hV,hp,hVsub,G,hG,?_⟩
  intro q hq
  have ht : 1-(q.2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [q.2.property.1,q.2.property.2]
  have hr := heq ⟨hq,mem_univ _,ht.1⟩
  change G (q.1,1-(q.2 : ℝ)) =
    g (topProductEmbedding U (q.1,R (projIcc (0 : ℝ) 1 zero_le_one (1-(q.2 : ℝ))))) at hr
  have hclip : projIcc (0 : ℝ) 1 zero_le_one (1-(q.2 : ℝ)) = unitInterval.symm q.2 := by
    rw [projIcc_of_mem zero_le_one ht]
    rfl
  rw [hclip] at hr
  have hR : R (unitInterval.symm q.2) = q.2 := unitInterval.symm_symm q.2
  simpa only [hR] using hr

end Poincare4D.ActualRegularMiddleLevelBoundary
