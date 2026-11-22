import B2SOriginalMixedRank

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

private theorem injective_prod_on_spanning_kernels {E A G : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (L : E →ₗ[ℝ] A) (R : E →ₗ[ℝ] G)
    (hL : Surjective L) (hR : Surjective R)
    (hspan : L.ker ⊔ R.ker = ⊤) (hdim : Module.finrank ℝ E = Module.finrank ℝ (A × G)) :
    Injective (L.prod R) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr ?_
  rintro ⟨a,b⟩
  obtain ⟨x,hxa⟩ := hL a
  obtain ⟨y,hyb⟩ := hR b
  have hx : x ∈ L.ker ⊔ R.ker := hspan.symm ▸ Submodule.mem_top
  have hy : y ∈ L.ker ⊔ R.ker := hspan.symm ▸ Submodule.mem_top
  obtain ⟨xl,hxl,xr,hxr,heqx⟩ := Submodule.mem_sup.mp hx
  obtain ⟨yl,hyl,yr,hyr,heqy⟩ := Submodule.mem_sup.mp hy
  change L xl = 0 at hxl
  change L yl = 0 at hyl
  change R xr = 0 at hxr
  change R yr = 0 at hyr
  have h1 : L xr = a := by rw [← heqx, map_add, hxl, zero_add] at hxa; exact hxa
  have h2 : R yl = b := by rw [← heqy, map_add, hyr, add_zero] at hyb; exact hyb
  exact ⟨xr + yl, Prod.ext (by simp [h1,hyl]) (by simp [hxr,h2])⟩

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

omit [T2Space P] in
theorem oldHeightKernel_finrank {x : W U} (hx : x ∈ B.domain) :
    Module.finrank ℝ (oldHeightKernel S x) = 4 := by
  let Df : TangentSpace fiveModel x →ₗ[ℝ] ℝ := (mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x).toLinearMap
  have hv : Df (C.strip.V x) = -1 := B.unit_rate hx
  have hsurj : Surjective Df := by
    intro a
    refine ⟨(-a) • C.strip.V x, ?_⟩
    rw [map_smul, hv]
    simp
  have h := Df.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
  have ht : Module.finrank ℝ (TangentSpace fiveModel x) = 5 := by
    change Module.finrank ℝ (Fin 5 → ℝ) = 5
    simp
  rw [ht] at h
  change Module.finrank ℝ Df.ker = 4
  omega

omit [T2Space P] in
theorem mixed_target_finrank (C : NativePair S) : Module.finrank ℝ (LowerMixed C × UpperMixed C) = 4 := by
  have ha := C.adjacent
  have hp := lowerChart_index C
  have hq := upperNativeChart_index C
  have hq5 := (upperNativeChart C).hk
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  omega

/-- The downstream transverse input is exactly spanning by the two
one-block kernels on the old level. Each component is supplied by its
own chart inverse, and the two target dimensions sum to four. -/
theorem mixed_injective_of_kernel_span {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)
    (hspan : ∀ v ∈ oldHeightKernel S x, ∃ l ∈ oldHeightKernel S x, ∃ r ∈ oldHeightKernel S x,
      (mixedDifferential B x l).1 = 0 ∧ (mixedDifferential B x r).2 = 0 ∧ l + r = v) :
    InjOn (mixedDifferential B x) (oldHeightKernel S x) := by
  let K := oldHeightKernel S x
  let Dm := (mixedDifferential B x).toLinearMap.comp K.subtype
  let L := (LinearMap.fst ℝ (LowerMixed C) (UpperMixed C)).comp Dm
  let R := (LinearMap.snd ℝ (LowerMixed C) (UpperMixed C)).comp Dm
  have hL : Surjective L := by
    intro a
    obtain ⟨v,hv,he⟩ := (B.mixed_blocks_surj_on_oldHeightKernel hx hγ).1 a
    exact ⟨⟨v,hv⟩,he⟩
  have hR : Surjective R := by
    intro b
    obtain ⟨v,hv,he⟩ := (B.mixed_blocks_surj_on_oldHeightKernel hx hγ).2 b
    exact ⟨⟨v,hv⟩,he⟩
  have hS : L.ker ⊔ R.ker = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨l,hl,r,hr,h1,h2,he⟩ := hspan v v.2
    exact Submodule.mem_sup.mpr ⟨⟨l,hl⟩,h1,⟨r,hr⟩,h2,Subtype.ext he⟩
  have hd : Module.finrank ℝ K = Module.finrank ℝ (LowerMixed C × UpperMixed C) :=
    (B.oldHeightKernel_finrank hx).trans (mixed_target_finrank C).symm
  have hi := injective_prod_on_spanning_kernels L R hL hR hS hd
  intro v hv w hw he
  have hvw : (⟨v,hv⟩ : K) = ⟨w,hw⟩ := hi (Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  exact congrArg Subtype.val hvw

theorem mixed_injective_of_transported_kernel_span {x : W U} (hx : x ∈ B.domain)
    (hγ : x ∈ range X.gamma)
    (hspan : ∀ v ∈ oldHeightKernel S x, ∃ l ∈ oldHeightKernel S x, ∃ r ∈ oldHeightKernel S x,
      (transportedMixedDifferential B x l).1 = 0 ∧
        (transportedMixedDifferential B x r).2 = 0 ∧ l + r = v) :
    InjOn (mixedDifferential B x) (oldHeightKernel S x) := by
  apply B.mixed_injective_of_kernel_span hx hγ
  intro v hv
  obtain ⟨l,hl,r,hr,h1,h2,he⟩ := hspan v hv
  refine ⟨l,hl,r,hr,?_,?_,he⟩
  · rw [B.mixed_deriv_on_oldHeightKernel hx hγ l hl]
    change lowerMixedScale B x • (transportedMixedDifferential B x l).1 = 0
    rw [h1, smul_zero]
  · rw [B.mixed_deriv_on_oldHeightKernel hx hγ r hr]
    change upperMixedScale B x • (transportedMixedDifferential B x r).2 = 0
    rw [h2, smul_zero]

end OriginalCommonRegularTube

end Poincare4D.B2S
