import HandleMetricQuotient
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}

def chartRangeEquiv : Annular ≃ ↥annularImage := Equiv.ofBijective
  (fun X => ⟨chart X,by rw [← chart_range]; exact mem_range_self X⟩)
  ⟨fun X Y h => chart_injective (congrArg Subtype.val h),by
    intro y
    have hy : (y : Handle) ∈ range chart := by rw [chart_range]; exact y.2
    obtain ⟨X,hX⟩ := hy
    exact ⟨X,Subtype.ext hX⟩⟩

def chartRangeHomeo : Annular ≃ₜ ↥annularImage := chartRangeEquiv.toHomeomorphOfContinuousOpen
  (continuous_chart.subtype_mk _) (isOpenMap_chart.subtype_mk _)

theorem chartRangeHomeo_val (X : Annular) : (chartRangeHomeo X : Handle) = chart X := rfl

theorem ambient_annular_saturated (hA : AdmissibleDesign P θ)
    {Z : Type} [TopologicalSpace Z] {qa : Ambient → Z} (hqa : IsAmbientMinusQuotient P θ qa) :
    qa ⁻¹' (qa '' annularDomain) = annularDomain := by
  ext Y
  constructor
  · rintro ⟨X,hX,hXY⟩
    exact annular_rel_invariant hA ((hqa.2 X Y).1 hXY) hX
  · intro hY; exact ⟨Y,hY,rfl⟩

theorem collar_saturated (hA : AdmissibleDesign P θ)
    {Y : Type} [TopologicalSpace Y] {q : Handle → Y} (hq : IsHandleAlphaQuotient P θ q) :
    q ⁻¹' (q '' collarRegion) = collarRegion := by
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    have heq : x = y := collar_singleton_of_support P θ
      (fun _ _ h hn => admissible_support hA h hn) hx ((hq.2 x y).1 he)
    exact heq ▸ hx
  · intro hy; exact ⟨y,hy,rfl⟩

theorem collar_restriction_injective (hA : AdmissibleDesign P θ)
    {Y : Type} [TopologicalSpace Y] {q : Handle → Y} (hq : IsHandleAlphaQuotient P θ q) :
    Function.Injective (imageRestriction q collarRegion) := by
  intro x y he
  apply Subtype.ext
  exact collar_singleton_of_support P θ (fun _ _ h hn => admissible_support hA h hn) x.2
    ((hq.2 x y).1 (congrArg Subtype.val he))

theorem central_fibre {Y : Type} [TopologicalSpace Y] {q : Handle → Y}
    (hq : IsHandleAlphaQuotient P θ q) : ∃ y₀ : Y, q ⁻¹' {y₀} = typeIII := by
  obtain ⟨x,hx⟩ := typeIII_nonempty
  refine ⟨q x,?_⟩
  ext y
  change q y = q x ↔ y ∈ typeIII
  rw [eq_comm,hq.2]
  change y ∈ handleAlphaElement P θ x ↔ y ∈ typeIII
  rw [typeIII_exact_element P θ hx]

theorem annular_quotient_diagram (hA : AdmissibleDesign P θ)
    {Y : Type} [TopologicalSpace Y] {q : Handle → Y} (hq : IsHandleAlphaQuotient P θ q)
    {Z : Type} [TopologicalSpace Z] (qa : Ambient → Z) (hqa : IsAmbientMinusQuotient P θ qa) :
    ∃ h : ↥(qa '' annularDomain) ≃ₜ ↥(q '' annularImage),
      ∀ X : Annular, ((h (imageRestriction qa annularDomain X) : ↥(q '' annularImage)) : Y) = q (chart X) := by
  have hsa := ambient_annular_saturated hA hqa
  have hsq := annularImage_saturated P θ hq
  let g : Annular → ↥(q '' annularImage) := imageRestriction q annularImage ∘ chartRangeHomeo
  have hg : IsQuotientMap g :=
    (quotient_imageRestriction q annularImage hq.1 annularImage_open hsq).comp chartRangeHomeo.isQuotientMap
  have ha : IsQuotientMap (imageRestriction qa annularDomain) :=
    quotient_imageRestriction qa annularDomain hqa.1 isOpen_annularDomain hsa
  obtain ⟨h,hh⟩ := quotient_comparison (imageRestriction qa annularDomain) g ha hg (by
    intro X Y
    rw [Subtype.ext_iff,Subtype.ext_iff]
    change qa X = qa Y ↔ q (chart X) = q (chart Y)
    rw [hqa.2,hq.2,annular_relation_exact P θ])
  refine ⟨h,fun X => ?_⟩
  exact congrArg Subtype.val (hh X)

end Poincare4D.IdealHandleModel
