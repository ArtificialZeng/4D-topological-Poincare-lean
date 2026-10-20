import OrderedCutResident

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOrderedSlabCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ} {a b t:ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem regular_cut_bottom_restriction (D:OriginalMorseData U g f₀ f₁)
    (hr:RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t) :
    ∀p:P,g (bottom (U:Set P) p)=t→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x:P=>g (bottom (U:Set P) x)) p := by
  have heq:=ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D
  intro p hp
  have hp':f₀ p=t:=(congrFun heq p).symm.trans hp
  rw [heq]
  exact hr.2.1 p hp' 

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem regular_cut_top_restriction (D:OriginalMorseData U g f₀ f₁)
    (hr:RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t) :
    ∀p:U,g (top (U:Set P) p)=t→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x:U=>g (top (U:Set P) x)) p := by
  have heq:=ActualIsolatedCriticalValueGap.original_top_restriction_eq D
  intro p hp
  have hp':f₁ p=t:=(congrFun heq p).symm.trans hp
  rw [heq]
  exact hr.2.2 p hp' 

/-- Existing actual canonical EH4 atlas, on the literal NEW original level.
All three stratum conditions are supplied by proved RegularAt and complete
original end identities, never assumed desired chart/framing data. -/
@[reducible] def regularCutChartedSpace (D:OriginalMorseData U g f₀ f₁)
    (hr:RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t) :
    ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g t) :=
  actualFullLevelSmoothChartedSpace U g D.smooth t
    (fun w _=>hr.1 w.val w.property)
    (regular_cut_bottom_restriction D hr) (regular_cut_top_restriction D hr)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem actual_cut_compactSpace (D:OriginalMorseData U g f₀ f₁) (t:ℝ) :
    CompactSpace (FullLevel U g t) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact (g ⁻¹' {t})
  exact D.proper.isCompact_preimage isCompact_singleton

omit [T2Space P] in
/-- Genuine compact smooth four-manifold WITH boundary and its native
inclusion. Boundary is exactly the ORIGINAL physical ends at this level. -/
theorem regular_cut_level_geometry (D:OriginalMorseData U g f₀ f₁)
    (hr:RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t) :
    let _:=regularCutChartedSpace D hr
    CompactSpace (FullLevel U g t) ∧ IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) ∧
      ContMDiff (𝓡∂ 4) nativeModel ∞
        (Subtype.val:FullLevel U g t→CappedCylinder (U:Set P)) ∧
      ∀w:FullLevel U g t,(𝓡∂ 4).IsBoundaryPoint w↔
        w.val∈range (bottom (U:Set P))∪range (top (U:Set P)) := by
  exact ⟨actual_cut_compactSpace D t,
    actualFullLevel_isManifold U g D.smooth t
      (fun w _=>hr.1 w.val w.property)
      (regular_cut_bottom_restriction D hr) (regular_cut_top_restriction D hr),
    actualFullLevel_native_inclusion_smooth U g D.smooth t
      (fun w _=>hr.1 w.val w.property)
      (regular_cut_bottom_restriction D hr) (regular_cut_top_restriction D hr),
    actualFullLevel_boundary_iff U g D.smooth t
      (fun w _=>hr.1 w.val w.property)
      (regular_cut_bottom_restriction D hr) (regular_cut_top_restriction D hr)⟩

/-- Final actual original-data cut supplier including the canonical compact
smooth WITH-BOUNDARY level geometry. Inhabitation is intentionally separate. -/
theorem exists_original_ordered_slab_smooth_cut
    (D₀:OriginalMorseData U g f₀ f₁)
    (hinj:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt nativeModel g x})
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (hab:a<b) :
    ∃ (g':CappedCylinder (U:Set P)→ℝ) (D':OriginalMorseData U g' f₀ f₁)
      (K:Set (CappedCylinder (U:Set P))) (t:ℝ)
      (hr:RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) t),
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀x∈K,nativeModel.IsInteriorPoint x) ∧
      EqOn g' g Kᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      isSelfIndexing nativeModel g' a b ∧
      InjOn g' {x|g' x∈Ioo a b∧IsCriticalPointAt nativeModel g' x} ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D'.top_neighborhood=D₀.top_neighborhood\K ∧ t∈Ioo a b ∧
      (∀x,g' x∈Ioo a b→IsCriticalPointAt nativeModel g' x→morseIndex nativeModel g' x≤2→g' x<t) ∧
      (∀x,g' x∈Ioo a b→IsCriticalPointAt nativeModel g' x→3≤morseIndex nativeModel g' x→t<g' x) ∧
      (let _:=regularCutChartedSpace D' hr
       CompactSpace (FullLevel U g' t) ∧ IsManifold (𝓡∂ 4) ∞ (FullLevel U g' t) ∧
       ContMDiff (𝓡∂ 4) nativeModel ∞
         (Subtype.val:FullLevel U g' t→CappedCylinder (U:Set P)) ∧
       ∀w:FullLevel U g' t,(𝓡∂ 4).IsBoundaryPoint w↔
         w.val∈range (bottom (U:Set P))∪range (top (U:Set P))) ∧
      (∀p q:CappedCylinder (U:Set P),g p∈Ioo a b→g q∈Ioo a b→
        IsCriticalPointAt nativeModel g p→IsCriticalPointAt nativeModel g q→
        morseIndex nativeModel g p≤2→3≤morseIndex nativeModel g q→
        Joined p q→Nonempty (FullLevel U g' t)) := by
  obtain ⟨g',D',K,t,hK,hband,hInt,heq,hmod,hcrit,hidx,hsorted,hinj',hN,hBN,hTN,ht,hlow,hhigh,hr⟩ :=
    exists_original_ordered_slab_cut D₀ hinj hB hT hab
  exact ⟨g',D',K,t,hr,hK,hband,hInt,heq,hmod,hcrit,hidx,hsorted,hinj',hN,hBN,hTN,
    ht,hlow,hhigh,regular_cut_level_geometry D' hr,
    fun _ _ hp hq hcp hcq hpi hqi hjoined=>
      ordered_cut_resident_of_original_critical_brackets D' hmod hcrit hidx hlow hhigh
        hp hq hcp hcq hpi hqi hjoined⟩

end Poincare4D.ActualOrderedSlabCut
