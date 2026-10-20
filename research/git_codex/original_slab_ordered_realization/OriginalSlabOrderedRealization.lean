import SlabGlobalMorseProperties

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.OriginalSlabOrderedRealization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition CountableBufferedAttachments
open OriginalSmoothBufferTransport OriginalSmoothSphereTubes
open RegularMorseSphereLevels RefinedHandleCollars RegularLevelSmoothTransport
open ActualOrderedSlabCut ActualRegularMiddleLevelBoundary
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {a b:ℝ}

/-- Rebuild a NEW literal countable Morse source and then genuinely refine
its actual families for the internally ordered actual slab function. Every
geometry/flow output belongs to the SAME returned realization. Complete old
physical functions, topological ends and original exhaustion are retained.
No old function-dependent source or desired NEW realization is an input. -/
theorem exists_original_slab_ordered_realization
    (R:OriginalRealization U)
    (hinj:InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (hphysical:∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y)∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (hB:∀x:P,R.bottom_function x∈Icc a b→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x)
    (hT:∀x:U,R.top_function x∈Icc a b→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x)
    (hab:a<b) (ha:-3≤a) :
    ∃ (R':OriginalRealization U) (K:Set (CappedCylinder (U:Set P))) (t:ℝ)
      (hr:RegularAt (g:=R'.function) (f₀:=R'.bottom_function) (f₁:=R'.top_function) t),
      R'.bottom_function=R.bottom_function ∧ R'.top_function=R.top_function ∧
      R'.bottom_retraction=R.bottom_retraction ∧ R'.top_retraction=R.top_retraction ∧
      R'.bottom_deformation.toHomotopy.toContinuousMap=R.bottom_deformation.toHomotopy.toContinuousMap ∧
      R'.top_deformation.toHomotopy.toContinuousMap=R.top_deformation.toHomotopy.toContinuousMap ∧
      R'.original_exhaustion=R.original_exhaustion ∧
      IsCompact K ∧ K⊆R.function ⁻¹' Ioo a b ∧
      (∀x∈K,nativeModel.IsInteriorPoint x) ∧ EqOn R'.function R.function Kᶜ ∧
      ModifiedWithin R.function a b R'.function ∧
      (∀x,IsCriticalPointAt nativeModel R'.function x↔IsCriticalPointAt nativeModel R.function x) ∧
      (∀x,IsCriticalPointAt nativeModel R.function x→
        morseIndex nativeModel R'.function x=morseIndex nativeModel R.function x) ∧
      InjOn R'.function {x|IsCriticalPointAt nativeModel R'.function x} ∧
      (∀x,IsCriticalPointAt nativeModel R'.function x→
        (∀y:P,R'.bottom_function y=R'.function x→
          ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R'.bottom_function y)∧
        (∀y:U,R'.top_function y=R'.function x→
          ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R'.top_function y)) ∧
      isSelfIndexing nativeModel R'.function a b ∧
      R'.data.neighborhood=R.data.neighborhood ∧
      R'.data.bottom_neighborhood=R.data.bottom_neighborhood\K ∧
      R'.data.top_neighborhood=R.data.top_neighborhood\K ∧ t∈Ioo a b ∧
      (∀x,R'.function x∈Ioo a b→IsCriticalPointAt nativeModel R'.function x→
        morseIndex nativeModel R'.function x≤2→R'.function x<t) ∧
      (∀x,R'.function x∈Ioo a b→IsCriticalPointAt nativeModel R'.function x→
        3≤morseIndex nativeModel R'.function x→t<R'.function x) ∧
      HasOriginalStageFrames R' ∧
      (∀n,Nonempty (SmoothTransportFamily U R'.function R'.data.smooth
        (R'.inputs.level n) (R'.inputs.buffer n) (originalBufferBand R' n))) ∧
      (let _:=regularCutChartedSpace R'.data hr
       CompactSpace (FullLevel U R'.function t) ∧
       IsManifold (𝓡∂ 4) ∞ (FullLevel U R'.function t) ∧
       ContMDiff (𝓡∂ 4) nativeModel ∞
         (Subtype.val:FullLevel U R'.function t→CappedCylinder (U:Set P)) ∧
       ∀w:FullLevel U R'.function t,(𝓡∂ 4).IsBoundaryPoint w↔
         w.val∈range (bottom (U:Set P))∪range (top (U:Set P))) ∧
      (∀p q:CappedCylinder (U:Set P),R.function p∈Ioo a b→R.function q∈Ioo a b→
        IsCriticalPointAt nativeModel R.function p→IsCriticalPointAt nativeModel R.function q→
        morseIndex nativeModel R.function p≤2→3≤morseIndex nativeModel R.function q→
        Joined p q→Nonempty (FullLevel U R'.function t)) := by
  have hbandinj:InjOn R.function
      {x|R.function x∈Ioo a b∧IsCriticalPointAt nativeModel R.function x} :=
    fun _ hx _ hy hxy=>hinj hx.2 hy.2 hxy
  obtain ⟨g',D',K,t,hr,hK,hband,hInt,heq,hmod,hcrit,hidx,hsorted,
      hinj',hN,hBN,hTN,ht,hlow,hhigh,hgeom,hresident⟩ :=
    exists_original_ordered_slab_smooth_cut R.data hbandinj hB hT hab
  have hbound:∀x,-3<g' x:=
    modifiedWithin_normalized_lower_bound hmod R.function_bounded_below ha
  have hglobalinj:InjOn g' {x|IsCriticalPointAt nativeModel g' x}:=
    modifiedWithin_global_native_injective hmod hcrit hinj hinj'
  have hnewphysical:=modifiedWithin_native_values_physical_regular hmod hcrit hphysical hB hT
  have hbottom:∀x:P,g' (bottom (U:Set P) x)=R.bottom_function x:=
    congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D')
  have htop:∀x:U,g' (top (U:Set P) x)=R.top_function x:=
    congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D')
  obtain ⟨A,hAN,Q,hQ,hKQ,hctrl,E,hE,hpoint,hends,hclosed⟩ :=
    exists_actual_countable_decomposition_from_original_morse_data D' hbottom htop
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap
      R.original_exhaustion R.original_control
  let Rbase:OriginalRealization U := {R with
    function:=g'
    data:=D'
    function_bounded_below:=hbound
    bottom_baseline:=hbottom
    top_baseline:=htop
    inputs:=A
    neighborhood_eq:=hAN
    exhaustion:=Q
    exhaustion_eq:=hQ
    original_exhaustion_inside:=hKQ
    control:=hctrl
    realization:=E
    realization_eq:=hE
    point:=hpoint
    ends:=hends
    closed_stages:=hclosed}
  let R':=refinedOriginalRealization Rbase
  refine ⟨R',K,t,hr,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hK,hband,hInt,heq,hmod,hcrit,hidx,
    hglobalinj,hnewphysical,hsorted,hN,hBN,hTN,ht,hlow,hhigh,?_,?_,hgeom,hresident⟩
  · intro n
    exact ⟨actual_stage_separation R' n,fun q=>
      ⟨refined_original_actual_framed_tubes Rbase n q,
        actual_refined_realization_has_handle_collars Rbase n q⟩⟩
  · exact fun n=>⟨originalBufferTransport R' n⟩

end Poincare4D.OriginalSlabOrderedRealization
