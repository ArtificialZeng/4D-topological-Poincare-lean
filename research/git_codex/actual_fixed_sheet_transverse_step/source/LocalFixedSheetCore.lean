import LocalFixedSheetTarget
import MixedDerivativeAlgebra
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Actual original-coincidence producer. The sphere g is never changed. -/
theorem localFixedSheetTarget_holds : localFixedSheetTarget := by
  intro X _ _ _ _ d g hd hg U hU x y hx hxy hint
  let e:=nativeInteriorChart (d x)
  have hxchart : d x∈e.source := mem_nativeInteriorChart_source (d x) hint
  have hychart : g y∈e.source := hxy ▸ hxchart
  have hopen : IsOpen (U∩d ⁻¹' e.source) := hU.inter (e.open_source.preimage hd.continuous)
  obtain ⟨φ,_,hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) x).mem_iff.mp
    (hopen.mem_nhds ⟨hx,hxchart⟩)
  let a:=DifferentialGeometry.PartialDiffeomorph.extChartAt MixedModel ∞ (x,y)
  have hqa : (x,y)∈a.source := mem_extChartAt_source (x,y)
  have hev : ∀ᶠ q : MixedSpace in 𝓝 (x,y),
      q∈a.source ∧ φ q.1=1 ∧ d q.1∈e.source ∧ g q.2∈e.source := by
    filter_upwards [a.open_source.mem_nhds hqa,
      continuous_fst.continuousAt.eventually φ.eventuallyEq_one,
      (hd.continuous.comp continuous_fst).continuousAt.eventually (e.open_source.mem_nhds hxchart),
      (hg.continuous.comp continuous_snd).continuousAt.eventually (e.open_source.mem_nhds hychart)]
      with q hq h1 hl hr
    exact ⟨hq,h1,hl,hr⟩
  obtain ⟨V,hVall,hV,hqV⟩ := _root_.eventually_nhds_iff.mp hev
  have hcompact : IsCompact ((univ : Set ℂ)∩tsupport φ) := by
    rw [univ_inter]
    exact φ.hasCompactSupport
  have hsupp : (univ : Set ℂ)∩tsupport φ⊆d ⁻¹' e.source := fun z hz=>(hφ hz.2).2
  have hbound (z : ℂ) : ‖φ z‖≤1 := by
    rw [Real.norm_of_nonneg φ.nonneg]
    exact φ.le_one
  obtain ⟨η,hη,hjoint,_,_,_,_⟩ := e.exists_pos_contMDiffOn_patchMap_bump
    hd.contMDiffOn φ.contMDiff.contMDiffOn hcompact hsupp hbound
  refine ⟨φ,V,η,φ.contMDiff,φ.hasCompactSupport,fun _=>⟨φ.nonneg,φ.le_one⟩,
    hφ,hV,hqV,fun q hq=>(hVall q hq).2,hη,hjoint,?_⟩
  intro ε hε
  obtain ⟨v,β,hv,hdef,hβ,hfixed,hcoords,htrans⟩ :=
    fixedSheetPatchTarget_holds X e a d g hd hg φ φ.contMDiff φ.hasCompactSupport
      (fun z hz=>(hφ hz).2) hbound V hV
      (fun q hq=>(hVall q hq).2.2) (fun q hq=>(hVall q hq).2.1)
      (min ε η) (lt_min hε hη)
  have hs : NativeMixedSurjectiveOn β g V := fun q hq heq=>
    htrans q ⟨hq,(hVall q hq).1⟩ heq
  refine ⟨v,β,hv,hdef,hβ,?_,?_,hs,native_mixed_complementary β g hβ hg V hs⟩
  · rw [hdef]
    exact ActualLocalPairTransversality.patch_relative_replacement e d φ φ.hasCompactSupport U
      (fun z hz=>(hφ hz).1) η hjoint v (hv.trans_le (min_le_right _ _))
  · intro z hz
    obtain ⟨hsrc,hco,hsmall⟩:=hcoords z hz
    exact ⟨hsrc,hco,hsmall.trans_le (min_le_left _ _)⟩
#print axioms localFixedSheetTarget_holds
end Poincare4D.ActualFixedSheetTransverseStep
