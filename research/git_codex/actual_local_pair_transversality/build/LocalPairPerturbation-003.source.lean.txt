import NativePairDerivativeAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalPairTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The actual radial parameter segment in a jointly smooth patch family
provides the original relative homotopy, including genuine source germs. -/
theorem patch_relative_replacement
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (d : ℂ → X)
    (ρ : ℂ → ℝ) (hρc : HasCompactSupport ρ) (U : Set ℂ) (hsupp : tsupport ρ⊆U)
    (η : ℝ)
    (hjoint : ContMDiffOn (ICoord.prod IPlane) JFour ∞
      (fun q : Ambient × ℂ => e.patchMap d (fun z => e (d z)-ρ z • q.1) q.2)
      (ball 0 η ×ˢ univ)) (v : Ambient) (hv : ‖v‖<η) :
    RelativeReplacement d (e.patchMap d (fun z => e (d z)-ρ z • v)) U := by
  let Ψ : Ambient × ℂ → X := fun q => e.patchMap d (fun z => e (d z)-ρ z • q.1) q.2
  have hmap (q : unitInterval × ℂ) : ((q.1 : ℝ) • v,q.2)∈ball 0 η ×ˢ (univ : Set ℂ) := by
    refine ⟨?_,mem_univ _⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg q.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) q.1.property.2).trans_lt hv
  have hcont : Continuous (fun q : unitInterval × ℂ => Ψ ((q.1 : ℝ) • v,q.2)) :=
    hjoint.continuousOn.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd) hmap
  let H : ContinuousMap (unitInterval × ℂ) X := ⟨_,hcont⟩
  have hβ : Continuous (e.patchMap d (fun z => e (d z)-ρ z • v)) :=
    hjoint.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨by simpa only [mem_ball,dist_zero_right] using hv,mem_univ z⟩)
  have hfixed (w : Ambient) (z : ℂ) (hz : z∉tsupport ρ) :
      e.patchMap d (fun z => e (d z)-ρ z • w) z=d z := by
    apply e.patchMap_eq_self
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,sub_zero]
  refine ⟨hβ,tsupport ρ,hρc,hsupp,?_,H,?_,?_⟩
  · intro z hz
    filter_upwards [isClosed_tsupport ρ |>.isOpen_compl.mem_nhds hz] with w hw
    exact hfixed v w hw
  · intro z
    constructor
    · change e.patchMap d (fun z => e (d z)-ρ z • ((0 : ℝ) • v)) z=d z
      apply e.patchMap_eq_self
      simp only [zero_smul,smul_zero,sub_zero]
    · change e.patchMap d (fun z => e (d z)-ρ z • ((1 : ℝ) • v)) z = _
      simp only [one_smul]
  · intro t z hz
    exact hfixed ((t : ℝ) • v) z (fun h => hz (hsupp h))

/-- Actual local Sard perturbation with support in an arbitrary permitted
neighbourhood of ONLY the left source point of the original coincidence. -/
theorem localPairTransversalityTarget_holds : localPairTransversalityTarget := by
  intro X _ _ _ _ d hd U hU x y hx hne hxy hint
  let e := nativeInteriorChart (d x)
  have hxchart : d x∈e.source := mem_nativeInteriorChart_source (d x) hint
  have hychart : d y∈e.source := hxy ▸ hxchart
  have hopen : IsOpen ((U∩d ⁻¹' e.source)∩{y}ᶜ) :=
    (hU.inter (e.open_source.preimage hd.continuous)).inter isClosed_singleton.isOpen_compl
  have hxopen : x∈(U∩d ⁻¹' e.source)∩{y}ᶜ := ⟨⟨hx,hxchart⟩,hne⟩
  obtain ⟨φ,_,hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) x).mem_iff.mp
    (hopen.mem_nhds hxopen)
  have hsupp : tsupport φ⊆U∩d ⁻¹' e.source := fun z hz => (hφ hz).1
  have hzero : (φ : ℂ → ℝ)=ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (hφ h).2 (mem_singleton y))
  let a := DifferentialGeometry.PartialDiffeomorph.extChartAt (IPlane.prod IPlane) ∞ (x,y)
  have hqa : (x,y)∈a.source := mem_extChartAt_source (x,y)
  have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 (x,y),
      q∈a.source ∧ φ q.1=1 ∧ φ q.2=0 ∧ d q.1∈e.source ∧ d q.2∈e.source := by
    filter_upwards [a.open_source.mem_nhds hqa,
      continuous_fst.continuousAt.eventually φ.eventuallyEq_one,
      continuous_snd.continuousAt.eventually hzero,
      (hd.continuous.comp continuous_fst).continuousAt.eventually (e.open_source.mem_nhds hxchart),
      (hd.continuous.comp continuous_snd).continuousAt.eventually (e.open_source.mem_nhds hychart)]
      with q hq h1 h0 hl hr
    exact ⟨hq,h1,h0,hl,hr⟩
  obtain ⟨V,hVall,hV,hqV⟩ := _root_.eventually_nhds_iff.mp hev
  have hcompact : IsCompact ((univ : Set ℂ)∩tsupport φ) := by
    rw [univ_inter]
    exact φ.hasCompactSupport
  have hsupport : (univ : Set ℂ)∩tsupport φ⊆d ⁻¹' e.source := fun z hz => (hsupp hz.2).2
  have hbound (z : ℂ) : ‖φ z‖≤1 := by
    rw [Real.norm_of_nonneg φ.nonneg]
    exact φ.le_one
  obtain ⟨η,hη,hjoint,_,_,_,_⟩ := e.exists_pos_contMDiffOn_patchMap_bump
    hd.contMDiffOn φ.contMDiff.contMDiffOn hcompact hsupport hbound
  refine ⟨φ,V,η,φ.contMDiff,φ.hasCompactSupport,fun _=>⟨φ.nonneg,φ.le_one⟩,
    hsupp,hV,hqV,fun q hq=>(hVall q hq).2,hη,hjoint,?_⟩
  intro ε hε
  obtain ⟨v,β,hv,hdef,hβ,hfixed,hcoords,htrans⟩ :=
    DifferentialGeometry.Manifold.exists_small_chart_perturbation_transverse_on_pair_region
      e a hd.contMDiffOn φ.contMDiff.contMDiffOn hcompact hsupport hbound hV
      contMDiffOn_fst contMDiffOn_snd
      (fun q hq => ⟨mem_univ _,(hVall q hq).2.2.2.1⟩)
      (fun q hq => ⟨mem_univ _,(hVall q hq).2.2.2.2⟩)
      (fun q hq => (hVall q hq).2.1) (fun q hq => (hVall q hq).2.2.1)
      (lt_min hε hη)
  have hβsmooth : ContMDiff IPlane JFour ∞ β := contMDiffOn_univ.mp hβ
  have hs : NativePairSurjectiveOn β V := by
    intro q hq heq
    exact htrans q ⟨hq,(hVall q hq).1⟩ heq
  refine ⟨v,β,hv,hdef,hβsmooth,?_,?_,hs,native_complementary_of_surjective β hβsmooth V hs⟩
  · rw [hdef]
    exact patch_relative_replacement e d φ φ.hasCompactSupport U
      (fun z hz => (hsupp hz).1) η hjoint v (hv.trans_le (min_le_right _ _))
  · intro z hz
    obtain ⟨hsrc,hco,hsmall⟩ := hcoords z (mem_univ _) hz
    exact ⟨hsrc,hco,hsmall.trans_le (min_le_left _ _)⟩

#print axioms localPairTransversalityTarget_holds
end Poincare4D.ActualLocalPairTransversality
