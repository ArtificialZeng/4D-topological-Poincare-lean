import LocalNormalCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalTransition

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Projection to the original source point is continuous by quotient descent. -/
theorem normal_proj_continuous (d : ℂ → X) (S : Set ℂ) :
    Continuous (π ℂ (NormalFiber d S)) :=
  (nativeQuotient_isQuotientMap d S).continuous_iff.mpr
    (Pullback.continuous_proj (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) (fun z : S => d z))

/-- Descent is performed on the relatively open patch of the CANONICAL quotient.
This is not a chosen product topology on the normal total space. -/
theorem normalPretrivialization_continuous {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    ContinuousOn (normalPretrivialization hd C S) (normalPretrivialization hd C S).source := by
  let e := normalPretrivialization hd C S
  have hq : IsOpenQuotientMap (nativeQuotient d S) :=
    ⟨nativeQuotient_surjective d S,nativeQuotient_continuous d S,nativeQuotient_open d hd S⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (hq.restrictPreimage e.source).isQuotientMap.continuous_iff.mpr
  let T := nativeQuotient d S ⁻¹' e.source
  have hb : Continuous (fun p : T => p.val.proj) :=
    (Pullback.continuous_proj (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour)
      (fun z : S => d z)).comp continuous_subtype_val
  have hv : Continuous (fun p : T => tangentMap JFour ICoord C.chart
      (Pullback.lift (fun z : S => d z) p.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hz : (p.val.proj : ℂ)-x ∈ ball 0 C.radius := p.property
    have hs := C.chart.contMDiffOn.contMDiffAt
      (C.chart.open_source.mem_nhds (patch_source C hz))
    exact (hs.continuousAt_tangentMap (by simp)).comp_of_eq
      ((Pullback.continuous_lift (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour)
        (fun z : S => d z)).comp continuous_subtype_val).continuousAt rfl
  have hh := hb.prodMk (((tangentBundleModelSpaceHomeomorph ICoord).continuous.comp hv).snd.snd)
  apply hh.congr
  intro p
  have hz : (p.val.proj : ℂ)-x ∈ ball 0 C.radius := p.property
  change (p.val.proj,(mfderiv JFour ICoord C.chart (d p.val.proj) p.val.2).2)=
    (p.val.proj,if h : (p.val.proj : ℂ)-x ∈ ball 0 C.radius then
      patchCoordinates hd C p.val.proj h (Submodule.Quotient.mk p.val.2) else 0)
  rw [dite_eq_left hz]
  rfl

/-- The inverse coordinate map is represented by actual inverse-chart tangent vectors. -/
def patchNormalLift {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x) (S : Set ℂ)
    (p : normalPatch C S ×ˢ (univ : Set ℂ)) : NativePullback d S :=
  ⟨p.val.1,patchSplitting C p.val.1 p.property.1 (0,p.val.2)⟩

theorem patchNormalLift_continuous {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    Continuous (patchNormalLift C S) := by
  let T := normalPatch C S ×ˢ (univ : Set ℂ)
  have hb : Continuous (fun p : T => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hc : Continuous (fun p : T => C.chart (d p.val.1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (C.chart.contMDiffOn.contMDiffAt
      (C.chart.open_source.mem_nhds (patch_source C p.property.1))).continuousAt.comp_of_eq
        (hd.continuous.comp (continuous_subtype_val.comp hb)).continuousAt rfl
  let σ : T → TangentBundle ICoord Ambient :=
    fun p => ⟨C.chart (d p.val.1),(0,p.val.2)⟩
  have hσ : Continuous σ := by
    convert! (tangentBundleModelSpaceHomeomorph ICoord).symm.continuous.comp
      (hc.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))) using 1
  have hmap : Continuous (fun p : T => tangentMap ICoord JFour C.chart.symm (σ p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs := C.chart.symm.contMDiffOn.contMDiffAt
      (C.chart.open_target.mem_nhds (C.chart.map_source (patch_source C p.property.1)))
    exact (hs.continuousAt_tangentMap (by simp)).comp_of_eq hσ.continuousAt rfl
  apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
    (TangentSpace JFour) (fun z : S => d z)).continuous_iff.mpr
  refine hb.prodMk (hmap.congr ?_)
  intro p
  apply TotalSpace.ext (C.chart.left_inv (patch_source C p.property.1))
  rfl

theorem normalPretrivialization_symm_continuous {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    ContinuousOn (normalPretrivialization hd C S).toPartialEquiv.symm
      (normalPretrivialization hd C S).target := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h := (nativeQuotient_continuous d S).comp (patchNormalLift_continuous hd C S)
  apply h.congr
  intro p
  change (⟨p.val.1,Submodule.Quotient.mk (patchSplitting C p.val.1 p.property.1 (0,p.val.2))⟩ :
      NormalTotal d S) = ⟨p.val.1,if hz : (p.val.1 : ℂ)-x ∈ ball 0 C.radius then
      (patchCoordinates hd C p.val.1 hz).symm p.val.2 else 0⟩
  have hz : (p.val.1 : ℂ)-x ∈ ball 0 C.radius := p.property.1
  rw [dite_eq_left hz]
  congr 1
  exact (quotientCoordinates_symm
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d p.val.1)
    (patchSplitting C p.val.1 hz) (patchSplitting_tangent hd C p.val.1 hz) p.val.2).symm

/-- Local quotient trivialization in the topology fixed before the proof. -/
def normalTrivialization {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    Trivialization ℂ (π ℂ (NormalFiber d S)) where
  toPartialEquiv := (normalPretrivialization hd C S).toPartialEquiv
  open_source := (normalPatch_open C S).preimage (normal_proj_continuous d S)
  open_target := (normalPretrivialization hd C S).open_target
  continuousOn_toFun := normalPretrivialization_continuous hd C S
  continuousOn_invFun := normalPretrivialization_symm_continuous hd C S
  baseSet := normalPatch C S
  open_baseSet := normalPatch_open C S
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance normalTrivialization_linear {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ) :
    (normalTrivialization hd C S).IsLinear ℝ :=
  ⟨(normalPretrivialization_linear hd C S).linear⟩

/-- The topology induced on each fibre really is its original quotient topology. -/
theorem normalMk_continuous (d : ℂ → X) (S : Set ℂ) (z : S) :
    Continuous (@TotalSpace.mk S ℂ (NormalFiber d S) z) := by
  apply (mfderiv IPlane JFour d z).range.isQuotientMap_mkQ.continuous_iff.mpr
  exact (nativeQuotient_continuous d S).comp
    (Pullback.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour))

theorem normalMk_isInducing {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (S : Set ℂ)
    (z : S) (hz : (z : ℂ)-x ∈ ball 0 C.radius) :
    IsInducing (@TotalSpace.mk S ℂ (NormalFiber d S) z) := by
  let e := normalTrivialization hd C S
  have hm : ∀ q : NormalFiber d S z, (⟨z,q⟩ : NormalTotal d S) ∈ e.source := fun _ => hz
  have hi : IsInducing (e ∘ @TotalSpace.mk S ℂ (NormalFiber d S) z) := by
    have h := (isInducing_const_prod (x := z)).2
      (patchCoordinates hd C z hz).toHomeomorph.isInducing
    convert h using 1
    funext q
    change (z,if h : (z : ℂ)-x ∈ ball 0 C.radius then patchCoordinates hd C z h q else 0)=_
    rw [dite_eq_left hz]
    rfl
  rw [← domRestrict_comp_codRestrict hm] at hi
  apply IsInducing.of_codRestrict hm
  exact hi.of_comp ((normalMk_continuous d S z).codRestrict hm)
    (continuousOn_iff_continuous_domRestrict.mp e.continuousOn)

/-- Operator-topology continuity follows from the actual jointly continuous chart maps.
Finite dimensionality is used only to pass from continuous columns to operator continuity. -/
theorem linear_coordChange_continuous
    (d : ℂ → X) (S : Set ℂ)
    (e f : Trivialization ℂ (π ℂ (NormalFiber d S))) [e.IsLinear ℝ] [f.IsLinear ℝ] :
    ContinuousOn (fun z => (e.coordChangeL ℝ f z : ℂ →L[ℝ] ℂ)) (e.baseSet ∩ f.baseSet) := by
  apply continuousOn_clm_apply.mpr
  intro a
  have hi : ContinuousOn (fun z : S => e.toOpenPartialHomeomorph.symm (z,a)) e.baseSet :=
    e.continuousOn_invFun.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz => e.mem_target.mpr hz)
  have hh : ContinuousOn (fun z : S => f (e.toOpenPartialHomeomorph.symm (z,a)))
      (e.baseSet ∩ f.baseSet) :=
    f.continuousOn.comp (hi.mono inter_subset_left) (by
      intro z hz
      apply f.mem_source.mpr
      change (e.toOpenPartialHomeomorph.symm (z,a)).proj ∈ f.baseSet
      rw [e.proj_symm_apply' hz.1]
      exact hz.2)
  apply hh.snd.congr
  intro z hz
  exact (e.coordChangeL_apply f hz a).trans
    (congrArg (fun v : NormalTotal d S => (f v).2) (e.mk_symm hz.1 a))

end Poincare4D.ActualNormalQuotientBundle
