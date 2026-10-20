import CompactNormalReadingCore

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CurveAvoidingParallelBelt
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality
variable {X Y:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace Y] [ChartedSpace ℝ Y]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r:ℝ} (O:Opens X)
  (T:NormalSphereProduct r≃ₘ⟮NormalProductModel,𝓡∂ 4⟯O)
  (f:Y→X) (hf:ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ f)

/-- Actual original curve's preimage of the original whole tube. -/
def curveNormalDomain:Opens Y:=⟨f ⁻¹' O,O.isOpen.preimage hf.continuous⟩

/-- Original curve valued in the same original tube, with no replacement. -/
def curveNormalLift (v:curveNormalDomain O f hf):O:=⟨f v.val,v.property⟩

/-- Original TWO-dimensional normal coordinate read on the real curve. -/
def curveNormalReading (v:curveNormalDomain O f hf):E2:=
  (T.symm (curveNormalLift O f hf v)).1.val

theorem curveNormalLift_smooth:
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (curveNormalLift O f hf) := by
  apply (ContMDiff.subtypeVal_comp_iff O (curveNormalLift O f hf)).mp
  exact hf.comp (contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (U:=curveNormalDomain O f hf))

theorem curveNormalReading_smooth:
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ (curveNormalReading O T f hf) := by
  have h:=T.symm.contMDiff.comp (curveNormalLift_smooth O f hf)
  exact (normalBall_val_smooth r).comp (contMDiff_fst.comp h)

/-- Literal compact normal core on the ACTUAL open curve domain. -/
def curveNormalReadingCore (δ:ℝ):Set (curveNormalDomain O f hf):=
  {v|‖curveNormalReading O T f hf v‖≤δ}

theorem curveNormalReadingCore_image (δ:ℝ):
    (Subtype.val:curveNormalDomain O f hf→Y) '' curveNormalReadingCore O T f hf δ=
      f ⁻¹' (wholeTube O T '' normalClosedProduct (r:=r) δ) := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨T.symm (curveNormalLift O f hf w),hw,?_⟩
    exact congrArg Subtype.val (T.apply_symm_apply (curveNormalLift O f hf w))
  · rintro ⟨w,hw,heq⟩
    have hv:f v∈O:=heq ▸ (T w).property
    let v':curveNormalDomain O f hf:=⟨v,hv⟩
    have hl:curveNormalLift O f hf v'=T w:=Subtype.ext heq.symm
    refine ⟨v',?_,rfl⟩
    change ‖(T.symm (curveNormalLift O f hf v')).1.val‖≤δ
    rw [hl,T.symm_apply_apply]
    exact hw

variable [T2Space X] [CompactSpace Y]

/-- No compact-open-domain fiction: compactness comes from compactY and the
true original compact tube product, pulled back and lifted via an embedding. -/
theorem curveNormalReadingCore_compact {δ:ℝ} (hδ:δ<r):
    IsCompact (curveNormalReadingCore O T f hf δ) := by
  have hi:IsCompact (wholeTube O T '' normalClosedProduct (r:=r) δ):=
    (normalClosedProduct_compact hδ).image (wholeTube_continuous O T)
  have hk:IsCompact (f ⁻¹' (wholeTube O T '' normalClosedProduct (r:=r) δ)):=
    (hi.isClosed.preimage hf.continuous).isCompact
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [curveNormalReadingCore_image]
  exact hk

end Poincare4D.CurveAvoidingParallelBelt
