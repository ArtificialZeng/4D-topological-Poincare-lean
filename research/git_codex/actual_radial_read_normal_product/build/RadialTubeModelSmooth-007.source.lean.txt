import RadialTubeOpen

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRadialReadNormalProduct
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
variable (ε a : ℝ) (hε : 0<ε)

include hε in
set_option maxHeartbeats 200000 in
theorem radialTubeModel_smooth :
    ContMDiff (M:=NormalSphereProduct 1) (M':=MorseModel 5)
      NormalProductModel 𝓘(ℝ,MorseModel 5) ∞ (fun w : NormalSphereProduct 1=>radialTubeModel ε a w) := by
  let L : E2×E3→L[ℝ] E2×E3 :=
    ((a • ContinuousLinearMap.id ℝ E2).prodMap (ContinuousLinearMap.id ℝ E3))
  let f : E2×E3→MorseModel 5 := fun v=>recombine two_le_five v.1
    (Real.sqrt ((Real.sqrt (2*ε))^2+‖v.1‖^2) • v.2)
  have hf : ContDiff ℝ ∞ f := contDiff_beltAmbientModel two_le_five
    (Real.sqrt_pos.mpr (by positivity : 0<2*ε))
  have hcomp := hf.comp L.contDiff
  have h := hcomp.comp_contMDiff (normalSphereProduct_val_smooth 1)
  have heq : (f ∘ L) ∘ (fun w : NormalSphereProduct 1=>(w.1.val,w.2.val))=
      (fun w : NormalSphereProduct 1=>radialTubeModel ε a w) := by
    funext w
    have hL : L (w.1.val,w.2.val)=(a • w.1.val,w.2.val) := by
      dsimp only [L]
      rw [ContinuousLinearMap.coe_prodMap']
      simp only [Prod.map,smul_apply,ContinuousLinearMap.id_apply]
    change f (L (w.1.val,w.2.val))=_
    rw [hL]
    rfl
  rw [heq] at h
  exact h

#print axioms radialTubeModel_smooth


end Poincare4D.ActualRadialReadNormalProduct
