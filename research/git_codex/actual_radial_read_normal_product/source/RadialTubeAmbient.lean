import RadialTubeModelSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRadialReadNormalProduct
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  {c : ℝ} (D : MorseChart 5 2 two_le_five c fiveModel g) (ε a : ℝ)

variable (hε : 0<ε) (ha : 0<a)
  (hsource : Real.sqrt (2*ε+2*a^2)<D.R)
  (hsmooth : Real.sqrt (2*ε+2*a^2)<D.smoothRadius)

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (hrI : ∀w : FullLevel U g (c+ε),nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀p : P,g (bottom (U:Set P) p)=c+ε →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
  (hrT : ∀p : U,g (top (U:Set P) p)=c+ε →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p)
include hε ha hsource hsmooth

theorem radialTubePoint_smooth :
    let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
    ContMDiff (M:=NormalSphereProduct 1) (M':=FullLevel U g (c+ε)) NormalProductModel (𝓡∂ 4) ∞
      (fun w : NormalSphereProduct 1=>radialTubePoint U g D ε a hε ha hsource w) := by
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
  have hmodel:=radialTubeModel_smooth ε a hε
  have hamb : ContMDiff NormalProductModel fiveModel ∞
      (fun w : NormalSphereProduct 1=>D.χ (radialTubeModel ε a w)) := by
    intro w
    have hb : radialTubeModel ε a w∈ball (0:MorseModel 5) D.smoothRadius := by
      rw [mem_ball,dist_zero_right]
      exact (supNorm_le_morseNorm _).trans_lt
        ((radialTubeModel_bound ε a hε ha w).trans hsmooth)
    exact (D.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hb)).comp w (hmodel w)
  have hnative : ContMDiff NormalProductModel nativeModel ∞
      (fun w : NormalSphereProduct 1=>(radialTubePoint U g D ε a hε ha hsource w).val) :=
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp hamb
  exact (actualFullLevel_contMDiff_iff U g hg (c+ε) hrI hrB hrT le_rfl).mpr hnative

#print axioms radialTubePoint_smooth

omit hε ha hsource in
theorem radialTubeInverseChart_smooth :
    let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,MorseModel 5) ∞
      (fun z : radialTubeOpen U g D ε a=>D.χ.symm z.val.val) := by
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
  have hincl:=actualFullLevel_native_inclusion_smooth U g hg (c+ε) hrI hrB hrT
  have hval : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun z : radialTubeOpen U g D ε a=>z.val.val) :=
    hincl.comp (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=radialTubeOpen U g D ε a))
  have hsymm : ContMDiffOn nativeModel 𝓘(ℝ,MorseModel 5) ∞ D.χ.symm
      (D.χ '' ball (0:MorseModel 5) D.smoothRadius) :=
    (fiveCoordinates.contMDiffOn_transContinuousLinearEquiv_left (I:=nativeModel)).mp D.symm_contMDiffOn
  have hmaps (z : radialTubeOpen U g D ε a) : z.val.val∈D.χ '' ball (0:MorseModel 5) D.smoothRadius := by
    refine ⟨D.χ.symm z.val.val,?_,D.χ.right_inv z.property.1⟩
    rw [mem_ball,dist_zero_right]
    exact (supNorm_le_morseNorm _).trans_lt (z.property.2.1.trans hsmooth)
  exact contMDiffOn_univ.mp (hsymm.comp hval.contMDiffOn (fun z _=>hmaps z))

#print axioms radialTubeInverseChart_smooth


end Poincare4D.ActualRadialReadNormalProduct
