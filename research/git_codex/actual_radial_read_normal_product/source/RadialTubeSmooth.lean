import RadialTubeAmbient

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

def radialTubeInverseOnOpen (z : radialTubeOpen U g D ε a) : NormalSphereProduct 1 :=
  radialTubeInverse U g D ε a hε ha hsource z

theorem radialTubeInverse_smooth :
    let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
    ContMDiff (M:=radialTubeOpen U g D ε a) (M':=NormalSphereProduct 1) (𝓡∂ 4) NormalProductModel ∞
      (fun z : radialTubeOpen U g D ε a=>radialTubeInverseOnOpen U g D ε a hε ha hsource z) := by
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c+ε)) :=
    actualFullLevel_isManifold U g hg (c+ε) hrI hrB hrT
  have hchi:=radialTubeInverseChart_smooth U g D ε a hsmooth hg hrI hrB hrT
  have hc := (contDiff_beltModelCoordinates
    (Real.sqrt_pos.mpr (by positivity : 0<2*ε))).contMDiff.comp hchi
  have hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E2) ∞
      (fun z : radialTubeOpen U g D ε a=>a⁻¹ • negPart two_le_five (D.χ.symm z.val.val)) :=
    by
      have hc0 : ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ (fun _ : radialTubeOpen U g D ε a=>a⁻¹) := contMDiff_const
      have hn : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E2) ∞
          (fun z : radialTubeOpen U g D ε a=>negPart two_le_five (D.χ.symm z.val.val)) :=
        (negPartCLM two_le_five).contMDiff.comp hchi
      exact hc0.smul hn
  have hs : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E3) ∞
      (fun z : radialTubeOpen U g D ε a=>
        (beltModelCoordinates two_le_five (Real.sqrt (2*ε)) (D.χ.symm z.val.val)).2) :=
    (ContinuousLinearMap.snd ℝ E2 E3).contMDiff.comp hc
  exact (normalBall_factor_smooth 1 _ hf (fun z=>(radialTubeInverse U g D ε a hε ha hsource z).1.property)).prodMk
    (cellBoundary3_factor_smooth _ hs (radialTube_direction U g D ε a hε hsource))

#print axioms radialTubeInverse_smooth

def radialTubeDiffeomorph :
    let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
    NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ radialTubeOpen U g D ε a := by
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
  let E : NormalSphereProduct 1 ≃ radialTubeOpen U g D ε a :=
    { toFun := radialTubeMapToSet U g D ε a hε ha hsource,
      invFun := radialTubeInverseOnOpen U g D ε a hε ha hsource,
      left_inv := radialTube_left_inv U g D ε a hε ha hsource,
      right_inv := radialTube_right_inv U g D ε a hε ha hsource }
  refine
    { toEquiv := E
      contMDiff_toFun := ?_
      contMDiff_invFun := radialTubeInverse_smooth U g D ε a hε ha hsource hsmooth hg hrI hrB hrT }
  exact (ContMDiff.subtypeVal_comp_iff (radialTubeOpen U g D ε a)
    (radialTubeMapToSet U g D ε a hε ha hsource)).mp
      (radialTubePoint_smooth U g D ε a hε ha hsource hsmooth hg hrI hrB hrT)

omit hε ha hsource hsmooth [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Supplier for the frozen genuine arbitrary-energy smooth tube. -/
theorem radialSmoothTubeTarget_holds : radialSmoothTubeTarget := by
  intro P _ _ _ _ U g hg c D ε a hε ha hsource hsmooth hrI hrB hrT
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
  refine ⟨radialTubeOpen U g D ε a,
    radialTubeDiffeomorph U g D ε a hε ha hsource hsmooth hg hrI hrB hrT,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro w
    exact congrArg D.χ (radialTubeModel_formula ε a hε ha w)
  · intro w
    rw [←radialTubeModel_formula ε a hε ha w]
    exact radialTubeModel_source U g D ε a hε ha hsource w
  · exact radialTube_positive U g D ε a hε hsource
  · intro y
    rfl
  · intro y
    change (beltModelCoordinates two_le_five (Real.sqrt (2*ε)) (D.χ.symm y.val.val)).2=_
    dsimp only [beltModelCoordinates]
    rw [radialTube_radius U g D ε a hε hsource y]
  · intro w
    change D.χ.symm (D.χ (radialTubeModel ε a w))=_
    rw [D.χ.left_inv (radialTubeModel_source U g D ε a hε ha hsource w)]
    exact radialTubeModel_formula ε a hε ha w

#print axioms radialSmoothTubeTarget_holds
end Poincare4D.ActualRadialReadNormalProduct
