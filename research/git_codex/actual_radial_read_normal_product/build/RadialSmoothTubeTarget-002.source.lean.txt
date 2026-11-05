import FixedRoundingRadialComparisonMain
import NativeTubeDiffeomorphs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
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

/-- A genuine arbitrary-energy/arbitrary-normal-amplitude tube, NOT an
identification with the old built-in handleRadius/old belt energy. Explicit
source/target radii and true inverse coordinates are outputs. -/
def radialSmoothTubeTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (D : MorseChart 5 2 two_le_five c fiveModel g)
    (ε a : ℝ) (_hε : 0<ε) (_ha : 0<a)
    (_hsource : Real.sqrt (2*ε+2*a^2)<D.R)
    (_hsmooth : Real.sqrt (2*ε+2*a^2)<D.smoothRadius)
    (hrI : ∀w : FullLevel U g (c+ε),nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀p : P,g (bottom (U:Set P) p)=c+ε →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
    (hrT : ∀p : U,g (top (U:Set P) p)=c+ε →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p),
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
    ∃V : Opens (FullLevel U g (c+ε)),
      ∃e : NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ V,
        (V:Set _)={y : FullLevel U g (c+ε) |
          y.val∈D.χ.target ∧
          morseNorm 5 (D.χ.symm y.val)<Real.sqrt (2*ε+2*a^2) ∧
          ‖negPart two_le_five (D.χ.symm y.val)‖<a} ∧
        (∀w,((e w).val).val=D.χ (recombine two_le_five (a • w.1.val)
          (Real.sqrt (a^2*‖w.1.val‖^2+2*ε) • w.2.val))) ∧
        (∀w : NormalSphereProduct 1,recombine two_le_five (a • w.1.val)
          (Real.sqrt (a^2*‖w.1.val‖^2+2*ε) • w.2.val)∈D.χ.source) ∧
        (∀y : V,0<‖posPart two_le_five (D.χ.symm y.val.val)‖) ∧
        (∀y : V,(e.symm y).1.val=a⁻¹ • negPart two_le_five (D.χ.symm y.val.val)) ∧
        (∀y : V,(e.symm y).2.val=
          (‖posPart two_le_five (D.χ.symm y.val.val)‖)⁻¹ •
            posPart two_le_five (D.χ.symm y.val.val)) ∧
        ∀w,D.χ.symm ((e w).val).val=
          recombine two_le_five (a • w.1.val)
            (Real.sqrt (a^2*‖w.1.val‖^2+2*ε) • w.2.val)

#print axioms radialSmoothTubeTarget
end Poincare4D.ActualRadialReadNormalProduct
