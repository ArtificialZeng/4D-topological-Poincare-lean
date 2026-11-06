import RepairedSphereIncidenceLiteral

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRepairedSphereLedger
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

theorem actual_repaired_sphere_incidence : repairedSphereIncidenceTarget := by
  intro X ι _ _ _ _ S S' g R E hInject H hEnds hAll V hV hFeet hFixed
  have hiff (p : CellBoundary 3) (y : closedBall (0 : ℂ) R) :
      S' p = g (y : ℂ) ↔ S p = g (y : ℂ) := by
    calc
      S' p = g (y : ℂ) ↔ H (1,p) = g (y : ℂ) := by rw [(hEnds p).2]
      _ ↔ ∃ i, (p,y) = (E i).val := hAll 1 p y
      _ ↔ H (0,p) = g (y : ℂ) := (hAll 0 p y).symm
      _ ↔ S p = g (y : ℂ) := by rw [(hEnds p).1]
  let e : expandedSphereHits S g R ≃ expandedSphereHits S' g R :=
    { toFun := fun p => ⟨p.val, (hiff p.val.1 p.val.2).mpr p.property⟩
      invFun := fun p => ⟨p.val, (hiff p.val.1 p.val.2).mp p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E' : ι ≃ expandedSphereHits S' g R := E.trans e
  have hValues (i : ι) : (E' i).val = (E i).val := rfl
  have hPoint (p : CellBoundary 3) (hp : p ∈ V) : S' p = S p :=
    (hEnds p).2.symm.trans (hFixed 1 p hp)
  have hGerm (p : CellBoundary 3) (hp : p ∈ V) : S' =ᶠ[𝓝 p] S := by
    filter_upwards [hV.mem_nhds hp] with q hq
    exact hPoint q hq
  have hImage (i : ι) : S' (E' i).val.1 = S (E i).val.1 :=
    hPoint (E i).val.1 (hFeet i)
  refine ⟨E', hValues, hImage, ?_, hGerm, ?_, ?_⟩
  · intro i j hij
    apply hInject
    exact (hImage i).symm.trans (hij.trans (hImage j))
  · intro p hp
    exact (hGerm p hp).mfderiv_eq
  · intro oX i u w
    exact ActualNativeSphereCoefficientGerm.actual_native_sphere_coefficient_germ
      X oX S' S g (E i).val.1 (E i).val.2 (E' i).property (E i).property
      (hGerm (E i).val.1 (hFeet i)) u w

end Poincare4D.ActualOriginalRepairedSphereLedger
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.actual_repaired_sphere_incidence
