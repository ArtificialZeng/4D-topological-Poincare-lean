import SphereSelfPairTransportLiteral
import NativePairDerivativeAlgebra

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualImmersionSelfPairs (selfPairs tangentTransport)
open ActualLocalPairTransversality (tangentTransport_apply_native)

theorem actual_sphere_self_pair_transport : sphereSelfPairTransportTarget := by
  intro X _ _ _ _ S hS _pole e _hSource _hTarget β hRelation K hTrans hFinite hLocal
  have hRound {p : CellBoundary 3} (hp : p ∈ e.source) : e.symm (e p) = p :=
    e.toPartialEquiv.left_inv hp
  have hEval {p : CellBoundary 3} (hp : p ∈ e.source) : β (e p) = S p := by
    rw [← hRelation]
    exact congrArg S (hRound hp)
  have hPlanarPair {p q : CellBoundary 3} (hp : p ∈ e.source) (hq : q ∈ e.source)
      (hpK : e p ∈ K) (hqK : e q ∈ K) (hne : p ≠ q) (heq : S p = S q) :
      (e p, e q) ∈ selfPairs β K :=
    ⟨hpK, hqK, fun h => hne (e.toPartialEquiv.injOn hp hq h),
      (hEval hp).trans (heq.trans (hEval hq).symm)⟩
  have hDerivative {p : CellBoundary 3} (hp : p ∈ e.source) :
      mfderiv IPlane JFour β (e p) =
        (mfderiv SphereModel JFour S p).comp (mfderiv IPlane SphereModel e.symm (e p)) := by
    rw [← hRelation]
    have hInv : MDifferentiableAt IPlane SphereModel e.symm (e p) :=
      e.symm.mdifferentiableAt (by simp) (e.toPartialEquiv.map_source hp)
    let D (q : CellBoundary 3) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv SphereModel JFour S q
    let C : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv IPlane SphereModel e.symm (e p)
    calc
      _ = (D (e.symm (e p))).comp C :=
        mfderiv_comp (e p) ((hS (e.symm (e p))).mdifferentiableAt (by simp)) hInv
      _ = (D p).comp C := congrArg (fun q => (D q).comp C) (hRound hp)
  constructor
  · intro p q hne heq
    obtain ⟨hp, hq, hpK, hqK⟩ := hLocal p q hne heq
    obtain ⟨_, _, hChartNe, hChartEq⟩ := hPlanarPair hp hq hpK hqK hne heq
    let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour β (e p)
    let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour β (e q)
    have hSup := (hTrans (e p) hpK (e q) hqK hChartNe hChartEq).2
    change A.toLinearMap.range ⊔
      ((tangentTransport hChartEq.symm).toContinuousLinearMap.comp B).toLinearMap.range = ⊤ at hSup
    have hTransport : (tangentTransport hChartEq.symm).toContinuousLinearMap.comp B = B := by
      ext v
      exact tangentTransport_apply_native hChartEq.symm (B v)
    rw [hTransport] at hSup
    have hFst := mfderiv_comp (p, q) ((hS p).mdifferentiableAt (by simp))
      (mdifferentiableAt_fst :
        MDifferentiableAt (SphereModel.prod SphereModel) SphereModel Prod.fst (p, q))
    have hSnd := mfderiv_comp (p, q) ((hS q).mdifferentiableAt (by simp))
      (mdifferentiableAt_snd :
        MDifferentiableAt (SphereModel.prod SphereModel) SphereModel Prod.snd (p, q))
    rw [hFst, hSnd, mfderiv_fst, mfderiv_snd]
    intro w
    have hw : w ∈ A.toLinearMap.range ⊔ B.toLinearMap.range :=
      Eq.mpr (congrArg (fun V : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) => w ∈ V) hSup)
        Submodule.mem_top
    obtain ⟨a, ⟨u, hu⟩, b, ⟨v, hv⟩, hab⟩ := Submodule.mem_sup.mp hw
    change A u = a at hu
    change B v = b at hv
    let Ap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv SphereModel JFour S p
    let Bq : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv SphereModel JFour S q
    let Cp : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv IPlane SphereModel e.symm (e p)
    let Cq : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv IPlane SphereModel e.symm (e q)
    have hA : A = Ap.comp Cp := hDerivative hp
    have hB : B = Bq.comp Cq := hDerivative hq
    refine ⟨(Cp u, Cq (-v)), ?_⟩
    calc
      _ = A u - B (-v) := by
        change Ap (Cp u) - Bq (Cq (-v)) = A u - B (-v)
        simp only [hA, hB, ContinuousLinearMap.comp_apply]
      _ = a + b := by rw [map_neg, sub_neg_eq_add, hu, hv]
      _ = w := hab
  · refine (hFinite.image (fun z : ℂ × ℂ => (e.symm z.1, e.symm z.2))).subset ?_
    rintro ⟨p, q⟩ ⟨hne, heq⟩
    obtain ⟨hp, hq, hpK, hqK⟩ := hLocal p q hne heq
    exact ⟨(e p, e q), hPlanarPair hp hq hpK hqK hne heq, Prod.ext (hRound hp) (hRound hq)⟩

theorem actual_sphere_self_pair_transport_literal : sphereSelfPairTransportLiteralTarget :=
  sphereSelfPairTransport_exact.mp actual_sphere_self_pair_transport

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning

#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_self_pair_transport
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_self_pair_transport_literal
