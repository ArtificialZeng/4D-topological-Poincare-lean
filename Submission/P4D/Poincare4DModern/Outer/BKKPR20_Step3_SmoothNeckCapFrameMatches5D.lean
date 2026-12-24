import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapFrameChart5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckGuideBlend5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The four exact all-normal cap matches between the old endpoint charts
and the stretched, normally narrowed spheres used in the final neck.
In the south negative G cap the two prescribed normal reflections are
composed, which is essential for matching the orientation-reversed copy. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Metric Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

section Matches
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M}

/-- North G end: the south-polar frame chart at the selected offset. -/
theorem step3_capFrame_match_Gpos (G : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Φ : SmoothS2Diffeo)
    (hΦ : ∀ w, Φ.toFun w=mobiusBoostZ (mobiusSouthParam δ) w)
    (v₁ : Euc 2) (r : ℝ) (hr : 0<r) (hb : ‖v₁‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap G neckSouthStereoInv v₁ (ContinuousLinearEquiv.refl ℝ (Euc 2))
      (euc2ProdToEuc4 (δ • blendCapMap 0 u,r•v)) =
      ((G.reparamS2 Φ).shiftFrame v₁ r hr hb).extMap (smoothSouthCapDisk u,v) := by
  unfold step3CapFrameMap
  rw [euc4PrjL_A6_apply,euc4PrjR_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4,
    neckSouthStereoInv_scaledCap hδ hu]
  change G.extMap (mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk u),v₁+r•v) =
    G.extMap (Φ.toFun (unitVec3 (smoothSouthCapDisk u)),v₁+r•v)
  rw [unitVec3_of_mem_sphere (smoothSouthCapDisk_mem_sphere hu),hΦ]

/-- North L end: reverse the normal v₁ coordinate in the endpoint chart,
compensating the upper-strip convention of the Euclidean blend. -/
theorem step3_capFrame_match_Lnorth (L : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Ψ : SmoothS2Diffeo)
    (hΨ : ∀ w, Ψ.toFun w=sphereLatStretch δ⁻¹ w)
    (r : ℝ) (hr : 0<r) (hb : ‖(0:Euc 2)‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap L (neckGnomonicInv 1) 0 reflectV1Euc2CLE
      (euc2ProdToEuc4 (δ • blendCapMap 1 u,r•reflectV1Euc2CLE v)) =
      ((L.reparamS2 Ψ).shiftFrame 0 r hr hb).extMap (smoothNorthCapDiskL u,v) := by
  unfold step3CapFrameMap
  rw [euc4PrjL_A6_apply,euc4PrjR_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4,
    neckGnomonicInv_scaledNorthCap hδ hu]
  change L.extMap (sphereLatStretch δ⁻¹ (smoothNorthCapDiskL u),0+reflectV1Euc2CLE (r•reflectV1Euc2CLE v)) =
    L.extMap (Ψ.toFun (unitVec3 (smoothNorthCapDiskL u)),0+r•v)
  rw [unitVec3_of_mem_sphere (smoothNorthCapDiskL_mem_sphere hu),hΨ,map_smul]
  have hh : reflectV1Euc2CLE (reflectV1Euc2CLE v)=v := by ext i;fin_cases i <;> simp [reflectV1Euc2CLE]
  rw [hh]

/-- South L end: the lower strip preserves both normal coordinates. -/
theorem step3_capFrame_match_Lsouth (L : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Ψ : SmoothS2Diffeo)
    (hΨ : ∀ w, Ψ.toFun w=sphereLatStretch δ⁻¹ w)
    (r : ℝ) (hr : 0<r) (hb : ‖(0:Euc 2)‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap L (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2))
      (euc2ProdToEuc4 (δ • blendCapMap 1 u,r•v)) =
      ((L.reparamS2 Ψ).shiftFrame 0 r hr hb).extMap (smoothSouthCapDiskL u,v) := by
  unfold step3CapFrameMap
  rw [euc4PrjL_A6_apply,euc4PrjR_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4,
    neckGnomonicInv_scaledSouthCap hδ hu]
  change L.extMap (sphereLatStretch δ⁻¹ (smoothSouthCapDiskL u),0+r•v) =
    L.extMap (Ψ.toFun (unitVec3 (smoothSouthCapDiskL u)),0+r•v)
  rw [unitVec3_of_mem_sphere (smoothSouthCapDiskL_mem_sphere hu),hΨ]

/-- South G end: the unreflected south chart uses BOTH normal reflections,
because the geometric negative G copy reverses v₀ while the upper
Euclidean strip reverses v₁. -/
theorem step3_capFrame_match_Gneg (G : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Φ : SmoothS2Diffeo)
    (hΦ : ∀ w, Φ.toFun w=mobiusBoostZ (mobiusSouthParam δ) w)
    (v₂ : Euc 2) (r : ℝ) (hr : 0<r) (hb : ‖v₂‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap G neckSouthStereoInv v₂ (reflectV1Euc2CLE.trans reflectV0Euc2CLE)
      (euc2ProdToEuc4 (δ • blendCapMap 0 u,r•reflectV1Euc2CLE v)) =
      (((G.reparamS2 Φ).shiftFrame v₂ r hr hb).reverseOrientZ4D).extMap
        (reflectZEuc3CLE (smoothSouthCapDisk u),v) := by
  unfold step3CapFrameMap
  rw [euc4PrjL_A6_apply,euc4PrjR_A6_apply,euc4ToEuc2Prod_euc2ProdToEuc4,
    neckSouthStereoInv_scaledCap hδ hu]
  change G.extMap (mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk u),
    v₂+reflectV0Euc2CLE (reflectV1Euc2CLE (r•reflectV1Euc2CLE v))) =
    G.extMap (Φ.toFun (unitVec3 (reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk u)))),
      v₂+r•reflectV0Euc2CLE v)
  have hh : reflectV1Euc2CLE (reflectV1Euc2CLE v)=v := by ext i;fin_cases i <;> simp [reflectV1Euc2CLE]
  have hZ : reflectZEuc3CLE (reflectZEuc3CLE (smoothSouthCapDisk u))=smoothSouthCapDisk u := by
    ext i; fin_cases i <;> simp [reflectZEuc3CLE]
  rw [hZ,unitVec3_of_mem_sphere (smoothSouthCapDisk_mem_sphere hu),hΦ,map_smul,hh,map_smul]

end Matches

#print axioms step3_capFrame_match_Gpos
#print axioms step3_capFrame_match_Lnorth
#print axioms step3_capFrame_match_Lsouth
#print axioms step3_capFrame_match_Gneg
end Poincare4DModern.Outer
