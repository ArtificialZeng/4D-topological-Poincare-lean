import H2FSidedDescentR3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F.SidedCarrier
open H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap B2S
open TriadContractR5.Cylinder (P X)
open TriadContractR51.Cylinder (noHandles51)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
local instance : IsManifold fiveModel ∞ (W fullCap) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

private theorem intervalCurve (t : unitInterval) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ v : ℝ → unitInterval, ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ v ∧ v 0 = t ∧
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 1) v 0 1 = -1 := by
  let e := min t.val (1-t.val) / 2
  have he : 0 < e := div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) (by norm_num)
  have he₀ := min_le_left t.val (1-t.val)
  have he₁ := min_le_right t.val (1-t.val)
  let g := fun s : ℝ => t.val - e * Real.sin (s / e)
  have hgc : ContDiff ℝ ∞ g := contDiff_const.sub
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const e)))
  have hg : ∀ s, g s ∈ Ioo (0 : ℝ) 1 := by
    intro s
    have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (s/e)) he.le
    have hhi := mul_le_mul_of_nonneg_left (Real.sin_le_one (s/e)) he.le
    change 0 < t.val - e * Real.sin (s/e) ∧ t.val - e * Real.sin (s/e) < 1
    have hle : e < t.val := by dsimp [e]; linarith [ht.1]
    have hre : e < 1-t.val := by dsimp [e]; linarith [ht.2]
    constructor <;> linarith
  have hg0 : g 0 = t.val := by simp [g]
  let v := Set.projIcc (0 : ℝ) 1 zero_le_one ∘ g
  have hproj : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ (Set.projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_projIcc
  refine ⟨v, hproj.comp_contMDiff hgc.contMDiff (fun s => Ioo_subset_Icc_self (hg s)),?_,?_⟩
  · change Set.projIcc _ _ _ (g 0) = t
    rw [hg0,Set.projIcc_of_mem zero_le_one t.property]
  · have hgder : HasDerivAt g (-1) 0 := by
      have hu : HasDerivAt (fun s : ℝ => s/e) (1/e) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).div_const e
      have hsin := (Real.hasDerivAt_sin ((0 : ℝ)/e)).comp 0 hu
      convert (hasDerivAt_const (0 : ℝ) t.val).sub (hsin.const_mul e) using 1
      · rfl
      · simp [div_eq_mul_inv,he.ne']
    have hp0 := hproj.contMDiffAt (Icc_mem_nhds (hg 0).1 (hg 0).2)
    rw [show v = Set.projIcc (0 : ℝ) 1 zero_le_one ∘ g from rfl,
      mfderiv_comp 0 (hp0.mdifferentiableAt (by simp)) (hgc.contMDiff.mdifferentiableAt (by simp))]
    rw [ContinuousLinearMap.comp_apply,show mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) g 0 1 = -1 by
      rw [mfderiv_eq_fderiv, hgder.hasFDerivAt.fderiv]
      simp [NormedSpace.fromTangentSpace,tangentSpaceCastModel,ContinuousLinearMap.toSpanSingleton_apply]; rfl]
    rw [map_neg,← mfderivWithin_of_mem_nhds (Icc_mem_nhds (hg 0).1 (hg 0).2),
      mfderivWithin_projIcc_one (Ioo_subset_Icc_self (hg 0))]

/-- Actual smooth descent curves on the side, including precise velocity in
B2's five-coordinate model. Horizontal end corners use the separate collars. -/
theorem sidedSide_tangent (x : W fullCap)
    (hx : x ∈ sidedCore.imageTriad.side \ (sidedCore.imageTriad.lower ∪ sidedCore.imageTriad.upper)) :
    ∃ c : ℝ → W fullCap, ContMDiff 𝓘(ℝ,ℝ) fiveModel ∞ c ∧ c 0 = x ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → c t ∈ sidedCore.imageTriad.side) ∧
      mfderiv 𝓘(ℝ,ℝ) fiveModel c 0 1 = sidedField x := by
  obtain ⟨y,hy,rfl⟩ := hx.1
  have h0 : y.2 ≠ 0 := fun he => hx.2 (Or.inl ⟨y,he,rfl⟩)
  have h1 : y.2 ≠ 1 := fun he => hx.2 (Or.inr ⟨y,he,rfl⟩)
  have hh : (y.2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne y.2.property.1 (fun h => h0 (Subtype.ext h.symm)),
      lt_of_le_of_ne y.2.property.2 (fun h => h1 (Subtype.ext h))⟩
  obtain ⟨v,hv,hv0,hvd⟩ := intervalCurve y.2 hh
  let q := fun t : ℝ => ((sidedFinal y).val.1,v t)
  have hq : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ q := contMDiff_const.prodMk hv
  have hq0 : q 0 = (sidedFinal y).val := Prod.ext rfl hv0
  let c := modelChange fullCap ∘ fullLift ∘ q
  refine ⟨c,(modelChange fullCap).contMDiff.comp (fullLift_smooth.comp hq),?_,?_,?_⟩
  · exact Subtype.ext (congrArg (fun z : Ambient × unitInterval => z) hq0)
  · refine ⟨1,zero_lt_one,fun t _ => ⟨(y.1,v t),hy,rfl⟩⟩
  · have hd : mfderiv 𝓘(ℝ,ℝ) nativeModel q 0 1 =
      (0,-(1 : TangentSpace (𝓡∂ 1) (v 0))) := by
      rw [show q = (fun t : ℝ => ((sidedFinal y).val.1, v t)) from rfl]
      rw [mfderiv_prodMk mdifferentiableAt_const (hv.mdifferentiableAt (by simp))]
      change ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4) (fun _ : ℝ => (sidedFinal y).val.1) 0) 1,
        (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 1) v 0) 1) = _
      rw [mfderiv_const,zero_apply,hvd]
      rfl
    change mfderiv 𝓘(ℝ,ℝ) fiveModel (modelChange fullCap ∘ (fullLift ∘ q)) 0 1 =
      sidedField (sidedFinal y)
    rw [mfderiv_comp 0 ((modelChange fullCap).contMDiff.mdifferentiableAt (by simp))
      ((fullLift_smooth.comp hq).mdifferentiableAt (by simp)),ContinuousLinearMap.comp_apply,
      mfderiv_comp 0 (fullLift_smooth.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,hd]
    simp only [Function.comp_apply,sidedField,toFiveField,sidedNativeField]
    have cq : fullLift (q 0) = sidedFinal y := Subtype.ext hq0
    rw [cq,hq0,hv0]
    rfl

end Poincare4D.H2F.SidedCarrier
