import NativeWhitneyMixedChartLiteral
import ActualTransverseCornerChart
import DifferentialGeometry.Topology.Manifold.InteriorChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMixedChart
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace MixedModel NativeMixedSurjectiveOn)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualTransverseSphereCornerChart (exists_smooth_ift_chart)

private abbrev W := E2 × E2
private abbrev IW := 𝓘(ℝ,W)
private abbrev Z := EuclideanSpace ℝ (Fin 4)
private abbrev IZ := 𝓘(ℝ,Z)

/-- The native mixed differential supplies the inverse of the sum of the
original coordinate branches. No derivative on a new immersion is assumed. -/
theorem nativeWhitneyMixedChartTarget_holds : nativeWhitneyMixedChartTarget := by
  intro X _ _ _ _ S g p y hS hg h hint hMixed
  let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
  let q := S p
  let e := DifferentialGeometry.Manifold.interiorChart JFour ∞ q
  let Q := sphereComplexCoordinates
  let a : E2 → ℂ := fun u => y + Q u
  let shift : E2 → E2 := fun v => κ p + v
  let b : E2 → CellBoundary 3 := κ.symm ∘ shift
  let U : Set E2 := shift ⁻¹' κ.target
  have hκp : p ∈ κ.source := mem_extChartAt_source p
  have hκt : κ p ∈ κ.target := κ.map_source hκp
  have he : q ∈ e.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff JFour ∞ q).mpr hint
  have ha0 : a 0 = y := by simp [a]
  have hb0 : b 0 = p := by
    change κ.symm (κ p + 0) = p
    rw [add_zero]
    exact κ.left_inv hκp
  have hshift0 : shift 0 = κ p := add_zero _
  have hU : IsOpen U := κ.open_target.preimage (continuous_const.add continuous_id)
  have hU0 : (0 : E2) ∈ U := by
    change shift 0 ∈ κ.target
    rw [hshift0]
    exact hκt
  have haS : ContMDiff 𝓘(ℝ,E2) IPlane ∞ a :=
    (contDiff_const.add Q.contDiff).contMDiff
  have hShift : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ shift :=
    (contDiff_const.add contDiff_id).contMDiff
  have hbS : ContMDiffOn 𝓘(ℝ,E2) SphereModel ∞ b U :=
    κ.symm.contMDiffOn.comp hShift.contMDiffOn (fun _ hz => hz)
  have hga := hg.comp haS
  have hSb := hS.comp_contMDiffOn hbS
  let Ua : Set E2 := (g ∘ a) ⁻¹' e.source
  let Ub : Set E2 := U ∩ (S ∘ b) ⁻¹' e.source
  have hUa : IsOpen Ua := e.open_source.preimage hga.continuous
  have hUb : IsOpen Ub := hSb.continuousOn.isOpen_inter_preimage hU e.open_source
  have hUa0 : (0 : E2) ∈ Ua := by
    change g (a 0) ∈ e.source
    rw [ha0, ← h]
    exact he
  have hUb0 : (0 : E2) ∈ Ub := by
    refine ⟨hU0, ?_⟩
    change S (b 0) ∈ e.source
    rw [hb0]
    exact he
  let A : E2 → Z := e ∘ g ∘ a
  let B : E2 → Z := e ∘ S ∘ b
  let V : Set W := Ua ×ˢ Ub
  let F : W → Z := fun z => A z.1 + B z.2 - e q
  have hA : ContDiffOn ℝ ∞ A Ua :=
    (e.contMDiffOn.comp hga.contMDiffOn (fun _ hz => hz)).contDiffOn
  have hB : ContDiffOn ℝ ∞ B Ub :=
    (e.contMDiffOn.comp (hSb.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hV : IsOpen V := hUa.prod hUb
  have hV0 : (0 : W) ∈ V := ⟨hUa0, hUb0⟩
  have hF : ContDiffOn ℝ ∞ F V :=
    ((hA.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).add
      (hB.comp contDiff_snd.contDiffOn (fun _ hz => hz.2))).sub contDiffOn_const
  obtain ⟨D0, hD0⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    e (by simp) he
  let D : Z ≃L[ℝ] Z := D0
  have hD : D.toContinuousLinearMap =
      (show Z →L[ℝ] Z from mfderiv JFour IZ e q) := hD0
  obtain ⟨K0, hK0⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    κ.symm (by simp) hκt
  let K : E2 ≃L[ℝ] E2 := K0
  have hK : K.toContinuousLinearMap =
      (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p)) := hK0
  let Dg : ℂ →L[ℝ] Z := mfderiv IPlane JFour g y
  let DS : E2 →L[ℝ] Z := mfderiv SphereModel JFour S p
  have hDa : mfderiv 𝓘(ℝ,E2) IPlane a 0 = Q.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (Q.hasFDerivAt.const_add y).fderiv
  have hDshift : mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) shift 0 = ContinuousLinearMap.id ℝ E2 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (0:E2)).const_add (κ p)).fderiv
  have hDb : mfderiv 𝓘(ℝ,E2) SphereModel b 0 = K.toContinuousLinearMap := by
    have hκd : MDifferentiableAt 𝓘(ℝ,E2) SphereModel κ.symm (shift 0) := by
      rw [hshift0]
      exact κ.symm.mdifferentiableAt (by simp) hκt
    change mfderiv 𝓘(ℝ,E2) SphereModel (κ.symm ∘ shift) 0 = _
    rw [mfderiv_comp 0 hκd (hShift.mdifferentiableAt (by simp)), hDshift, hshift0]
    apply ContinuousLinearMap.ext
    intro z
    change (mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p)) z = K z
    exact congrArg (fun L : E2 →L[ℝ] E2 => L z) hK.symm
  have hDga : mfderiv 𝓘(ℝ,E2) JFour (g ∘ a) 0 = Dg.comp Q.toContinuousLinearMap := by
    rw [mfderiv_comp 0 (hg.mdifferentiableAt (by simp)) (haS.mdifferentiableAt (by simp)),
      hDa, ha0]
  have hbD := (hbS.contMDiffAt (hU.mem_nhds hU0)).mdifferentiableAt (by simp)
  have hDSb : mfderiv 𝓘(ℝ,E2) JFour (S ∘ b) 0 = DS.comp K.toContinuousLinearMap := by
    rw [mfderiv_comp 0 (hS.mdifferentiableAt (by simp)) hbD, hDb, hb0]
  have hDA : fderiv ℝ A 0 = D.toContinuousLinearMap.comp (Dg.comp Q.toContinuousLinearMap) := by
    have hed : MDifferentiableAt JFour IZ e ((g ∘ a) 0) :=
      e.mdifferentiableAt (by simp) hUa0
    have hNorm : (show E2 →L[ℝ] Z from mfderiv 𝓘(ℝ,E2) IZ A 0) = fderiv ℝ A 0 := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← hNorm]
    change mfderiv 𝓘(ℝ,E2) IZ (e ∘ (g ∘ a)) 0 = _
    have hEval : (g ∘ a) 0 = q := by
      change g (a 0) = S p
      rw [ha0, h]
    have hOuter : (show Z →L[ℝ] Z from mfderiv JFour IZ e ((g ∘ a) 0)) =
        D.toContinuousLinearMap := by rw [hEval]; exact hD.symm
    rw [mfderiv_comp 0 hed (hga.mdifferentiableAt (by simp)), hDga]
    exact congrArg (fun L : Z →L[ℝ] Z => L.comp (Dg.comp Q.toContinuousLinearMap)) hOuter
  have hDB : fderiv ℝ B 0 = D.toContinuousLinearMap.comp (DS.comp K.toContinuousLinearMap) := by
    have hed : MDifferentiableAt JFour IZ e ((S ∘ b) 0) :=
      e.mdifferentiableAt (by simp) hUb0.2
    have hNorm : (show E2 →L[ℝ] Z from mfderiv 𝓘(ℝ,E2) IZ B 0) = fderiv ℝ B 0 := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← hNorm]
    change mfderiv 𝓘(ℝ,E2) IZ (e ∘ (S ∘ b)) 0 = _
    have hEval : (S ∘ b) 0 = q := by
      change S (b 0) = S p
      rw [hb0]
    have hOuter : (show Z →L[ℝ] Z from mfderiv JFour IZ e ((S ∘ b) 0)) =
        D.toContinuousLinearMap := by rw [hEval]; exact hD.symm
    rw [mfderiv_comp 0 hed ((hSb.contMDiffAt (hU.mem_nhds hU0)).mdifferentiableAt (by simp)), hDSb]
    exact congrArg (fun L : Z →L[ℝ] Z => L.comp (DS.comp K.toContinuousLinearMap)) hOuter
  have hAd : HasFDerivAt (fun z : W => A z.1)
      ((fderiv ℝ A 0).comp (ContinuousLinearMap.fst ℝ E2 E2)) 0 := by
    exact ((hA.contDiffAt (hUa.mem_nhds hUa0)).differentiableAt (by simp)).hasFDerivAt.comp
      (0 : W) (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : W)))
  have hBd : HasFDerivAt (fun z : W => B z.2)
      ((fderiv ℝ B 0).comp (ContinuousLinearMap.snd ℝ E2 E2)) 0 := by
    exact ((hB.contDiffAt (hUb.mem_nhds hUb0)).differentiableAt (by simp)).hasFDerivAt.comp
      (0 : W) (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : W)))
  have hDF : fderiv ℝ F 0 = (fderiv ℝ A 0).comp (ContinuousLinearMap.fst ℝ E2 E2) +
      (fderiv ℝ B 0).comp (ContinuousLinearMap.snd ℝ E2 E2) :=
    ((hAd.add hBd).sub_const (e q)).fderiv
  have hf := mfderiv_comp (y,p) (hg.mdifferentiableAt (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst (y,p))
  have hs := mfderiv_comp (y,p) (hS.mdifferentiableAt (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd (y,p))
  have hdiff := hMixed (y,p) (by simp) h.symm
  rw [hf, hs, mfderiv_fst, mfderiv_snd] at hdiff
  have hSur : Surjective (fderiv ℝ F 0) := by
    intro w
    obtain ⟨z,hz⟩ := hdiff (D.symm w)
    have hNative : Dg z.1 - DS z.2 = D.symm w := hz
    refine ⟨(Q.symm z.1,K.symm (-z.2)), ?_⟩
    rw [hDF, hDA, hDB]
    change D (Dg (Q (Q.symm z.1))) + D (DS (K (K.symm (-z.2)))) = w
    simp only [Q.apply_symm_apply, K.apply_symm_apply, map_neg]
    rw [← sub_eq_add_neg, ← map_sub, hNative, D.apply_symm_apply]
  have hdim : Module.finrank ℝ W = Module.finrank ℝ Z := by
    simp [W, Z, E2, Module.finrank_prod]
  have hInj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hSur
  have hInv : (fderiv ℝ F 0).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hInj)
      (LinearMap.range_eq_top.mpr hSur), rfl⟩
  obtain ⟨J,hJ0,hJV,hJF,hJs,hJi⟩ := exists_smooth_ift_chart F hV hF hV0 hInv
  let P : PartialDiffeomorph IW IZ W Z ∞ :=
    { toPartialEquiv := J.toPartialEquiv
      open_source := J.open_source
      open_target := J.open_target
      contMDiffOn_toFun := hJs.contMDiffOn
      contMDiffOn_invFun := hJi.contMDiffOn }
  let c := e.trans P.symm
  have hA0 : A 0 = e q := by simp only [A, Function.comp_apply, ha0, ← h, q]
  have hB0 : B 0 = e q := by simp only [B, Function.comp_apply, hb0, q]
  have hPF (z : W) : P z = F z := congrFun hJF z
  have hP0 : P 0 = e q := by rw [hPF]; simp [F, hA0, hB0]
  have hcq : q ∈ c.source := by
    refine ⟨he,?_⟩
    change e q ∈ P.target
    rw [← hP0]
    exact P.map_source hJ0
  have hcz : c q = 0 := by
    change P.symm (e q) = 0
    rw [← hP0]
    exact P.left_inv hJ0
  let L : Set E2 := {u | (u, (0 : E2)) ∈ P.source ∧ ((0 : E2),u) ∈ P.source}
  have hL : IsOpen L :=
    (P.open_source.preimage (continuous_id.prodMk continuous_const)).inter
      (P.open_source.preimage (continuous_const.prodMk continuous_id))
  have hL0 : (0 : E2) ∈ L := ⟨hJ0,hJ0⟩
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hL.mem_nhds hL0)
  refine ⟨c,hcq,hcz,r,hr,?_,?_⟩
  · intro u hu
    have hP : (u,(0 : E2)) ∈ P.source := (hBall hu).1
    have huA : u ∈ Ua := (hJV hP).1
    have hPu : P (u,0) = e (g (a u)) := by rw [hPF]; simp [F, hB0, A]
    have hm : g (a u) ∈ c.source := by
      refine ⟨huA,?_⟩
      change e (g (a u)) ∈ P.target
      rw [← hPu]
      exact P.map_source hP
    have hca : c (g (a u)) = (u,0) := by
      change P.symm (e (g (a u))) = (u,0)
      rw [← hPu]
      exact P.left_inv hP
    exact ⟨hm,hca,hca ▸ c.map_source hm,hca ▸ c.left_inv hm⟩
  · intro v hv
    have hP : ((0 : E2),v) ∈ P.source := (hBall hv).2
    have hvB : v ∈ Ub := (hJV hP).2
    have hPv : P (0,v) = e (S (b v)) := by rw [hPF]; simp [F, hA0, B, add_comm]
    have hm : S (b v) ∈ c.source := by
      refine ⟨hvB.2,?_⟩
      change e (S (b v)) ∈ P.target
      rw [← hPv]
      exact P.map_source hP
    have hcb : c (S (b v)) = (0,v) := by
      change P.symm (e (S (b v))) = (0,v)
      rw [← hPv]
      exact P.left_inv hP
    exact ⟨hvB.1,hm,hcb,hcb ▸ c.map_source hm,hcb ▸ c.left_inv hm⟩

end Poincare4D.ActualNativeWhitneyMixedChart
#print axioms Poincare4D.ActualNativeWhitneyMixedChart.nativeWhitneyMixedChartTarget_holds
