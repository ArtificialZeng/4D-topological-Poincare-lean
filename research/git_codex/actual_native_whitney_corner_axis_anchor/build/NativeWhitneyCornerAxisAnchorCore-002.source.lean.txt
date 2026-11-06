import NativeWhitneyCornerAxisAnchorLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCornerAxisAnchor
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)

theorem nativeWhitneyCornerAxisAnchorTarget_holds :
    nativeWhitneyCornerAxisAnchorTarget := by
  intro X ι _ _ _ S g R E i Γ Δ rev hS hg h
  obtain ⟨c₀,c,r,hSrc,hCenter,hSubS,hSubT,hSame,hSameInv,hr,hTarget,hDisk,hSphere,
    hAxes,ε,hε,_hα0,_hβ0,hα,hβ,_hInjα,_hInjβ,hRank,_hAxis,hSmooth,_hInj,
    hEdges,hRead,_hThick⟩ := h
  let ρ := min ε (1/8 : ℝ)
  have hρ : 0 < ρ := lt_min hε (by norm_num)
  have hSub : ball (0 : ℝ) ρ ⊆ ball (0 : ℝ) ε := ball_subset_ball (min_le_left _ _)
  have hBox : ball (0 : ℝ) ρ ×ˢ ball (0 : ℝ) ρ ⊆
      ball (0 : ℝ) ε ×ˢ ball (0 : ℝ) ε := fun _ hp => ⟨hSub hp.1,hSub hp.2⟩
  let G : OriginalPairCornerData S g R Γ Δ rev :=
    ⟨c,ρ,hρ,min_le_right _ _,hAxes,hα.mono hSub,hβ.mono hSub,
      (fun t ht => hRank t (hSub ht)),(fun t ht => hEdges t (hSub ht)),hSmooth.mono hBox,
      (fun q hq => ⟨(hRead q (hBox hq)).1,(hRead q (hBox hq)).2.1⟩)⟩
  let p := (E i).val.1
  let y : ℂ := (E i).val.2
  let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
  have hκp : p ∈ κ.source := mem_extChartAt_source p
  have hκt : κ p ∈ κ.target := κ.map_source hκp
  have hκinv : κ.symm (κ p) = p := κ.left_inv hκp
  have hcInv : c.symm 0 = S p := by
    rw [←hCenter]
    exact c.left_inv hSrc
  have hcT : (0 : E2 × E2) ∈ c.target := hCenter ▸ c.map_source hSrc
  let a : E2 → ℂ := fun u => y + sphereComplexCoordinates u
  let shift : E2 → E2 := fun v => κ p + v
  let b : E2 → CellBoundary 3 := κ.symm ∘ shift
  let L : E2 →L[ℝ] E2 × E2 := ContinuousLinearMap.inl ℝ E2 E2
  let M : E2 →L[ℝ] E2 × E2 := ContinuousLinearMap.inr ℝ E2 E2
  have ha0 : a 0 = y := by simp [a]
  have hsh0 : shift 0 = κ p := add_zero _
  have hb0 : b 0 = p := by
    change κ.symm (shift 0) = p
    rw [hsh0,hκinv]
  have haSm : ContMDiff 𝓘(ℝ,E2) IPlane ∞ a :=
    (contDiff_const.add sphereComplexCoordinates.contDiff).contMDiff
  have hshSm : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ shift :=
    (contDiff_const.add contDiff_id).contMDiff
  have hκd : MDifferentiableAt 𝓘(ℝ,E2) SphereModel κ.symm (shift 0) := by
    rw [hsh0]
    exact κ.symm.mdifferentiableAt (by simp) hκt
  have hbD : MDifferentiableAt 𝓘(ℝ,E2) SphereModel b 0 :=
    hκd.comp 0 (hshSm.mdifferentiableAt (by simp))
  have hDa : mfderiv 𝓘(ℝ,E2) IPlane a 0 = sphereComplexCoordinates.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (sphereComplexCoordinates.hasFDerivAt.const_add y).fderiv
  have hDshift : mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) shift 0 = ContinuousLinearMap.id ℝ E2 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (0:E2)).const_add (κ p)).fderiv
  have hDb : mfderiv 𝓘(ℝ,E2) SphereModel b 0 =
      mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p) := by
    change mfderiv 𝓘(ℝ,E2) SphereModel (κ.symm ∘ shift) 0 = _
    rw [mfderiv_comp 0 hκd (hshSm.mdifferentiableAt (by simp)),hDshift,hsh0]
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hLD : MDifferentiableAt 𝓘(ℝ,E2) CornerModel L 0 :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel L 0 L from L.hasFDerivAt.hasMFDerivAt).mdifferentiableAt
  have hMD : MDifferentiableAt 𝓘(ℝ,E2) CornerModel M 0 :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel M 0 M from M.hasFDerivAt.hasMFDerivAt).mdifferentiableAt
  have hcDL : MDifferentiableAt CornerModel JFour c.symm (L 0) := by
    rw [map_zero]
    exact c.symm.mdifferentiableAt (by simp) hcT
  have hcDM : MDifferentiableAt CornerModel JFour c.symm (M 0) := by
    rw [map_zero]
    exact c.symm.mdifferentiableAt (by simp) hcT
  have hL' : mfderiv 𝓘(ℝ,E2) CornerModel L 0 = L :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel L 0 L from L.hasFDerivAt.hasMFDerivAt).mfderiv
  have hM' : mfderiv 𝓘(ℝ,E2) CornerModel M 0 = M :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel M 0 M from M.hasFDerivAt.hasMFDerivAt).mfderiv
  have hDiskGerm : (c.symm ∘ L) =ᶠ[𝓝 (0 : E2)] (g ∘ a) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    exact (hDisk w hw).2.2.2.2
  have hSphereGerm : (c.symm ∘ M) =ᶠ[𝓝 (0 : E2)] (S ∘ b) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
    exact (hSphere w hw).2.2.2.2
  have hDiffDisk : mfderiv 𝓘(ℝ,E2) JFour (c.symm ∘ L) 0 =
      mfderiv 𝓘(ℝ,E2) JFour (g ∘ a) 0 := hDiskGerm.mfderiv_eq
  have hDiffSphere : mfderiv 𝓘(ℝ,E2) JFour (c.symm ∘ M) 0 =
      mfderiv 𝓘(ℝ,E2) JFour (S ∘ b) 0 := hSphereGerm.mfderiv_eq
  refine ⟨G, c₀,r,hSrc,hCenter,hSubS,hSubT,hSame,hSameInv,hr,hTarget,hDisk,hSphere,
    hcInv,hκinv,hκt,?_ ,?_⟩
  · intro w
    have hLeft := mfderiv_comp_apply (0 : E2) hcDL hLD w
    have hRight := mfderiv_comp_apply (0 : E2) (hg.mdifferentiableAt (by simp))
      (haSm.mdifferentiableAt (by simp)) w
    rw [map_zero,hL'] at hLeft
    rw [hDa,ha0] at hRight
    exact hLeft.symm.trans ((DFunLike.congr_fun hDiffDisk w).trans hRight)
  · intro w
    have hLeft := mfderiv_comp_apply (0 : E2) hcDM hMD w
    have hRight := mfderiv_comp_apply (0 : E2) (hS.mdifferentiableAt (by simp)) hbD w
    rw [map_zero,hM'] at hLeft
    rw [hDb,hb0] at hRight
    exact hLeft.symm.trans ((DFunLike.congr_fun hDiffSphere w).trans hRight)

end Poincare4D.ActualNativeWhitneyCornerAxisAnchor
#print axioms Poincare4D.ActualNativeWhitneyCornerAxisAnchor.nativeWhitneyCornerAxisAnchorTarget_holds
