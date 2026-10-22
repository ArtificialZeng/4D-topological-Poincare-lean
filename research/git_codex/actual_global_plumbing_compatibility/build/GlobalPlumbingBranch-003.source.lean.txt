import GlobalPlumbingLinear

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingCompatibility
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- CP1's actual branch producer: compute the shear from the actual global
native jet in THIS chart, then produce a positive actual smooth local room. -/
theorem actual_branch_jet (hd : ContMDiff IPlane JFour ∞ d)
    (F : FreeImmersion d S) (x : ℂ) (hx : x∈F.Omega)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (r : ℝ) (hr : 0<r)
    (hm : ∀ u∈ball (0:ℂ) r, d (x+u)∈c.source)
    (ha : ∀ u∈ball (0:ℂ) r, c (d (x+u))=(u,0))
    (hinverse : ∀ u∈ball (0:ℂ) r, c.symm (u,0)=d (x+u)) :
    Nonempty (BranchJet F.H d x (c.symm : Ambient → X)) := by
  have hz : (0:ℂ)∈ball 0 r := mem_ball_self hr
  have hs : d x∈c.source := by simpa only [add_zero] using hm 0 hz
  have haxis : c (d x)=(0,0) := by simpa only [add_zero] using ha 0 hz
  let D := (chartMDifferentiable c).mfderiv hs
  obtain ⟨b,hb,L,hLH,hLa,hLw⟩ := F.jets x hx
  let M : Ambient ≃L[ℝ] Ambient := L.trans D
  have hder : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord c (d x)).comp (mfderiv IPlane JFour d x)=
      ContinuousLinearMap.inl ℝ ℂ ℂ := by
    have h0 := original_axis_derivative hd c hm ha hz
    have hc0 := mfderiv_congr_point (I:=JFour) (I':=ICoord) (f:=c) (congrArg d (add_zero x))
    have hd0 := mfderiv_congr_point (I:=IPlane) (I':=JFour) (f:=d) (add_zero x)
    exact (congrArg₂ (fun (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient)
      (B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) => A.comp B) hc0 hd0).symm.trans h0
  have hM : ∀ u : ℂ, M (u,0)=(u,0) := by
    intro u
    change D (L (u,0))=(u,0)
    rw [hLa]
    exact congrArg (fun A : ℂ →L[ℝ] Ambient => A u) hder
  obtain ⟨T,hTM,hTA,hTB⟩ := triangular_of_axis_fixing M hM
  have htarget : (0:Ambient)∈c.target := by
    change (0,0)∈c.target
    rw [←haxis]
    exact c.map_source hs
  have hnear : M ⁻¹' c.target∈𝓝 (0:Ambient) :=
    M.continuous.continuousAt (by simpa only [map_zero] using c.open_target.mem_nhds htarget)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp hnear
  let δ : ℝ := min ε (r/2)
  have hδ : 0<δ := lt_min hε (half_pos hr)
  have hδε : δ≤ε := min_le_left _ _
  have hδr : δ<r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  have hmaps : MapsTo (T.Lambda : Ambient → Ambient)
      (ball (0:ℂ) δ ×ˢ ball (0:ℂ) δ) c.target := by
    intro p hp
    rw [hTM]
    apply hεsub
    change max (dist p.1 0) (dist p.2 0)<ε
    exact max_lt (lt_of_lt_of_le hp.1 hδε) (lt_of_lt_of_le hp.2 hδε)
  have hsm : ContMDiffOn ICoord JFour ∞ (c.symm ∘ T.Lambda)
      (ball (0:ℂ) δ ×ˢ ball (0:ℂ) δ) :=
    c.symm.contMDiffOn.comp T.Lambda.contDiff.contMDiff.contMDiffOn hmaps
  have hinv : (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ICoord JFour c.symm (c (d x)))=D.symm.toContinuousLinearMap := rfl
  rw [haxis] at hinv
  refine ⟨{
    «change» := T
    source_radius := δ
    normal_radius := δ
    source_radius_pos := hδ
    normal_radius_pos := hδ
    local_smooth := hsm
    original_axis := ?_
    center_eq := ?_
    native_full_jet := ?_
  }⟩
  · intro u hu
    rw [triangular_axis]
    exact hinverse u (lt_trans hu hδr)
  · rw [triangular_axis]
    exact ((by simpa only [add_zero] using hinverse 0 hz) : c.symm (0,0)=d x).trans
      (F.zero x hx).symm
  · have hT0 : T.Lambda (0,0)=(0,0) := triangular_axis T 0
    have hc : MDifferentiableAt ICoord JFour c.symm (T.Lambda (0,0)) := by
      rw [hT0]
      exact c.symm.mdifferentiableAt (by simp) htarget
    have hchain := mfderiv_comp (0,0) hc T.Lambda.mdifferentiableAt
    have hlin : (show Ambient →L[ℝ] Ambient from
        mfderiv ICoord ICoord T.Lambda (0,0))=T.Lambda.toContinuousLinearMap :=
      T.Lambda.mfderiv_eq
    have hpoint := mfderiv_congr_point (I:=ICoord) (I':=JFour) (f:=c.symm) hT0
    have hcompeq : (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ICoord JFour (c.symm ∘ T.Lambda) (0,0))=
        D.symm.toContinuousLinearMap.comp T.Lambda.toContinuousLinearMap :=
      hchain.trans (congrArg₂
        (fun (A : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4)) (B : Ambient →L[ℝ] Ambient) => A.comp B)
        (hpoint.trans hinv) hlin)
    have hequiv : D.symm.toContinuousLinearMap.comp T.Lambda.toContinuousLinearMap=
        L.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro p
      change D.symm (T.Lambda p)=L p
      rw [hTM]
      exact D.symm_apply_apply (L p)
    apply ContinuousLinearMap.ext
    intro p
    change (mfderiv ICoord JFour (c.symm ∘ T.Lambda) (0,0)) p=
      (mfderiv (IPlane.prod IPlane) JFour F.H (x,0)) p
    exact congrArg (fun A : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => A p)
      ((hcompeq.trans hequiv).trans hLH.symm)


end Poincare4D.ActualGlobalPlumbingCompatibility
