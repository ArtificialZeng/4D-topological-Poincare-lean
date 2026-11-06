import NativeWhitneyMiddleTubeChartLiteral
import SameGInjectiveLocalChart

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyMiddleTubeChart
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalResidualNormalTubes

theorem nativeWhitneyMiddleTubeChartTarget_holds : nativeWhitneyMiddleTubeChartTarget := by
  intro X _ _ _ _ d S K W U ρ F D hW hWD hρ hρD A
  have hSub : A ⊆ D.base ×ˢ ball (0:ℂ) D.radius :=
    fun _ hp => ⟨hWD hp.1,ball_subset_ball hρD hp.2⟩
  have hLocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ F.H A :=
    fun p => D.local_diffeomorph ⟨p.val,hSub p.property⟩
  have hInj : InjOn F.H A :=
    (injOn_iff_injective.mpr D.open_embedding.injective).mono hSub
  obtain ⟨Φ,hSource,hTarget,hMap⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
      (hW.prod isOpen_ball) hLocal hInj
  have hzSrc : ∀ z ∈ W, (z,0) ∈ Φ.source := by
    intro z hz
    rw [hSource]
    exact ⟨hz,mem_ball_self hρ⟩
  have hRead : ∀ z ∈ W, Φ (z,0) = d z := by
    intro z hz
    exact (congrFun hMap (z,0)).trans (D.zero z (hWD hz))
  refine ⟨Φ,hSource,hTarget,hMap,?_,?_⟩
  · intro z hz
    refine ⟨hRead z hz,?_⟩
    rw [←hRead z hz]
    exact Φ.left_inv (hzSrc z hz)
  · intro z hz v
    obtain ⟨_basis,_hBasis,L,hL,hHoriz,_hVert⟩ := D.jet z (hWD hz)
    let B := (show Φ.toOpenPartialHomeomorph.MDifferentiable (IPlane.prod IPlane) JFour from
      ⟨Φ.contMDiffOn.mdifferentiableOn (by simp),
        Φ.symm.contMDiffOn.mdifferentiableOn (by simp)⟩).mfderiv (hzSrc z hz)
    have hFwd : mfderiv (IPlane.prod IPlane) JFour Φ (z,0) = L.toContinuousLinearMap := by
      rw [hMap,hL]
    have hBL : B = L := by
      ext u
      exact DFunLike.congr_fun hFwd u
    have hInverse :
        mfderiv JFour (IPlane.prod IPlane) Φ.symm (d z) v = L.symm v := by
      rw [←hRead z hz]
      exact congrArg (fun E => E.symm v) hBL
    rw [hInverse]
    constructor
    · intro hn
      refine ⟨(L.symm v).1,?_⟩
      have hPair : ((L.symm v).1, (0 : ℂ)) = L.symm v := Prod.ext rfl hn.symm
      exact (hHoriz (L.symm v).1).symm.trans
        ((congrArg (fun p : ℂ × ℂ => L p) hPair).trans (L.apply_symm_apply v))
    · rintro ⟨u,rfl⟩
      change (L.symm (mfderiv IPlane JFour d z u)).2 = 0
      calc
        _ = (L.symm (L (u,0))).2 :=
          congrArg (fun q => (L.symm q).2) (hHoriz u).symm
        _ = 0 := congrArg Prod.snd (L.symm_apply_apply (u,0))

end Poincare4D.ActualNativeWhitneyMiddleTubeChart
#print axioms Poincare4D.ActualNativeWhitneyMiddleTubeChart.nativeWhitneyMiddleTubeChartTarget_holds
