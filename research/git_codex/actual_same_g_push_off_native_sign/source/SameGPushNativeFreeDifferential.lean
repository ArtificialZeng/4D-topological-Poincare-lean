import SameGPushNativeCalculus

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives)

/-- Differentiate the WHOLE actual left matching on its open source, at
an arbitrary shifted original source, retaining the SAME P chart. -/
theorem native_left_G_chart_derivative (v : ℂ) (hv : ‖v‖<G.delta)
    (hz : i.val.val.1+v∈unitDisk) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (P.normal_form i).chart (cap (i.val.val.1+v))).comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ICoord JFour G.H (i.val.val.1+v,0)) =
      (G.jets.left i).change.Lambda.toContinuousLinearMap := by
  let x : ℂ := i.val.val.1
  let c := (P.normal_form i).chart
  let T : Ambient ≃L[ℝ] Ambient := (G.jets.left i).change.Lambda
  let p : Ambient := (x+v,0)
  let a : Ambient := (x,0)
  have hvC : v∈ball (0:ℂ) (P.normal_form i).radius := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using
      lt_trans hv (native_delta_lt_chart_radius G i)
  have hs : cap (x+v)∈c.source := (P.normal_form i).left_mem v hvC
  have ha : c (cap (x+v))=(v,0) := (P.normal_form i).left_axis v hvC
  have hshift : p-a=(v,0) := by
    apply Prod.ext
    · change x+v-x=v
      abel
    · change (0:ℂ)-0=0
      simp
  have haxis : T (v,0)=(v,0) := by
    change (G.jets.left i).change.Lambda (v,0)=(v,0)
    rw [(G.jets.left i).change.formula]
    simp
  have hdom : ∀ᶠ q : Ambient in 𝓝 p,
      q-a∈ball (0:ℂ) G.delta ×ˢ ball (0:ℂ) G.rho := by
    apply ((isOpen_ball.prod isOpen_ball).preimage
      (show Continuous (fun q : Ambient => q-a) from by fun_prop)).mem_nhds
    change p-a∈ball (0:ℂ) G.delta ×ˢ ball (0:ℂ) G.rho
    rw [hshift]
    exact ⟨by simpa only [mem_ball,dist_eq_norm,sub_zero] using hv,
      mem_ball_self G.rho_pos⟩
  have htar : ∀ᶠ q : Ambient in 𝓝 p, T (q-a)∈c.target := by
    apply (c.open_target.preimage
      (T.continuous.comp (show Continuous (fun q : Ambient => q-a) from by fun_prop))).mem_nhds
    change T (p-a)∈c.target
    rw [hshift,haxis,←ha]
    exact c.map_source hs
  have he : (c ∘ G.H)=ᶠ[𝓝 p] (fun q : Ambient => T (q-a)) := by
    filter_upwards [hdom,htar] with q hq ht
    have hsub : q-a=(q.1-x,q.2) := by
      ext <;> simp [a]
    rw [hsub] at hq ht ⊢
    have hm := G.left_matches i (q.1-x) hq.1 q.2 hq.2
    have hx : x+(q.1-x)=q.1 := by abel
    change G.H (x+(q.1-x),q.2)=_ at hm
    rw [hx] at hm
    change c (G.H (q.1,q.2))=_
    rw [hm]
    change c (c.symm (T (q.1-x,q.2)))=T (q.1-x,q.2)
    exact c.toOpenPartialHomeomorph.right_inv ht
  have hp : G.H p∈c.source := by
    change G.H (x+v,0)∈c.source
    rw [G.zero _ (G.source_sub hz)]
    exact hs
  have hG : MDifferentiableAt ICoord JFour G.H p :=
    native_G_mdiff G p (G.source_sub hz) (mem_ball_self G.rho_pos)
  have hd := native_chart_derivative G.H p c hG hp T.toContinuousLinearMap
    ((native_shifted_linear_hasFDeriv T a p).congr_of_eventuallyEq he)
  have hzero : G.H p=cap (x+v) := G.zero _ (G.source_sub hz)
  rw [hzero] at hd
  exact hd

/-- Differentiate the WHOLE actual right matching on its open source, at
an arbitrary shifted original source, retaining the SAME P chart. -/
theorem native_right_G_chart_derivative (v : ℂ) (hv : ‖v‖<G.delta)
    (hz : i.val.val.2+v∈unitDisk) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (P.normal_form i).chart (cap (i.val.val.2+v))).comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv ICoord JFour G.H (i.val.val.2+v,0)) =
      ((G.jets.right i).change.Lambda.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ)).toContinuousLinearMap := by
  let x : ℂ := i.val.val.2
  let c := (P.normal_form i).chart
  let T : Ambient ≃L[ℝ] Ambient := ((G.jets.right i).change.Lambda.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ))
  let p : Ambient := (x+v,0)
  let a : Ambient := (x,0)
  have hvC : v∈ball (0:ℂ) (P.normal_form i).radius := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using
      lt_trans hv (native_delta_lt_chart_radius G i)
  have hs : cap (x+v)∈c.source := (P.normal_form i).right_mem v hvC
  have ha : c (cap (x+v))=(0,v) := (P.normal_form i).right_axis v hvC
  have hshift : p-a=(v,0) := by
    apply Prod.ext
    · change x+v-x=v
      abel
    · change (0:ℂ)-0=0
      simp
  have haxis : T (v,0)=(0,v) := by
    change (((G.jets.right i).change.Lambda (v,0)).2,
      ((G.jets.right i).change.Lambda (v,0)).1)=(0,v)
    rw [(G.jets.right i).change.formula]
    simp
  have hdom : ∀ᶠ q : Ambient in 𝓝 p,
      q-a∈ball (0:ℂ) G.delta ×ˢ ball (0:ℂ) G.rho := by
    apply ((isOpen_ball.prod isOpen_ball).preimage
      (show Continuous (fun q : Ambient => q-a) from by fun_prop)).mem_nhds
    change p-a∈ball (0:ℂ) G.delta ×ˢ ball (0:ℂ) G.rho
    rw [hshift]
    exact ⟨by simpa only [mem_ball,dist_eq_norm,sub_zero] using hv,
      mem_ball_self G.rho_pos⟩
  have htar : ∀ᶠ q : Ambient in 𝓝 p, T (q-a)∈c.target := by
    apply (c.open_target.preimage
      (T.continuous.comp (show Continuous (fun q : Ambient => q-a) from by fun_prop))).mem_nhds
    change T (p-a)∈c.target
    rw [hshift,haxis,←ha]
    exact c.map_source hs
  have he : (c ∘ G.H)=ᶠ[𝓝 p] (fun q : Ambient => T (q-a)) := by
    filter_upwards [hdom,htar] with q hq ht
    have hsub : q-a=(q.1-x,q.2) := by
      ext <;> simp [a]
    rw [hsub] at hq ht ⊢
    have hm := G.right_matches i (q.1-x) hq.1 q.2 hq.2
    have hx : x+(q.1-x)=q.1 := by abel
    change G.H (x+(q.1-x),q.2)=_ at hm
    rw [hx] at hm
    change c (G.H (q.1,q.2))=_
    rw [hm]
    change c (c.symm (T (q.1-x,q.2)))=T (q.1-x,q.2)
    exact c.toOpenPartialHomeomorph.right_inv ht
  have hp : G.H p∈c.source := by
    change G.H (x+v,0)∈c.source
    rw [G.zero _ (G.source_sub hz)]
    exact hs
  have hG : MDifferentiableAt ICoord JFour G.H p :=
    native_G_mdiff G p (G.source_sub hz) (mem_ball_self G.rho_pos)
  have hd := native_chart_derivative G.H p c hG hp T.toContinuousLinearMap
    ((native_shifted_linear_hasFDeriv T a p).congr_of_eventuallyEq he)
  have hzero : G.H p=cap (x+v) := G.zero _ (G.source_sub hz)
  rw [hzero] at hd
  exact hd

/-- The chosen actual split has the SAME realized native derivative. -/
theorem native_freeJet_actual (hfree : G.jets.free.H=G.H) (z : ℂ) (hz : z∈unitDisk) :
    (actualFreeJet G z hz).val.toContinuousLinearMap =
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv ICoord JFour G.H (z,0)) := by
  have hmap := congrArg (fun F : Ambient → X =>
    (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour F (z,0))) hfree
  exact (actualFreeJet G z hz).property.1.trans
    (hmap.trans (native_product_mfderiv G.H (z,0)))

theorem native_left_free_chart (hfree : G.jets.free.H=G.H)
    (v : ℂ) (hv : ‖v‖<G.delta) (hz : i.val.val.1+v∈unitDisk) (w : Ambient) :
    (mfderiv JFour ICoord (P.normal_form i).chart (cap (i.val.val.1+v)))
      ((actualFreeJet G (i.val.val.1+v) hz).val w)=(G.jets.left i).change.Lambda w := by
  have h := congrArg (fun A : Ambient →L[ℝ] Ambient => A w)
    (native_left_G_chart_derivative G i v hv hz)
  rw [←native_freeJet_actual G hfree _ hz] at h
  exact h

theorem native_right_free_chart (hfree : G.jets.free.H=G.H)
    (v : ℂ) (hv : ‖v‖<G.delta) (hz : i.val.val.2+v∈unitDisk) (w : Ambient) :
    (mfderiv JFour ICoord (P.normal_form i).chart (cap (i.val.val.2+v)))
      ((actualFreeJet G (i.val.val.2+v) hz).val w)=
      (((G.jets.right i).change.Lambda w).2,((G.jets.right i).change.Lambda w).1) := by
  have h := congrArg (fun A : Ambient →L[ℝ] Ambient => A w)
    (native_right_G_chart_derivative G i v hv hz)
  rw [←native_freeJet_actual G hfree _ hz] at h
  exact h

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_left_free_chart
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_right_free_chart
