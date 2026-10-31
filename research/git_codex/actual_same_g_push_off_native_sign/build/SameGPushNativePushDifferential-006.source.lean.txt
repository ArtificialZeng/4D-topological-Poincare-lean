import SameGPushNativePlaneCalculus

noncomputable section
set_option autoImplicit false
set_option pp.explicit true
set_option pp.universes true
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
  (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives) (δ : ℂ)

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- A real equality of physical points transports the actual chart derivative.
The proof is equality elimination, retaining the tangent-fiber map. -/
theorem native_chart_transport
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (p q : X) (h : p=q)
    (v : TangentSpace JFour p) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c q)
      (tangentTransport h v)=
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c p) v := by
  cases h
  rfl

/-- Actual push derivative at the actual shifted intersection, transported
to the ORIGINAL cap point before reading in the SAME physical P chart. -/
theorem native_left_push_chart (hδ : NativePushBounds G i δ) (w : ℂ) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (P.normal_form i).chart (cap (leftBase G i δ)))
      (tangentTransport (native_left_eq G i δ hδ)
        (mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ) w))=(w,0) := by
  let c := (P.normal_form i).chart
  let φ : ℂ → Ambient := fun u => (u+(G.jets.left i).change.A δ,(G.jets.left i).change.B δ)
  have hu : leftOffset G i δ∈ball (0:ℂ) G.delta := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.left_source
  have hw : δ∈ball (0:ℂ) G.rho := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.normal
  have hcenter : φ (leftOffset G i δ)=(0,(G.jets.left i).change.B δ) := by
    simp [φ,leftOffset]
  have ht0 : φ (leftOffset G i δ)∈c.target := by
    rw [hcenter,←native_left_chart G i δ hδ]
    exact c.map_source (native_left_chart_source G i δ hδ)
  have htar : ∀ᶠ u : ℂ in 𝓝 (leftOffset G i δ), φ u∈c.target :=
    (c.open_target.preimage (show Continuous φ from by fun_prop)).mem_nhds ht0
  have he : (c ∘ leftPush G i δ)=ᶠ[𝓝 (leftOffset G i δ)] φ := by
    filter_upwards [isOpen_ball.mem_nhds hu,htar] with u huu hut
    change c (G.H (i.val.val.1+u,δ))=φ u
    rw [G.left_matches i u huu δ hw]
    change c (c.symm ((G.jets.left i).change.Lambda (u,δ)))=φ u
    rw [(G.jets.left i).change.formula]
    change c (c.symm (φ u))=φ u
    exact c.toOpenPartialHomeomorph.right_inv hut
  have hs : leftPush G i δ (leftOffset G i δ)∈c.source := by
    rw [native_left_eq G i δ hδ]
    exact native_left_chart_source G i δ hδ
  have hf : HasFDerivAt (c ∘ leftPush G i δ) (ContinuousLinearMap.inl ℝ ℂ ℂ)
      (leftOffset G i δ) :=
    (native_left_affine_hasFDeriv ((G.jets.left i).change.A δ)
      ((G.jets.left i).change.B δ) (leftOffset G i δ)).congr_of_eventuallyEq he
  have hd := native_plane_chart_derivative (leftPush G i δ) (leftOffset G i δ) c
    (native_leftPush_mdiff G i δ _ hu hw) hs (ContinuousLinearMap.inl ℝ ℂ ℂ) hf
  have hv := congrArg (fun A : ℂ →L[ℝ] Ambient => A w) hd
  calc
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (P.normal_form i).chart (cap (leftBase G i δ)))
        (tangentTransport (native_left_eq G i δ hδ)
          (mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ) w)) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
        mfderiv JFour ICoord (P.normal_form i).chart (leftPush G i δ (leftOffset G i δ)))
          (mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ) w) :=
      native_chart_transport (P.normal_form i).chart _ _ (native_left_eq G i δ hδ) _
    _ = (w,0) := by
      dsimp only [c,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] at hv
      exact hv

/-- Actual push derivative at the actual shifted intersection, transported
to the ORIGINAL cap point before reading in the SAME physical P chart. -/
theorem native_right_push_chart (hδ : NativePushBounds G i δ) (w : ℂ) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (P.normal_form i).chart (cap (rightBase G i δ)))
      (tangentTransport (native_right_eq G i δ hδ)
        (mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ) w))=(0,w) := by
  let c := (P.normal_form i).chart
  let φ : ℂ → Ambient := fun u => ((G.jets.right i).change.B δ,u+(G.jets.right i).change.A δ)
  have hu : rightOffset G i δ∈ball (0:ℂ) G.delta := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.right_source
  have hw : δ∈ball (0:ℂ) G.rho := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hδ.normal
  have hcenter : φ (rightOffset G i δ)=((G.jets.right i).change.B δ,0) := by
    simp [φ,rightOffset]
  have ht0 : φ (rightOffset G i δ)∈c.target := by
    rw [hcenter,←native_right_chart G i δ hδ]
    exact c.map_source (native_right_chart_source G i δ hδ)
  have htar : ∀ᶠ u : ℂ in 𝓝 (rightOffset G i δ), φ u∈c.target :=
    (c.open_target.preimage (show Continuous φ from by fun_prop)).mem_nhds ht0
  have he : (c ∘ rightPush G i δ)=ᶠ[𝓝 (rightOffset G i δ)] φ := by
    filter_upwards [isOpen_ball.mem_nhds hu,htar] with u huu hut
    change c (G.H (i.val.val.2+u,δ))=φ u
    rw [G.right_matches i u huu δ hw]
    change c (c.symm (((G.jets.right i).change.Lambda (u,δ)).2,
      ((G.jets.right i).change.Lambda (u,δ)).1))=φ u
    rw [(G.jets.right i).change.formula]
    change c (c.symm (φ u))=φ u
    exact c.toOpenPartialHomeomorph.right_inv hut
  have hs : rightPush G i δ (rightOffset G i δ)∈c.source := by
    rw [native_right_eq G i δ hδ]
    exact native_right_chart_source G i δ hδ
  have hf : HasFDerivAt (c ∘ rightPush G i δ) (ContinuousLinearMap.inr ℝ ℂ ℂ)
      (rightOffset G i δ) :=
    (native_right_affine_hasFDeriv ((G.jets.right i).change.A δ)
      ((G.jets.right i).change.B δ) (rightOffset G i δ)).congr_of_eventuallyEq he
  have hd := native_plane_chart_derivative (rightPush G i δ) (rightOffset G i δ) c
    (native_rightPush_mdiff G i δ _ hu hw) hs (ContinuousLinearMap.inr ℝ ℂ ℂ) hf
  have hv := congrArg (fun A : ℂ →L[ℝ] Ambient => A w) hd
  calc
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (P.normal_form i).chart (cap (rightBase G i δ)))
        (tangentTransport (native_right_eq G i δ hδ)
          (mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ) w)) =
      (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
        mfderiv JFour ICoord (P.normal_form i).chart (rightPush G i δ (rightOffset G i δ)))
          (mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ) w) :=
      native_chart_transport (P.normal_form i).chart _ _ (native_right_eq G i δ hδ) _
    _ = (0,w) := by
      dsimp only [c,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] at hv
      exact hv

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_left_push_chart
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_right_push_chart
