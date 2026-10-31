import SameGPushNativeRooms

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

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Chain rule for an actual chart, with a proved ordinary coordinate derivative. -/
theorem native_chart_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → X) (p : E) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hF : MDifferentiableAt 𝓘(ℝ,E) JFour F p) (hp : F p∈c.source)
    (L : E →L[ℝ] Ambient) (h : HasFDerivAt (c ∘ F) L p) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (F p)).comp
      (show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour F p)=L := by
  have hc := c.mdifferentiableAt (by simp) hp
  have hm := mfderiv_comp p hc hF
  have hn : (show E →L[ℝ] Ambient from mfderiv 𝓘(ℝ,E) ICoord (c ∘ F) p)=
      fderiv ℝ (c ∘ F) p := by
    rw [mfderiv_eq_fderiv]
    rfl
  exact hm.symm.trans (hn.trans h.fderiv)

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem native_product_mfderiv (F : Ambient → X) (p : Ambient) :
    (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour F p)=
    (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv ICoord JFour F p) := by
  unfold IPlane
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]

variable {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  (G : CompatiblePlumbingData cap unitDisk P)

theorem native_G_mdiff (p : Ambient) (hp : p.1∈G.Omega)
    (hn : p.2∈ball (0:ℂ) G.rho) : MDifferentiableAt ICoord JFour G.H p := by
  have h := (G.smooth.contMDiffAt
    ((G.open_Omega.prod isOpen_ball).mem_nhds (show p∈G.Omega ×ˢ ball (0:ℂ) G.rho from ⟨hp,hn⟩))).mdifferentiableAt (by simp)
  unfold IPlane at h
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at h
  exact h

theorem native_leftPush_mdiff (i : P.representatives) (δ u : ℂ)
    (hu : u∈ball (0:ℂ) G.delta) (hδ : δ∈ball (0:ℂ) G.rho) :
    MDifferentiableAt IPlane JFour (leftPush G i δ) u := by
  have hx : i.val.val.1+u∈G.Omega := G.left_source_room i ⟨u,hu,rfl⟩
  have hG := native_G_mdiff G (i.val.val.1+u,δ) hx hδ
  have hsC : ContDiff ℝ ∞ (fun t : ℂ => (i.val.val.1+t,δ)) := by fun_prop
  have hs : ContMDiff IPlane ICoord ∞ (fun t : ℂ => (i.val.val.1+t,δ)) := hsC.contMDiff
  exact hG.comp u (hs.mdifferentiableAt (by simp))

theorem native_rightPush_mdiff (i : P.representatives) (δ u : ℂ)
    (hu : u∈ball (0:ℂ) G.delta) (hδ : δ∈ball (0:ℂ) G.rho) :
    MDifferentiableAt IPlane JFour (rightPush G i δ) u := by
  have hy : i.val.val.2+u∈G.Omega := G.right_source_room i ⟨u,hu,rfl⟩
  have hG := native_G_mdiff G (i.val.val.2+u,δ) hy hδ
  have hsC : ContDiff ℝ ∞ (fun t : ℂ => (i.val.val.2+t,δ)) := by fun_prop
  have hs : ContMDiff IPlane ICoord ∞ (fun t : ℂ => (i.val.val.2+t,δ)) := hsC.contMDiff
  exact hG.comp u (hs.mdifferentiableAt (by simp))

theorem native_shifted_linear_hasFDeriv (T : Ambient ≃L[ℝ] Ambient)
    (b p : Ambient) : HasFDerivAt (fun q : Ambient => T (q-b)) T.toContinuousLinearMap p := by
  have hT : HasFDerivAt T T.toContinuousLinearMap p := T.hasFDerivAt
  simpa only [map_sub] using hT.sub_const (T b)

theorem native_left_affine_hasFDeriv (a b u : ℂ) :
    HasFDerivAt (fun t : ℂ => (t+a,b)) (ContinuousLinearMap.inl ℝ ℂ ℂ) u := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) u).add_const a).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) b u)

theorem native_right_affine_hasFDeriv (a b u : ℂ) :
    HasFDerivAt (fun t : ℂ => (b,t+a)) (ContinuousLinearMap.inr ℝ ℂ ℂ) u := by
  exact (hasFDerivAt_const (𝕜 := ℝ) b u).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) u).add_const a)

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_chart_derivative
#print axioms Poincare4D.ActualSameGPushOffNativeSign.native_G_mdiff
