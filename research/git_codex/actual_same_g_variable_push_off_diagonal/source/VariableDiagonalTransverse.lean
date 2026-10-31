import VariableDiagonalCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffDiagonal
open Set Function Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersionSelfPairs ActualNormalTransition ActualDoublePointNormalForm
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling ActualSameGPushOffNativeSign

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  (G : CompatiblePlumbingData cap unitDisk P)

/-- This is the actual native difference, with BOTH original tangent transports.
Its expression follows from the real variable map derivative, not a model input. -/
theorem variable_native_difference (hfree : G.jets.free.H=G.H)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk)
    (hh : DifferentiableAt ℝ h z) (h0 : h z=0) (p : Ambient) :
    nativeDifference cap (variablePush G h) z z (cap z) rfl
      (variable_physical G h z hz h0) p=
    (actualFreeJet G z hz).val (p.1-p.2,-(fderiv ℝ h z p.2)) := by
  unfold nativeDifference
  change tangentTransport (rfl : cap z=cap z) (mfderiv IPlane JFour cap z p.1)-
    tangentTransport (variable_physical G h z hz h0)
      (mfderiv IPlane JFour (variablePush G h) z p.2)=_
  rw [transport_apply,variable_native_derivative G hfree h z hz hh h0 p.2,
    ←(actualFreeJet G z hz).property.2 p.1,←map_sub]
  apply congrArg (actualFreeJet G z hz).val
  ext <;> simp

theorem variable_transverse_iff_surjective (hfree : G.jets.free.H=G.H)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk)
    (hh : DifferentiableAt ℝ h z) (h0 : h z=0) :
    actualDiagonalTransverse G h z (variable_physical G h z hz h0) ↔
      Surjective (fderiv ℝ h z) := by
  let E := (actualFreeJet G z hz).val
  constructor
  · intro hs w
    obtain ⟨p,hp⟩ := hs (E (0,-w))
    have he : E (p.1-p.2,-(fderiv ℝ h z p.2))=E (0,-w) :=
      (variable_native_difference G hfree h z hz hh h0 p).symm.trans hp
    have hn := congrArg Prod.snd (E.injective he)
    exact ⟨p.2,neg_injective hn⟩
  · intro hs v
    let q : Ambient := E.symm v
    obtain ⟨t,ht⟩ := hs (-q.2)
    refine ⟨(q.1+t,t),?_⟩
    rw [variable_native_difference G hfree h z hz hh h0]
    have hpair : ((q.1+t)-t,-(fderiv ℝ h z t))=q := by
      ext <;> simp [ht]
    rw [hpair]
    exact E.apply_symm_apply v

theorem native_surjective_iff_det (A : ℂ →L[ℝ] ℂ) :
    Surjective A ↔ LinearMap.det A.toLinearMap≠0 := by
  constructor
  · intro hs
    have hi : Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr hs
    let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩
    exact e.isUnit_det'.ne_zero
  · intro hd
    have hk : A.toLinearMap.ker=⊥ := by
      by_contra hn
      exact hd (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
    exact LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)

theorem variable_transverse_iff_det (hfree : G.jets.free.H=G.H)
    (h : ℂ → ℂ) (z : ℂ) (hz : z∈unitDisk)
    (hh : DifferentiableAt ℝ h z) (h0 : h z=0) :
    actualDiagonalTransverse G h z (variable_physical G h z hz h0) ↔
      LinearMap.det (fderiv ℝ h z).toLinearMap≠0 :=
  (variable_transverse_iff_surjective G hfree h z hz hh h0).trans
    (native_surjective_iff_det (fderiv ℝ h z))

end Poincare4D.ActualSameGVariablePushOffDiagonal
#print axioms Poincare4D.ActualSameGVariablePushOffDiagonal.variable_transverse_iff_det
