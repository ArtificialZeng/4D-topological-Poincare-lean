import MarkedBoundaryFrameTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem nativeTransport_model {x y : X} (h : x=y) (v : TangentSpace JFour x) :
    (show EuclideanSpace ℝ (Fin 4) from tangentTransport h v) =
      (show EuclideanSpace ℝ (Fin 4) from v) := by
  subst y
  rfl

/-- Actual chart derivative, not an independently chosen complement. -/
def markedChartSplit (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (u : Circle) :
    (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ)) :=
  (show c.toOpenPartialHomeomorph.MDifferentiable ICoord JFour from
    ⟨c.mdifferentiableOn (by simp),c.symm.mdifferentiableOn (by simp)⟩).mfderiv (hsource u)

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem markedChartSplit_actual (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hb : ∀ u : Circle, cap (u:ℂ)=c.toPartialEquiv ((u:ℂ),β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (u : Circle) (p : ℂ × ℂ) :
    markedChartSplit cap c β hsource u p = tangentTransport (hb u).symm
      (mfderiv ICoord JFour c.toPartialEquiv ((u:ℂ),β) p) := by
  exact (nativeTransport_model (hb u).symm
    (mfderiv ICoord JFour c.toPartialEquiv ((u:ℂ),β) p)).symm

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Genuine equality germ on the OPEN original collar supplies the SAME horizontal derivative. -/
theorem markedChartSplit_horizontal (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (a : ℝ) (ha : 0<a)
    (hcol : ∀ z : ℂ, |‖z‖-1|<a → cap z=c.toPartialEquiv (z,β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (u : Circle) (v : ℂ) :
    markedChartSplit cap c β hsource u (v,0)=mfderiv IPlane JFour cap (u:ℂ) v := by
  have hu : |‖(u:ℂ)‖-1|<a := by simpa using ha
  have hopen : IsOpen {z : ℂ | |‖z‖-1|<a} :=
    isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
  have heq : cap =ᶠ[𝓝 (u:ℂ)] (fun z : ℂ => c.toPartialEquiv (z,β)) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hu) (fun z hz => hcol z hz)
  have hline : HasFDerivAt (fun z : ℂ => (z,β))
      (ContinuousLinearMap.inl ℝ ℂ ℂ) (u:ℂ) := by
    convert! (hasFDerivAt_id (u:ℂ)).prodMk (hasFDerivAt_const β (u:ℂ)) using 1
  have hlineM : ContMDiff IPlane ICoord ∞ (fun z : ℂ => (z,β)) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)
  have hlineD : mfderiv IPlane ICoord (fun z : ℂ => (z,β)) (u:ℂ) =
      ContinuousLinearMap.inl ℝ ℂ ℂ := by
    rw [mfderiv_eq_fderiv]
    exact hline.fderiv
  have hc := c.mdifferentiableAt (by simp) (hsource u)
  have hchain := mfderiv_comp (u:ℂ) hc (hlineM.mdifferentiableAt (by simp))
  rw [hlineD] at hchain
  have hdEq := heq.mfderiv_eq (I:=IPlane) (I':=JFour)
  have hD : (mfderiv IPlane JFour cap (u:ℂ) : ℂ →L[ℝ] TangentSpace JFour (cap (u:ℂ))) =
      (mfderiv ICoord JFour c.toPartialEquiv ((u:ℂ),β)).comp
        (ContinuousLinearMap.inl ℝ ℂ ℂ) := hdEq.trans hchain
  exact (congrArg (fun L => L v) hD).symm

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedChartSplit_horizontal
