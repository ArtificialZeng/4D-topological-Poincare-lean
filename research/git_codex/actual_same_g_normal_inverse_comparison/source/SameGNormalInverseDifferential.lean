import SameGNormalInverseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGNormalInverseComparison
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualNativeNormalLinearization

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
  {M : MarkedBoundaryFrame cap c β}
  (D : NormalizedMarkedComparison cap P G c β M)

/-- A genuine inverse identity on the actual OPEN product source; no global
inverse or fixed-cut frontier identity is assumed. -/
theorem marked_inverse_comp_coordinates (p : ℂ × ℂ)
    (hp : p∈markedBoundaryAnnulus Dov.placed.placed.child.delta ×ˢ
      ball (0:ℂ) Dov.placed.placed.child.radius) :
    markedInverseCoordinates G c β (Dov.coordinates p)=p := by
  unfold markedInverseCoordinates
  rw [Dov.physical p hp]
  change ((c.toPartialEquiv.symm (c.toPartialEquiv (markedBoundaryTranslation β p))).1,
    (c.toPartialEquiv.symm (c.toPartialEquiv (markedBoundaryTranslation β p))).2-β)=p
  rw [c.toPartialEquiv.left_inv (Dov.placed.placed.child.source_valid hp)]
  ext <;> simp [markedBoundaryTranslation]

include D in
/-- Subtracting the fixed beta leaves the ENTIRE actual derivative unchanged. -/
theorem marked_inverse_hasFDeriv (u : Circle) :
    HasFDerivAt (markedInverseCoordinates G c β)
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0)) ((u:ℂ),0) := by
  have hp : ((u:ℂ),(0:ℂ))∈D.room :=
    D.whole_circle_room u (mem_ball_self D.collarRadius_pos)
  have hq := (D.room_smooth.contDiffAt (D.room_open.mem_nhds hp)).differentiableAt (by simp)
  have h := hq.hasFDerivAt.fst.prodMk (hq.hasFDerivAt.snd.sub_const β)
  have heq : ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0))).prod
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0))) =
      fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) := by
    apply ContinuousLinearMap.ext
    intro p
    exact Prod.ext rfl rfl
  rw [heq] at h
  exact h

include D in
/-- Native derivative of the actual local composition is identity, using its
true open source and eventual equality there. -/
theorem marked_inverse_native_composition (u : Circle) :
    (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0)).comp
      (fderiv ℝ Dov.coordinates ((u:ℂ),0))=ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  let O := markedBoundaryAnnulus Dov.placed.placed.child.delta
  let rho := Dov.placed.placed.child.radius
  have hu : (u:ℂ)∈O := actual_circle_in_base Dov u.property
  have hp : ((u:ℂ),(0:ℂ))∈O ×ˢ ball (0:ℂ) rho := ⟨hu,mem_ball_self Dov.placed.placed.child.radius_pos⟩
  have ho : IsOpen (O ×ˢ ball (0:ℂ) rho) := isOpen_thickening.prod isOpen_ball
  have hx := ((actual_xi_smooth Dov).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hm := marked_inverse_hasFDeriv D u
  have hm' : HasFDerivAt (markedInverseCoordinates G c β)
      (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0))
      (Dov.coordinates ((u:ℂ),0)) := by
    rw [Dov.zero (u:ℂ) hu]
    exact hm
  have hc := hm'.comp ((u:ℂ),0) hx.hasFDerivAt
  have he : (fun p : ℂ × ℂ => markedInverseCoordinates G c β (Dov.coordinates p))=ᶠ[𝓝 ((u:ℂ),0)] id := by
    filter_upwards [ho.mem_nhds hp] with p h
    exact marked_inverse_comp_coordinates Dov p h
  exact hc.unique ((hasFDerivAt_id ((u:ℂ),(0:ℂ))).congr_of_eventuallyEq he)

end Poincare4D.ActualSameGNormalInverseComparison
