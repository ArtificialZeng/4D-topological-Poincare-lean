import JointCollarGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ActualIncomingImmersedCap
variable {X:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]
  (c:PartialDiffeomorph ICoord JFour Ambient X ∞)
  {R ε:ℝ} (hR:0<R) (hε:0<ε) (hεR:ε<R)
  (hsrc:NativeImmersedCap.annulus R⊆c.source) (β:Circle) (d:ℂ→X)

include hR hε hεR hsrc in
theorem plateau_argument_mem (t:ℝ) {z:ℂ} (hz:z∈compactSourceCollar (ε/4)) :
    (z,(β:ℂ)*phase t)∈c.source := by
  apply hsrc
  refine ⟨?_,?_⟩
  · change |‖z‖-1|≤ε/4 at hz
    linarith
  · simp [hR]

include hR hε hεR hsrc in
theorem jointCap_collar_injective (t:ℝ) :
    InjOn (fun z=>jointCap c d ε β (t,z)) (compactSourceCollar (ε/4)) := by
  intro z hz w hw hzw
  dsimp only at hzw
  rw [jointCap_plateau c hε β d t hz,jointCap_plateau c hε β d t hw] at hzw
  exact congrArg Prod.fst (c.toPartialEquiv.injOn
    (plateau_argument_mem c hR hε hεR hsrc β t hz)
    (plateau_argument_mem c hR hε hεR hsrc β t hw) hzw)

include hR hε hεR hsrc in
theorem jointCap_two_collars_disjoint {δ:ℝ} (hδ:0<δ) (hδπ:δ<Real.pi) :
    Disjoint ((fun z=>jointCap c d ε β (δ,z)) '' compactSourceCollar (ε/4))
      ((fun z=>jointCap c d ε β (2*Real.pi-δ,z)) '' compactSourceCollar (ε/4)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨z,hz,rfl⟩ ⟨w,hw,hwe⟩
  dsimp only at hwe
  rw [jointCap_plateau c hε β d δ hz,
    jointCap_plateau c hε β d (2*Real.pi-δ) hw] at hwe
  have hh := c.toPartialEquiv.injOn
    (plateau_argument_mem c hR hε hεR hsrc β (2*Real.pi-δ) hw)
    (plateau_argument_mem c hR hε hεR hsrc β δ hz) hwe
  have hs:(β:ℂ)*phase (2*Real.pi-δ)=(β:ℂ)*phase δ := congrArg Prod.snd hh
  exact phase_separated hδ hδπ (mul_left_cancel₀ β.coe_ne_zero hs).symm

/-- Full first leaf, including every transition point and both closed collar rims. -/
theorem jointCollarTarget_holds : jointCollarTarget := by
  intro X _ _ _ c R ε hR hε hεR hsmall hsrc β d hd hrank hcol
  exact ⟨jointCap_smooth c hR hε hεR hsmall hsrc β d hcol hd,
    (fun t z hz=>jointCap_rank c hR hε hεR hsmall hsrc β d hcol hrank t hz),
    (fun z=>jointCap_initial c β d hcol z),
    (fun t z hz=>jointCap_fixed c hε β d hcol hz),
    (fun t z hz=>jointCap_plateau c hε β d t hz),
    (fun t=>jointCap_collar_injective c hR hε hεR hsrc β d t),
    (fun δ hδ hδπ=>jointCap_two_collars_disjoint c hR hε hεR hsrc β d hδ hδπ)⟩
end Poincare4D.ActualIncomingJointCollar
#print axioms Poincare4D.ActualIncomingJointCollar.jointCollarTarget_holds
