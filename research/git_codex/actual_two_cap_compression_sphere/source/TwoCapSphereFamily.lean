import TwoCapSphereGerms
import TwoCapSphereFamilyPaste

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTwoCapCompressionSphere
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open ActualPhaseLiftCompression ActualCompressionWholeImage

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Genuine JOINT parameter/angle/source continuity. The chart is used only
inside its true source; the outer region uses the actual continuous cap family. -/
theorem jointCap_family_continuous
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    {R ε : ℝ} (hR : 0<R) (hε : 0<ε) (hεR : ε<R) (hsmall : ε<1/4)
    (hsrc : NativeImmersedCap.annulus R⊆c.source) (β : Circle)
    (A : Type) [TopologicalSpace A] (d : A → ℂ → X)
    (hd : Continuous (fun q : A × ℂ=>d q.1 q.2))
    (hcol : ∀ t z, |‖z‖-1|<ε → d t z=c (z,(β:ℂ))) :
    Continuous (fun q : A × (ℝ × ℂ)=>jointCap c (d q.1) ε β q.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : |‖p.2.2‖-1|<ε
  · have hmem : turnedArgument ε β p.2∈c.source :=
      turnedArgument_mem c hR hεR hsrc β hp
    have hc : ContinuousAt c.toPartialEquiv (turnedArgument ε β p.2) :=
      ((c.contMDiffOn _ hmem).contMDiffAt (c.open_source.mem_nhds hmem)).continuousAt
    have ha : ContinuousAt (fun q : A × (ℝ × ℂ)=>turnedArgument ε β q.2) p :=
      ((turnedArgument_smooth hε hsmall β).continuous.comp continuous_snd).continuousAt
    have hO : IsOpen {q : A × (ℝ × ℂ) | |‖q.2.2‖-1|<ε} :=
      isOpen_lt (((continuous_snd.comp continuous_snd).norm.sub continuous_const).abs) continuous_const
    have heq : (fun q : A × (ℝ × ℂ)=>jointCap c (d q.1) ε β q.2) =ᶠ[𝓝 p]
        (fun q=>c.toPartialEquiv (turnedArgument ε β q.2)) := by
      filter_upwards [hO.mem_nhds hp] with q hq
      simp only [jointCap,hq,↓reduceIte]
    exact (ContinuousAt.comp (f := fun q : A × (ℝ × ℂ)=>turnedArgument ε β q.2) hc ha).congr_of_eventuallyEq heq
  · have hnot : ε/2< |‖p.2.2‖-1| := by linarith [le_of_not_gt hp]
    have hd' : ContinuousAt (fun q : A × (ℝ × ℂ)=>d q.1 q.2.2) p :=
      (hd.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousAt
    have hO : IsOpen {q : A × (ℝ × ℂ) | ε/2< |‖q.2.2‖-1|} :=
      isOpen_lt continuous_const (((continuous_snd.comp continuous_snd).norm.sub continuous_const).abs)
    have heq : (fun q : A × (ℝ × ℂ)=>jointCap c (d q.1) ε β q.2) =ᶠ[𝓝 p]
        (fun q=>d q.1 q.2.2) := by
      filter_upwards [hO.mem_nhds hnot] with q hq
      exact jointCap_fixed c hε β (d q.1) (hcol q.1) hq.le
    exact hd'.congr_of_eventuallyEq heq

/-- The actual JOINT rounded family is a composition with the SAME original
spherical sh/sxy coordinates and fixed supplied profiles. -/
theorem roundedCompression_family_continuous
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    {R ε : ℝ} (hR : 0<R) (hε : 0<ε) (hεR : ε<R) (hsmall : ε<1/4)
    (hsrc : NativeImmersedCap.annulus R⊆c.source) (β : Circle)
    (θ ell : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hell : ContDiff ℝ ∞ ell)
    (A : Type) [TopologicalSpace A] (d : A → ℂ → X)
    (hd : Continuous (fun q : A × ℂ=>d q.1 q.2))
    (hcol : ∀ t z, |‖z‖-1|<ε → d t z=c (z,(β:ℂ))) :
    Continuous (fun q : A × CellBoundary 3=>roundedCompressionMap c (d q.1) ε β θ ell q.2) := by
  have hj := jointCap_family_continuous c hR hε hεR hsmall hsrc β A d hd hcol
  have hs : Continuous (fun q : A × CellBoundary 3=>CompressionSphere.sh q.2) :=
    CompressionSphere.continuous_sh.comp continuous_snd
  have hx : Continuous (fun q : A × CellBoundary 3=>CompressionSphere.sxy q.2) :=
    CompressionSphere.continuous_sxy.comp continuous_snd
  have hp : Continuous (fun q : A × CellBoundary 3=>
      (q.1,(θ (CompressionSphere.sh q.2),ell (CompressionSphere.sh q.2) • CompressionSphere.sxy q.2))) :=
    continuous_fst.prodMk ((hθ.continuous.comp hs).prodMk ((hell.continuous.comp hs).smul hx))
  exact hj.comp hp

/-- Exact frozen family contract, supplied from genuine JOINT cap-family
continuity and the uniform-source open-hemisphere paste. -/
theorem actual_two_cap_compression_family : twoCapCompressionFamilyTarget (X:=X) := by
  intro c R ε b hR hε hεR hsmall hb hsrc β θ ell hθ hell hm A _ dl du hld hud hcl hcu
  exact two_cap_family_paste c hε hb β θ ell hm A dl du
    (roundedCompression_family_continuous c hR hε hεR hsmall hsrc β θ ell hθ hell A dl hld hcl)
    (roundedCompression_family_continuous c hR hε hεR hsmall hsrc β
      (fun h=>θ h-2*Real.pi) ell (hθ.sub contDiff_const) hell A du hud hcu)

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.jointCap_family_continuous
#print axioms Poincare4D.ActualTwoCapCompressionSphere.roundedCompression_family_continuous
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_family
