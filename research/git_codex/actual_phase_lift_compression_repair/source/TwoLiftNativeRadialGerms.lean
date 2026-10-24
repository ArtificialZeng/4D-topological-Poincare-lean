import TwoLiftRadialReadout
import TwoLiftNormalDiskGeometry

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The radius functions are read in the ACTUAL original chart. -/
def chartRadialSq (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (x : X) : ℝ × ℝ :=
  radialSq (c.symm x)

theorem chartRadialSq_mdifferentiable (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    {x : X} (hx : x∈c.target) :
    MDifferentiableAt JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) x := by
  exact radialSq_smooth.contMDiff.mdifferentiableAt (by simp) |>.comp x
    (c.symm.mdifferentiableAt (by simp) hx)

theorem originalRadialDisk_mdifferentiable
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (u β : Circle) (hz : ((u:ℂ),-(β:ℂ))∈c.source) :
    MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour (originalRadialDisk c u β) 0 := by
  have h0 : radialNormalDisk u β (0:ℝ × ℝ).1 (0:ℝ × ℝ).2∈c.source := by
    simpa only [Prod.fst_zero,Prod.snd_zero,radialNormalDisk_zero] using hz
  exact (c.mdifferentiableAt (by simp) h0).comp (f := fun z : ℝ × ℝ => radialNormalDisk u β z.1 z.2) 0
    ((radialNormalDisk_smooth u β).contMDiff.mdifferentiableAt (by simp))

theorem radial_disk_readout_germ
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (u β : Circle) (hz : ((u:ℂ),-(β:ℂ))∈c.source) :
    (chartRadialSq c ∘ originalRadialDisk c u β) =ᶠ[𝓝 0]
      (fun z : ℝ × ℝ=>((1+z.1)^2,(1+z.2)^2)) := by
  have h0 : radialNormalDisk u β (0:ℝ × ℝ).1 (0:ℝ × ℝ).2∈c.source := by
    simpa only [Prod.fst_zero,Prod.snd_zero,radialNormalDisk_zero] using hz
  have hn:=((radialNormalDisk_smooth u β).continuous.tendsto 0).eventually
    (c.open_source.mem_nhds h0)
  filter_upwards [hn] with z hz'
  change radialSq (c.symm (c (radialNormalDisk u β z.1 z.2)))=_
  have hback : c.symm (c (radialNormalDisk u β z.1 z.2))=radialNormalDisk u β z.1 z.2 := c.left_inv hz'
  exact (congrArg radialSq hback).trans (radialSq_disk u β z)

/-- A genuine neighbourhood of the original sphere point has both chart radii
identically one. No conclusion is drawn from an isolated intersection alone. -/
theorem sphere_radial_readout_germ
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (S : CellBoundary 3→X)
    {a R : ℝ} (hR : 0<R) (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (θ : ℝ→ℝ)
    (hmid : ∀ p : CellBoundary 3,|CompressionSphere.sh p|≤a →
      S p=c ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p))))
    (p : CellBoundary 3) (hp : |CompressionSphere.sh p|<a) :
    chartRadialSq c ∘ S =ᶠ[𝓝 p] (fun _=>(1,1)) := by
  have hO : IsOpen {q : CellBoundary 3 | |CompressionSphere.sh q|<a}:=
    isOpen_lt compression_sh_smooth.continuous.abs continuous_const
  filter_upwards [hO.mem_nhds hp] with q hq
  have hz : ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q)))∈c.source := by
    apply hsrc
    constructor <;> simpa only [Circle.norm_coe,norm_mul,phase_norm,one_mul,sub_self,abs_zero] using hR
  change radialSq (c.symm (S q))=(1,1)
  rw [hmid q hq.le]
  have hback : c.symm (c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q))))=
      ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q))) := c.left_inv hz
  exact (congrArg radialSq hback).trans (radialSq_central _ β _)
end Poincare4D.ActualPhaseLiftCompression
