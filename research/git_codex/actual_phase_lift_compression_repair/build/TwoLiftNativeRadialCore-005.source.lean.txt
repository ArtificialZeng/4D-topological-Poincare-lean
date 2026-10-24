import TwoLiftNativeRadialGerms
import TwoLiftRadialLinear

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar

/-- Native tangent transversality from the ORIGINAL chart radii and the actual
sphere immersion. No transverse-input hypothesis appears. -/
theorem native_transverse_from_central
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (S : CellBoundary 3→X)
    {a R : ℝ} (hR : 0<R) (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (u β : Circle) (θ : ℝ→ℝ)
    (hmid : ∀ q : CellBoundary 3,|CompressionSphere.sh q|≤a →
      S q=c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q))))
    (p : CellBoundary 3) (hp : |CompressionSphere.sh p|<a)
    (hSp : MDifferentiableAt 𝓘(ℝ,E2) JFour S p)
    (hSr : Injective (mfderiv 𝓘(ℝ,E2) JFour S p))
    (hhit : S p=c ((u:ℂ),-(β:ℂ))) :
    NativeNormalTransverse S (originalRadialDisk c u β) p := by
  let N:=originalRadialDisk c u β
  have hz : ((u:ℂ),-(β:ℂ))∈c.source := by
    apply hsrc
    constructor <;> simpa only [Circle.norm_coe,norm_neg,sub_self,abs_zero] using hR
  have hmeet : S p=N 0 := by
    simpa only [N,originalRadialDisk,Prod.fst_zero,Prod.snd_zero,radialNormalDisk_zero] using hhit
  have hx : S p∈c.target := by
    rw [hhit]
    exact c.toPartialEquiv.map_source hz
  have hRmd:=chartRadialSq_mdifferentiable c hx
  have hNmd:=originalRadialDisk_mdifferentiable c u β hz
  have hRNmd : MDifferentiableAt JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (N 0) := by
    rwa [←hmeet]
  let A : E2 →L[ℝ] (EuclideanSpace ℝ (Fin 4)) := mfderiv 𝓘(ℝ,E2) JFour S p
  let B : (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 4)) := mfderiv 𝓘(ℝ,ℝ × ℝ) JFour N 0
  let Q : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] (ℝ × ℝ) := mfderiv JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (S p)
  have hQA : ∀ v,Q (A v)=0 := by
    have he : Q.comp A=0 := by
      have hg : mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c ∘ S) p=0 := by
        rw [(sphere_radial_readout_germ c S hR hsrc β θ hmid p hp).mfderiv_eq]
        exact mfderiv_const (I := 𝓘(ℝ,E2)) (I' := 𝓘(ℝ,ℝ × ℝ)) (x := p) (c := (1,1))
      exact (mfderiv_comp p hRmd hSp).symm.trans hg
    intro v
    exact congrArg (fun D:E2→L[ℝ](ℝ × ℝ)=>D v) he
  have hQB : ∀ w,Q (B w)=(2:ℝ) • w := by
    have he : mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c ∘ N) 0=
        (2:ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [(radial_disk_readout_germ c u β hz).mfderiv_eq,mfderiv_eq_fderiv,
        radialPolynomial_deriv.fderiv]
      rfl
    have hc:=mfderiv_comp 0 hRNmd hNmd
    intro w
    change mfderiv JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (S p)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour N 0 w)=(2:ℝ) • w
    rw [hmeet]
    exact congrArg (fun D:(ℝ × ℝ)→L[ℝ](ℝ × ℝ)=>D w) (hc.symm.trans he)
  obtain ⟨L,hL⟩:=paired_radial_equiv A B Q hSr hQA hQB
  refine ⟨hmeet,L,?_⟩
  intro v w
  have transport (x y : X) (h : x=y) (v : TangentSpace JFour x) :
      ((h ▸ v) : TangentSpace JFour y)=(v : EuclideanSpace ℝ (Fin 4)) := by
    subst y
    rfl
  rw [transport (N 0) (S p) hmeet.symm]
  exact hL v w
end Poincare4D.ActualPhaseLiftCompression
