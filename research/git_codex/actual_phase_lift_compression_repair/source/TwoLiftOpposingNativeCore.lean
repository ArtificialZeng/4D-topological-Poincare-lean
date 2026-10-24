import TwoLiftOriginalTorusGerm
import TwoLiftOpposingLinear

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar

/-- The original torus/f transverse tangent equivalence is transported to the
actual compressed sphere at the same retained meeting, using the actual radius
germs and native immersion. No opposing-surface straightening is assumed. -/
theorem native_opposing_transverse_from_central
    {HY Y X : Type} [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (JY : ModelWithCorners ℝ E2 HY)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (S : CellBoundary 3→X) (f : Y→X) (y : Y)
    {a R : ℝ} (hR : 0<R) (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (u β : Circle) (θ : ℝ→ℝ)
    (hmid : ∀ q : CellBoundary 3,|CompressionSphere.sh q|≤a →
      S q=c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q))))
    (p : CellBoundary 3) (hp : |CompressionSphere.sh p|<a)
    (hSp : MDifferentiableAt 𝓘(ℝ,E2) JFour S p)
    (hSr : Injective (mfderiv 𝓘(ℝ,E2) JFour S p))
    (hhit : S p=c ((u:ℂ),-(β:ℂ)))
    (ht : NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) JY (originalTorusPatch c u β) f 0 y) :
    NativeSheetTransverse 𝓘(ℝ,E2) JY S f p y := by
  let T0:=originalTorusPatch c u β
  let N0:=originalRadialDisk c u β
  obtain ⟨hTy,L,hL⟩:=ht
  have hpT : S p=T0 0:=hhit.trans (originalTorusPatch_zero c u β).symm
  have hmeet : S p=f y:=hpT.trans hTy
  have hz : ((u:ℂ),-(β:ℂ))∈c.source := by
    apply hsrc
    constructor <;> simpa only [Circle.norm_coe,norm_neg,sub_self,abs_zero] using hR
  have hpN : S p=N0 0 := by
    simpa only [N0,originalRadialDisk,Prod.fst_zero,Prod.snd_zero,radialNormalDisk_zero] using hhit
  have hx : S p∈c.target := by
    rw [hhit]
    exact c.toPartialEquiv.map_source hz
  have hRmd:=chartRadialSq_mdifferentiable c hx
  have hTmd:=originalTorusPatch_mdifferentiable c u β hz
  have hNmd:=originalRadialDisk_mdifferentiable c u β hz
  have hRTmd : MDifferentiableAt JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (T0 0) := by rwa [←hpT]
  have hRNmd : MDifferentiableAt JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (N0 0) := by rwa [←hpN]
  let A : E2→L[ℝ] EuclideanSpace ℝ (Fin 4):=mfderiv 𝓘(ℝ,E2) JFour S p
  let B : E2→L[ℝ] EuclideanSpace ℝ (Fin 4):=mfderiv JY JFour f y
  let C : (ℝ × ℝ)→L[ℝ] EuclideanSpace ℝ (Fin 4):=mfderiv 𝓘(ℝ,ℝ × ℝ) JFour T0 0
  let N : (ℝ × ℝ)→L[ℝ] EuclideanSpace ℝ (Fin 4):=mfderiv 𝓘(ℝ,ℝ × ℝ) JFour N0 0
  let Q : EuclideanSpace ℝ (Fin 4)→L[ℝ](ℝ × ℝ):=mfderiv JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (S p)
  have hQA : ∀ v,Q (A v)=0 := by
    have hg : mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c ∘ S) p=0 := by
      rw [(sphere_radial_readout_germ c S hR hsrc β θ hmid p hp).mfderiv_eq]
      exact mfderiv_const (I := 𝓘(ℝ,E2)) (I' := 𝓘(ℝ,ℝ × ℝ)) (x := p) (c := (1,1))
    have he : Q.comp A=0 := (mfderiv_comp p hRmd hSp).symm.trans hg
    intro v
    exact congrArg (fun D:E2→L[ℝ](ℝ × ℝ)=>D v) he
  have hQC : ∀ v,Q (C v)=0 := by
    have hg : mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c ∘ T0) 0=0 := by
      rw [(torus_radial_readout_germ c hR hsrc u β).mfderiv_eq]
      exact mfderiv_const (I := 𝓘(ℝ,ℝ × ℝ)) (I' := 𝓘(ℝ,ℝ × ℝ)) (x := 0) (c := (1,1))
    have he:= (mfderiv_comp 0 hRTmd hTmd).symm.trans hg
    intro v
    change mfderiv JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (S p) (C v)=0
    rw [hpT]
    exact congrArg (fun D:(ℝ × ℝ)→L[ℝ](ℝ × ℝ)=>D v) he
  have hQN : ∀ w,Q (N w)=(2:ℝ) • w := by
    have hg : mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c ∘ N0) 0=
        (2:ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [(radial_disk_readout_germ c u β hz).mfderiv_eq,mfderiv_eq_fderiv,radialPolynomial_deriv.fderiv]
      rfl
    have he:= (mfderiv_comp 0 hRNmd hNmd).symm.trans hg
    intro w
    change mfderiv JFour 𝓘(ℝ,ℝ × ℝ) (chartRadialSq c) (S p) (N w)=(2:ℝ) • w
    rw [hpN]
    exact congrArg (fun D:(ℝ × ℝ)→L[ℝ](ℝ × ℝ)=>D w) he
  have hLC : ∀ v w,L (v,w)=C v+B w := by
    intro v w
    have he:=hL v w
    rw [same_point_tangent_transport (f y) (T0 0) hTy.symm] at he
    exact he
  obtain ⟨K,hK⟩:=transverse_kernel_replacement A B C N Q hSr hQA hQC hQN L hLC
  refine ⟨hmeet,K,?_⟩
  intro v w
  rw [same_point_tangent_transport (f y) (S p) hmeet.symm]
  exact hK v w
end Poincare4D.ActualPhaseLiftCompression
