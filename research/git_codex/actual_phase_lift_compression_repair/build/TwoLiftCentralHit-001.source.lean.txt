import TwoLiftUniqueTarget
import TwoLiftWindowMain
import RetainedMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedRetainedTorus

theorem phase_pi_eq_neg_one : phase Real.pi=(-1:ℂ) := by
  exact Complex.exp_pi_mul_I

theorem phase_injOn_trimmed {δ : ℝ} (hδ : 0<δ) :
    InjOn phase (Icc δ (2*Real.pi-δ)) := by
  intro x hx y hy he
  apply (Circle.exp_injOn_Icc (by linarith : (2*Real.pi-δ)-δ<2*Real.pi)) hx hy
  apply Subtype.ext
  simpa only [Circle.coe_exp,phase] using he

/-- Existing pure native cylinder geometry and its clock coverage are consumed
on the NEW sphere, not through the old existential sphere producer. -/
theorem unique_central_opposite_hit {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (d : ℂ→X)
    {ε R δ a b : ℝ} (hR : 0<R) (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (hδ0 : 0<δ) (hδ : δ<Real.pi/4) (ha : 0<a) (hab : a<b) (hbh : b<1/2)
    (β : Circle) (θ ell : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hd : ∀ h,|h|<b → 0<deriv θ h)
    (hl : θ (-a)<2*δ) (hr : 2*Real.pi-2*δ<θ a)
    (hbounds : ∀ h,δ≤θ h ∧ θ h≤2*Real.pi-δ)
    (hmid : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤a →
      twoLiftCompressionMap c d ε β θ ell p=
        c.toPartialEquiv ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p))))
    (u : Circle) :
    ∃! p : CellBoundary 3, |CompressionSphere.sh p|<a ∧
      twoLiftCompressionMap c d ε β θ ell p=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) := by
  obtain ⟨_hPs,_hPe,hmarks,_hPr⟩:=
    ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds a ha (hab.trans hbh)
  obtain ⟨p,hp,hu⟩:=unique_trimmed_spherePoint hθ ha hab hbh hd hl hr hmarks u
    (by linarith [Real.pi_pos] : 2*δ<Real.pi)
    (by linarith [Real.pi_pos] : Real.pi<2*Real.pi-2*δ)
  refine ⟨p,⟨hp.1,?_⟩,?_⟩
  · rw [hmid p hp.1.le,hp.2.1,hp.2.2,phase_pi_eq_neg_one,mul_neg_one]
  intro q hq
  have hqs : ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q)))∈c.source := by
    apply hsrc
    constructor <;> simpa only [Circle.norm_coe,norm_mul,phase_norm,one_mul,sub_self,abs_zero] using hR
  have hus : ((u:ℂ),-(β:ℂ))∈c.source := by
    apply hsrc
    constructor <;> simpa only [Circle.norm_coe,norm_neg,sub_self,abs_zero] using hR
  have heq:=c.toPartialEquiv.injOn hqs hus ((hmid q hq.1.le).symm.trans hq.2)
  have hdir : CompressionSphere.cylDir q=u:=Subtype.ext (congrArg Prod.fst heq)
  have hβ : (β:ℂ)≠0 := by
    intro he
    have hn:=Circle.norm_coe β
    rw [he,norm_zero] at hn
    norm_num at hn
  have hphase : phase (θ (CompressionSphere.sh q))=phase Real.pi := by
    apply mul_left_cancel₀ hβ
    simpa only [phase_pi_eq_neg_one,mul_neg_one] using congrArg Prod.snd heq
  have ht : θ (CompressionSphere.sh q)=Real.pi:=
    phase_injOn_trimmed hδ0 (hbounds _) (by constructor <;> linarith [Real.pi_pos]) hphase
  exact hu q ⟨hq.1,hdir,ht⟩
end Poincare4D.ActualPhaseLiftCompression
