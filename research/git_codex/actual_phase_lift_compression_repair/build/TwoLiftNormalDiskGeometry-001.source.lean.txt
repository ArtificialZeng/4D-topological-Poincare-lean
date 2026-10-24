import TwoLiftNormalDiskTarget
import TwoLiftCentralHit

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing

@[simp] theorem radialNormalDisk_zero (u β : Circle) :
    radialNormalDisk u β 0 0=((u:ℂ),-(β:ℂ)) := by
  simp [radialNormalDisk]

theorem norm_radial_unit (u : Circle) {s : ℝ} (hs : 0<1+s) :
    ‖((1+s:ℝ):ℂ)*(u:ℂ)‖=1+s := by
  rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]

theorem radialNormalDisk_in_annulus (u β : Circle) {R s t : ℝ}
    (hR : R≤1) (hs : |s|<R) (ht : |t|<R) :
    radialNormalDisk u β s t ∈ NativeImmersedCap.annulus R := by
  have hs0 : 0<1+s := by have hh:=abs_lt.mp hs;linarith
  have ht0 : 0<1+t := by have hh:=abs_lt.mp ht;linarith
  change |‖((1+s:ℝ):ℂ)*(u:ℂ)‖-1|<R ∧ |‖-(((1+t:ℝ):ℂ)*(β:ℂ))‖-1|<R
  rw [norm_radial_unit u hs0,norm_neg,norm_radial_unit β ht0]
  simpa only [add_sub_cancel_left] using And.intro hs ht

/-- Actual non-cap points stay on second unit radius, even in the corrected
transition annuli. The first coordinate need not have unit radius there. -/
theorem actual_noncore_unit_coordinates {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (d : ℂ→X)
    {ε R b : ℝ} (hε : 0<ε) (hεR : ε<R) (hb : 0<b) (hbh : b<1/2)
    (β : Circle) (θ ell : ℝ→ℝ)
    (hout : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (p : CellBoundary 3) (hcore : p∉lowerCore ε ∪ upperCore ε) :
    ∃ z : ℂ × ℂ,z∈NativeImmersedCap.annulus R ∧
      twoLiftCompressionMap c d ε β θ ell p=c.toPartialEquiv z ∧ ‖z.2‖=1 := by
  let t:=if CompressionSphere.sh p≤0 then θ (CompressionSphere.sh p)
    else θ (CompressionSphere.sh p)-2*Real.pi
  let w:=ell (CompressionSphere.sh p) • CompressionSphere.sxy p
  have hw : |‖w‖-1|<ε:=noncore_profile_in_annulus hε hb hbh hout hm p hcore
  have he : twoLiftCompressionMap c d ε β θ ell p=jointCap c d ε β (t,w) := by
    dsimp only [twoLiftCompressionMap,roundedCompressionMap,t,w]
    split <;> rfl
  have hz : ‖(turnedArgument ε β (t,w)).2‖=1 := by
    simp only [turnedArgument,norm_mul,Circle.norm_coe,phase_norm,one_mul]
  refine ⟨turnedArgument ε β (t,w),⟨hw.trans hεR,?_⟩,?_,hz⟩
  · rw [hz,sub_self,abs_zero]
    exact hε.trans hεR
  · rw [he,jointCap,ite_eq_left hw]

/-- Both ORIGINAL normal disk parameters vanish at every non-cap incidence.
Chart injectivity, the real branch exclusion and central markings are all used. -/
theorem actual_radial_normal_hit {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (d : ℂ→X)
    {ε R δ a b : ℝ} (hε : 0<ε) (hεR : ε<R) (hR : R≤1)
    (hsrc : NativeImmersedCap.annulus R⊆c.source)
    (hδ0 : 0<δ) (hδ : δ<Real.pi/4) (ha : 0<a) (hab : a<b) (hbh : b<1/2)
    (β : Circle) (θ ell : ℝ→ℝ) (hc : Continuous θ)
    (hlo : ∀ h,h≤-b → θ h=δ) (hup : ∀ h,b≤h → θ h=2*Real.pi-δ)
    (hd : ∀ h,|h|<b → 0<deriv θ h)
    (hl : θ (-a)<2*δ) (hr : 2*Real.pi-2*δ<θ a)
    (hout : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (hmid : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤a →
      twoLiftCompressionMap c d ε β θ ell p=
        c.toPartialEquiv ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p))))
    (u : Circle) (p : CellBoundary 3) {s t : ℝ} (hs : |s|<R) (ht : |t|<R)
    (hcore : p∉lowerCore ε ∪ upperCore ε)
    (hmap : twoLiftCompressionMap c d ε β θ ell p=c.toPartialEquiv (radialNormalDisk u β s t)) :
    s=0 ∧ t=0 := by
  have hR0 : 0<R:=hε.trans hεR
  have hrs := hsrc (radialNormalDisk_in_annulus u β hR hs ht)
  have hs0 : 0<1+s := by have hh:=abs_lt.mp hs;linarith
  have ht0 : 0<1+t := by have hh:=abs_lt.mp ht;linarith
  obtain ⟨z,hz,hzmap,hzn⟩:=actual_noncore_unit_coordinates c d hε hεR (ha.trans hab) hbh β θ ell hout hm p hcore
  have heq:=c.toPartialEquiv.injOn (hsrc hz) hrs (hzmap.symm.trans hmap)
  have htzero : t=0 := by
    have hn:=congrArg (fun z : ℂ × ℂ=>‖z.2‖) heq
    change ‖z.2‖=‖-(((1+t:ℝ):ℂ)*(β:ℂ))‖ at hn
    rw [hzn,norm_neg,norm_radial_unit β ht0] at hn
    linarith
  have hh : |CompressionSphere.sh p|<a := by
    by_contra hh
    obtain ⟨w,hw,hwmap,hopp⟩:=actual_noncentral_coordinates c d hε hεR hδ0 hδ ha hab hbh
      β θ ell hc hlo hup hd hl hr hout hm p hcore (le_of_not_gt hh)
    have he:=c.toPartialEquiv.injOn (hsrc hw) hrs (hwmap.symm.trans hmap)
    apply hopp
    simpa only [radialNormalDisk,htzero,add_zero,Complex.ofReal_one,one_mul] using congrArg Prod.snd he
  have hqs : ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p)))∈c.source := by
    apply hsrc
    constructor <;> simpa only [Circle.norm_coe,norm_mul,phase_norm,one_mul,sub_self,abs_zero] using hR0
  have he:=c.toPartialEquiv.injOn hqs hrs ((hmid p hh.le).symm.trans hmap)
  have hszero : s=0 := by
    have hn:=congrArg (fun z : ℂ × ℂ=>‖z.1‖) he
    change ‖(CompressionSphere.cylDir p:ℂ)‖=‖((1+s:ℝ):ℂ)*(u:ℂ)‖ at hn
    rw [Circle.norm_coe,norm_radial_unit u hs0] at hn
    linarith
  exact ⟨hszero,htzero⟩
end Poincare4D.ActualPhaseLiftCompression
