import TwoLiftPhaseWindow
import WholeImageGeometry

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage

/-- Extract the actual radial estimate used by the full-source image ledger.
The previously proved height and cap-radius lemmas are reused unchanged. -/
theorem noncore_profile_in_annulus {ε b : ℝ} {ell : ℝ→ℝ}
    (hε : 0<ε) (hb : 0<b) (hbh : b<1/2)
    (hout : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (p : CellBoundary 3) (hcore : p∉lowerCore ε ∪ upperCore ε) :
    |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε := by
  by_cases hh : |CompressionSphere.sh p|≤b
  · have hx:=hm p hh
    linarith
  have hh' : b≤|CompressionSphere.sh p|:=le_of_not_ge hh
  have he : ell (CompressionSphere.sh p) • CompressionSphere.sxy p=CompressionSphere.capCoord p := by
    rw [hout _ hh']
    rfl
  rw [he]
  have hu:=cap_bound_from_original_margin hb hbh hout hm p hh'
  have hl : 1-ε/2<‖CompressionSphere.capCoord p‖ := by
    by_contra hn
    have hn' : ‖CompressionSphere.capCoord p‖≤1-ε/2:=le_of_not_gt hn
    have hp:=deep_radius_height hε p hn'
    apply hcore
    rcases lt_abs.mp hp with hp|hp
    · exact Or.inr ⟨hp.le,hn'⟩
    · exact Or.inl ⟨by linarith,hn'⟩
  rw [abs_lt]
  constructor <;> linarith

/-- The SAME actual branch formula supplies coordinates missing the opposite
phase for every non-core point outside the true central cylinder. -/
theorem actual_noncentral_coordinates {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (d : ℂ→X)
    {ε R δ a b : ℝ} (hε : 0<ε) (hεR : ε<R) (hδ0 : 0<δ)
    (hδ : δ<Real.pi/4) (ha : 0<a) (hab : a<b) (hbh : b<1/2)
    (β : Circle) (θ ell : ℝ→ℝ) (hc : Continuous θ)
    (hlo : ∀ h,h≤-b → θ h=δ) (hup : ∀ h,b≤h → θ h=2*Real.pi-δ)
    (hd : ∀ h,|h|<b → 0<deriv θ h)
    (hl : θ (-a)<2*δ) (hr : 2*Real.pi-2*δ<θ a)
    (hout : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (p : CellBoundary 3) (hcore : p∉lowerCore ε ∪ upperCore ε)
    (hp : a≤|CompressionSphere.sh p|) :
    ∃ z : ℂ × ℂ, z∈NativeImmersedCap.annulus R ∧
      twoLiftCompressionMap c d ε β θ ell p=c.toPartialEquiv z ∧ z.2≠-(β:ℂ) := by
  let t:=if CompressionSphere.sh p≤0 then θ (CompressionSphere.sh p)
    else θ (CompressionSphere.sh p)-2*Real.pi
  let w:=ell (CompressionSphere.sh p) • CompressionSphere.sxy p
  have hw : |‖w‖-1|<ε:=noncore_profile_in_annulus hε (ha.trans hab) hbh hout hm p hcore
  have ht : |t|<Real.pi/2:=actual_outer_lift_small hδ0 hδ ha hab hc hlo hup hd hl hr hp
  have he : twoLiftCompressionMap c d ε β θ ell p=jointCap c d ε β (t,w) := by
    dsimp only [twoLiftCompressionMap,roundedCompressionMap,t,w]
    split <;> rfl
  refine ⟨turnedArgument ε β (t,w),?_,?_,turnedArgument_ne_opposite ε β ht w⟩
  · refine ⟨hw.trans hεR,?_⟩
    simp only [turnedArgument,norm_mul,Circle.norm_coe,phase_norm,one_mul,sub_self,abs_zero]
    exact hε.trans hεR
  · rw [he,jointCap,ite_eq_left hw]
end Poincare4D.ActualPhaseLiftCompression
