import TwoLiftOpposingLedgerTarget
import TwoLiftWindowGeometry
import AnnulusNeighborhood

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage

/-- Half-plane test in the ORIGINAL second circle coordinate. -/
def relativePhaseRe (β : Circle) (z : ℂ × ℂ) : ℝ := (z.2/(β:ℂ)).re

theorem turnedArgument_positive_half (ε : ℝ) (β : Circle) {t : ℝ}
    (ht : |t|<Real.pi/2) (z : ℂ) :
    0<relativePhaseRe β (turnedArgument ε β (t,z)) := by
  obtain ⟨hb0,hb1⟩:=phaseBump_bounds ε z
  have ha : |t*phaseBump ε z|<Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg hb0]
    exact (mul_le_of_le_one_right (abs_nonneg t) hb1).trans_lt ht
  have he : (turnedArgument ε β (t,z)).2/(β:ℂ)=phase (t*phaseBump ε z) := by
    simp [turnedArgument,mul_div_cancel_left₀, Circle.coe_ne_zero]
  unfold relativePhaseRe
  rw [he,phase,Complex.exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)

/-- Strengthen the already proved transition exclusion to an OPEN half-plane.
The positive half-plane is separated from the actual retained torus point. -/
theorem actual_noncentral_positive_coordinates {X : Type} [TopologicalSpace X]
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
      twoLiftCompressionMap c d ε β θ ell p=c.toPartialEquiv z ∧ 0<relativePhaseRe β z := by
  let t:=if CompressionSphere.sh p≤0 then θ (CompressionSphere.sh p)
    else θ (CompressionSphere.sh p)-2*Real.pi
  let w:=ell (CompressionSphere.sh p) • CompressionSphere.sxy p
  have hw : |‖w‖-1|<ε:=noncore_profile_in_annulus hε (ha.trans hab) hbh hout hm p hcore
  have ht : |t|<Real.pi/2:=actual_outer_lift_small hδ0 hδ ha hab hc hlo hup hd hl hr hp
  have he : twoLiftCompressionMap c d ε β θ ell p=jointCap c d ε β (t,w) := by
    dsimp only [twoLiftCompressionMap,roundedCompressionMap,t,w]
    split <;> rfl
  refine ⟨turnedArgument ε β (t,w),?_,?_,turnedArgument_positive_half ε β ht w⟩
  · refine ⟨hw.trans hεR,?_⟩
    simp only [turnedArgument,norm_mul,Circle.norm_coe,phase_norm,one_mul,sub_self,abs_zero]
    exact hε.trans hεR
  · rw [he,jointCap,ite_eq_left hw]

/-- Compactness chooses a genuine original collar avoiding ALL actual opposing
source points on the transition half-plane. Only the original unique torus
incidence is supplied, never an already-successful collar choice. -/
theorem exists_transition_annulus_avoiding_opposing
    {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [TopologicalSpace Y] [CompactSpace Y]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (u β : Circle) (f : Y→X) (y0 : Y) (hf : Continuous f)
    (hs : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈c.source)
    (hi : OriginalSingleTorusIncidence c u β f y0) :
    ∃ r : ℝ,0<r ∧ ∀ z∈NativeImmersedCap.annulus r,
      0<relativePhaseRe β z → ∀ y,c.toPartialEquiv z≠f y := by
  let V : Set (ℂ × ℂ):=(c.source ∩ c.toPartialEquiv ⁻¹' (range f)ᶜ) ∪
    {z | relativePhaseRe β z<0}
  have ho : IsOpen V := by
    apply IsOpen.union
    · exact c.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage c.open_source
        (isCompact_range hf).isClosed.isOpen_compl
    · exact isOpen_lt (by unfold relativePhaseRe; fun_prop) continuous_const
  have hunit : ∀ z : ℂ × ℂ,‖z.1‖=1 → ‖z.2‖=1 → z∈V := by
    intro z h1 h2
    by_cases hh : c.toPartialEquiv z∈range f
    · obtain ⟨y,hy⟩:=hh
      obtain ⟨rfl,_⟩:=hi.2 z h1 h2 y hy.symm
      apply Or.inr
      simp [relativePhaseRe]
    · exact Or.inl ⟨hs z h1 h2,hh⟩
  obtain ⟨r,hr,hV⟩:=exists_annulus_subset ho hunit
  refine ⟨r,hr,?_⟩
  intro z hz hpos y he
  rcases hV hz with hgood|hneg
  · exact hgood.2 ⟨y,he.symm⟩
  · exact (not_lt_of_ge hpos.le) hneg
end Poincare4D.ActualPhaseLiftCompression
