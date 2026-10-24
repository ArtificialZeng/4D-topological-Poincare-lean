import WholeImageRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionCapSign
open ActualRoundedRetainedTorus ActualRoundedCompressionProfiles

/-- The original cap-coordinate norm on the literal source sphere controls its
height; a small deep-cap radius cannot be in the equatorial band. -/
theorem deep_radius_height {ε : ℝ} (hε : 0<ε) (p : CellBoundary 3)
    (hp : ‖CompressionSphere.capCoord p‖≤1-ε/2) :
    1/2 < |CompressionSphere.sh p| := by
  have hn:=CompressionSphere.norm_capCoord_sq p
  have hz:=norm_nonneg (CompressionSphere.capCoord p)
  have ha:=abs_nonneg (CompressionSphere.sh p)
  have hs:=sq_abs (CompressionSphere.sh p)
  by_contra hh
  have hh':|CompressionSphere.sh p|≤1/2:=le_of_not_gt hh
  nlinarith

/-- A literal latitude point is used only to evaluate the ALREADY produced
profile margin, rather than adding a new radial-control hypothesis. -/
theorem cap_bound_from_original_margin {ε b : ℝ} {ell : ℝ→ℝ}
    (hb : 0<b) (hbh : b<1/2)
    (hout : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (p : CellBoundary 3) (hp : b≤|CompressionSphere.sh p|) :
    ‖CompressionSphere.capCoord p‖<1+ε/4 := by
  let q : CellBoundary 3 := cylinderPoint (1/2) (by norm_num)
    (1,⟨b,by constructor <;> linarith⟩)
  have hq : CompressionSphere.sh q=b := by
    simp [q,cylinderPoint,cylinderVector,CompressionSphere.sh]
  have hmq:=hm q (by rw [hq,abs_of_pos hb])
  rw [hq,hout b (by rw [abs_of_pos hb])] at hmq
  change |‖CompressionSphere.capCoord q‖-1|<ε/4 at hmq
  have hn : ‖CompressionSphere.capCoord p‖≤‖CompressionSphere.capCoord q‖ := by
    have hn:=CompressionSphere.norm_capCoord_sq p
    have hnq:=CompressionSphere.norm_capCoord_sq q
    rw [hq] at hnq
    have hs:=sq_abs (CompressionSphere.sh p)
    have hz:=norm_nonneg (CompressionSphere.capCoord p)
    have hzq:=norm_nonneg (CompressionSphere.capCoord q)
    nlinarith [abs_nonneg (CompressionSphere.sh p)]
  have hmq':‖CompressionSphere.capCoord q‖-1<ε/4 :=
    lt_of_le_of_lt (le_abs_self _) hmq
  linarith

/-- Every point outside the two CLOSED deep caps has explicit coordinates in
the ORIGINAL chart annulus. This includes the whole rounded transition and
outer collar, with no supplied image-control or separation premise. -/
theorem whole_chart_or_cap {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (d : ℂ→X) {ε R b : ℝ} (hε : 0<ε) (hεR : ε<R)
    (hb : 0<b) (hbh : b<1/2) (β : Circle) (θ ell : ℝ→ℝ)
    (hout : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (p : CellBoundary 3) :
    p∈lowerCore ε ∪ upperCore ε ∨
      ∃ z : ℂ × ℂ,z∈NativeImmersedCap.annulus R ∧
        roundedCompressionMap c d ε β θ ell p=c.toPartialEquiv z := by
  by_cases hcore : p∈lowerCore ε ∪ upperCore ε
  · exact Or.inl hcore
  right
  let w:=ell (CompressionSphere.sh p) • CompressionSphere.sxy p
  have hw : |‖w‖-1|<ε := by
    by_cases hh : |CompressionSphere.sh p|≤b
    · have hm':=hm p hh
      change |‖w‖-1|<ε/4 at hm'
      linarith
    · have hh':b≤|CompressionSphere.sh p|:=le_of_not_ge hh
      have he : w=CompressionSphere.capCoord p := by
        dsimp only [w]
        rw [hout _ hh']
        rfl
      rw [he]
      have hu:=cap_bound_from_original_margin hb hbh hout hm p hh'
      have hl : 1-ε/2<‖CompressionSphere.capCoord p‖ := by
        by_contra hn
        have hn':‖CompressionSphere.capCoord p‖≤1-ε/2:=le_of_not_gt hn
        have hp:=deep_radius_height hε p hn'
        apply hcore
        rcases lt_abs.mp hp with hp|hp
        · exact Or.inr ⟨hp.le,hn'⟩
        · exact Or.inl ⟨by linarith,hn'⟩
      rw [abs_lt]
      constructor <;> linarith
  refine ⟨turnedArgument ε β (θ (CompressionSphere.sh p),w),?_,?_⟩
  · refine ⟨hw.trans hεR,?_⟩
    simp only [turnedArgument,norm_mul,Circle.norm_coe,phase_norm,one_mul,sub_self,abs_zero]
    exact hε.trans hεR
  · change jointCap c d ε β (θ (CompressionSphere.sh p),w)=_
    simp only [jointCap,hw,↓reduceIte]

end Poincare4D.ActualCompressionWholeImage
