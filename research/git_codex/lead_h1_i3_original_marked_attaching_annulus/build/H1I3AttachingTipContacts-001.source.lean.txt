import H1I3AttachingTipStrips

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}

abbrev tipInterval : Set ℝ := Icc (-1/8) (1/8)

theorem tipStrip_radial_depth_derivative {G : Set (W U)} (C : NativeTipBox U s p G)
    {v : Euclidean4} (hv : ‖v‖ = C.radius/2) (first : Bool) {x : ℝ}
    (hx : x ∈ tipInterval) {t : ℝ} (ht : t ∈ Icc 0 (C.depth/4)) :
    HasDerivWithinAt (fun r => sideDepth U s (tipStrip C v first (x,r))) 1
      (Icc 0 (C.depth/4)) t := by
  have h : HasDerivWithinAt (fun r : ℝ => tipFlatDepth C first x+r) 1 (Icc 0 (C.depth/4)) t :=
    ((hasDerivAt_id t).const_add (tipFlatDepth C first x)).hasDerivWithinAt
  exact h.congr_of_mem (fun r hr => tipStrip_depth C hv first ⟨hx,hr⟩) ht

variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

def tipPhase (T : PreparedTipPair R m b N s L A) (first : Bool) (x : ℝ) : Circle :=
  markedCircleParam (circleParam ((if first then 0 else 1/2)+T.ε*x))

theorem tipPhase_injective (T : PreparedTipPair R m b N s L A) (first : Bool) :
    InjOn (tipPhase T first) tipInterval := by
  intro x hx y hy h
  have e := markedCircleParam.injective h
  obtain ⟨n,hn⟩ := circleParam_eq_implies_integer e
  have hε := T.ε_pos
  have hs := T.ε_small
  have ha : (-1 : ℝ) < (n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hε.le, mul_le_mul_of_nonneg_left hy.1 hε.le]
  have hb : (n:ℝ) < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hε.le, mul_le_mul_of_nonneg_left hx.1 hε.le]
  have hzero : n = 0 := by
    have a : (-1 : ℤ) < n := by exact_mod_cast ha
    have b : n < 1 := by exact_mod_cast hb
    omega
  rw [hzero,Int.cast_zero,add_zero,add_left_cancel_iff,mul_left_cancel_iff_of_pos hε] at hn
  exact hn.symm

theorem left_tip_strip_boundary {x : ℝ} (hx : x ∈ tipInterval) :
    tipStrip T.leftBox T.leftTangent true (x,0) = diskBoundaryRead E K (tipPhase T true x) := by
  rw [tipStrip_base,diskBoundaryRead,tipPhase,Function.comp_apply,Diffeomorph.symm_apply_apply]
  change tipGerm T.leftBox T.leftTangent true x = actualAngular E K (0+T.ε*x)
  have ht : 0+T.ε*x ∈ Ioo (-T.ε/4) (T.ε/4) := by
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 T.ε_pos.le,T.ε_pos],
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 T.ε_pos.le,T.ε_pos]⟩
  rw [left_signed_seam E K ht, zero_add, mul_div_cancel_left₀ x T.ε_pos.ne']

theorem right_tip_strip_boundary {x : ℝ} (hx : x ∈ tipInterval) :
    tipStrip T.rightBox T.rightTangent false (x,0) = diskBoundaryRead E K (tipPhase T false x) := by
  rw [tipStrip_base,diskBoundaryRead,tipPhase,Function.comp_apply,Diffeomorph.symm_apply_apply]
  change tipGerm T.rightBox T.rightTangent false x = actualAngular E K (1/2+T.ε*x)
  have ht : 1/2+T.ε*x ∈ Ioo (1/2-T.ε/4) (1/2+T.ε/4) := by
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 T.ε_pos.le,T.ε_pos],
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 T.ε_pos.le,T.ε_pos]⟩
  rw [right_signed_seam E K ht,add_sub_cancel_left,mul_div_cancel_left₀ x T.ε_pos.ne']

theorem left_tip_strip_band :
    MapsTo (tipStrip T.leftBox T.leftTangent true) (tipStripDomain T.leftBox) (H1.band R m b) :=
  fun _ hz => (T.left_strict (tipStrip_mapsTo T.leftBox T.left_norm true hz).2).2

theorem right_tip_strip_band :
    MapsTo (tipStrip T.rightBox T.rightTangent false) (tipStripDomain T.rightBox) (H1.band R m b) :=
  fun _ hz => (T.right_strict (tipStrip_mapsTo T.rightBox T.right_norm false hz).2).2

end Poincare4D.H1.Handle.I3AttachingAnnulus
