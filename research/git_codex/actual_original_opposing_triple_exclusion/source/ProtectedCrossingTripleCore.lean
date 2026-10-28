import ProtectedCrossingTripleTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalOpposingTripleExclusion
open Set Function Filter Topology Metric
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs

/-- Derive the protected source injectivity from the actual original derivative,
then preserve the unique crossing at EVERY time of the actual perturbation. -/
theorem protectedCrossingTripleTarget_holds : protectedCrossingTripleTarget := by
  intro X _ _ _ _ g0 hg0 R hR p r0 hr0 hr0K hrank hinter htrans E hE hInc
  let K : Set ℂ := closedBall 0 R
  have hpK : p∈K := ball_subset_closedBall (hr0K (mem_closedBall_self hr0.le))
  obtain ⟨V,hV,hpV,hinjV⟩ := exists_open_injOn_of_native_rank
    g0 hg0 p (hrank p hpK) (hinter p hpK)
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hV p hpV
  let r := min (ε/2) r0
  have hr : 0<r := lt_min (half_pos hε) hr0
  have hrr0 : r≤r0 := min_le_right _ _
  have hrV : closedBall p r ⊆ V := by
    apply Subset.trans (closedBall_subset_ball ?_) hεV
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hrK : closedBall p r ⊆ ball (0:ℂ) R :=
    (closedBall_subset_closedBall hrr0).trans hr0K
  let U := ball (0:ℂ) (3*R) \ closedBall p r
  let B := K \ ball p r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hU : IsOpen U := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hKlarge : K⊆ball (0:ℂ) (3*R) := by
    intro z hz
    have hzdist := mem_closedBall.mp hz
    apply mem_ball.mpr
    linarith
  have hsmall (z : ℂ) (hz : z∈K\U) : z∈closedBall p r := by
    by_contra hn
    exact hz.2 ⟨hKlarge hz.1,hn⟩
  have hprotected : InjOn g0 (K\U) := by
    intro x hx y hy hxy
    exact hinjV (hrV (hsmall x hx)) (hrV (hsmall y hy)) hxy
  have hB : IsCompact B := hK.diff isOpen_ball
  have hAvoid : MapsTo g0 B Eᶜ := by
    intro z hz hzE
    have hzp := (hInc z hz.1).mp hzE
    apply hz.2
    rw [hzp]
    exact mem_ball_self hr
  obtain ⟨g,hg,hgRank,hgInt,_hrel,ht,hNo,hpairs,hinv,himages,
    C,hC,hCU,hGerm,H,hEnds,hFix,hControl⟩ :=
    ActualControlledTripleExclusion.controlledTripleExclusionTarget_holds
      X g0 hg0 K U hK hU hrank hinter htrans hprotected
      Unit (fun _ => B) (fun _ => Eᶜ) (fun _ => hB)
      (fun _ => hE.isOpen_compl) (fun _ => hAvoid)
  have hProtected : ∀ t z, z∈closedBall p r → H (t,z)=g0 z := by
    intro t z hz
    exact hFix t z (fun hzc => (hCU hzc).2 hz)
  have hpC : p∉C := fun hp => (hCU hp).2 (mem_closedBall_self hr.le)
  refine ⟨g,hg,hgRank,hgInt,ht,hNo,hpairs,hinv,himages,r,hr,hrr0,hrK,
    hGerm p hpC,C,hC,(fun z hz => (hCU hz).1),hGerm,H,hEnds,hProtected,?_,?_⟩
  · intro t z hz
    exact hFix t z (fun hzc => hz (hCU hzc).1)
  · intro t z hzK
    by_cases hzSmall : z∈closedBall p r
    · rw [hProtected t z hzSmall]
      exact hInc z hzK
    · constructor
      · intro hzE
        have hzB : z∈B := ⟨hzK,fun hz => hzSmall (ball_subset_closedBall hz)⟩
        exact False.elim ((hControl t () hzB) hzE)
      · intro hzp
        subst z
        exact False.elim (hzSmall (mem_closedBall_self hr.le))

end Poincare4D.ActualOriginalOpposingTripleExclusion
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.protectedCrossingTripleTarget_holds
