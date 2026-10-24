import ProtectedDiskTarget

/-! Explicit support sets and one compact-to-open control applied to the genuine
relative immersion theorem. Only the ORIGINAL closed disk has unique incidence. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedDiskImmersion
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)
open ActualRelativeImmersionOpenHomotopy

theorem protectedDiskImmersionTarget_holds : protectedDiskImmersionTarget := by
  intro X _ _ _ _ δ hδ R hR p _hpR V hV hpV _hVsub hInt hExt hLocal E hE hInc
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV p hpV
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2V : closedBall p (2 * r) ⊆ V := by
    intro z hz
    apply hεV
    rw [mem_ball]
    have hz' := mem_closedBall.mp hz
    dsimp [r] at hz'
    linarith
  have hrV : closedBall p r ⊆ V :=
    (closedBall_subset_closedBall (by linarith : r ≤ 2 * r)).trans hr2V
  let S : Set ℂ := closedBall (0 : ℂ) (3 * R)
  let K : Set ℂ := closedBall (0 : ℂ) R
  let N : Set ℂ := closedBall (0 : ℂ) (2 * R) \ ball p (2 * r)
  let U : Set ℂ := ball (0 : ℂ) (3 * R) \ closedBall p r
  let B : Set ℂ := K \ ball p r
  have hS : IsCompact S := isCompact_closedBall _ _
  have hK : IsCompact K := isCompact_closedBall _ _
  have hN : IsCompact N := (isCompact_closedBall _ _).diff isOpen_ball
  have hU : IsOpen U := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hKS : K ⊆ S := closedBall_subset_closedBall (by linarith)
  have hNU : N ⊆ U := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hzdist := mem_closedBall.mp hz.1
      apply mem_ball.mpr
      linarith
    · intro hzr
      apply hz.2
      have hzdist := mem_closedBall.mp hzr
      apply mem_ball.mpr
      linarith
  have hUS : U ⊆ S := fun _ hz => ball_subset_closedBall hz.1
  have hSmooth : ∀ z, z ∉ N → ContMDiffAt IPlane JFour ∞ δ z := by
    intro z hz
    by_cases hzExt : z ∈ closedBall (0 : ℂ) (2 * R)
    · have hzSmall : z ∈ ball p (2 * r) := by
        by_contra hn
        exact hz ⟨hzExt, hn⟩
      exact (hLocal z (hr2V (ball_subset_closedBall hzSmall))).1
    · exact hExt z hzExt
  have hRank : ∀ z ∈ K, z ∉ U → Injective (mfderiv IPlane JFour δ z) := by
    intro z hz hzU
    have hzLarge : z ∈ ball (0 : ℂ) (3 * R) := by
      have hzdist := mem_closedBall.mp hz
      apply mem_ball.mpr
      linarith
    have hzSmall : z ∈ closedBall p r := by
      by_contra hn
      exact hzU ⟨hzLarge, hn⟩
    exact (hLocal z (hrV hzSmall)).2
  have hB : IsCompact B := hK.diff isOpen_ball
  have hAvoid : MapsTo δ B Eᶜ := by
    intro z hz hzE
    have hzp := (hInc z hz.1).mp hzE
    apply hz.2
    rw [hzp]
    exact mem_ball_self hr
  obtain ⟨d, hd, hdRank, hdInt, hdCont, C, hC, hCU, hGerm, H, hEnds, hFix, hControl⟩ :=
    relativeImmersionOpenHomotopyTarget_holds X δ hδ S K N U hS hK hN hU
      hKS hNU hUS hSmooth hRank (fun z _ => hInt z)
      Unit (fun _ => B) (fun _ => Eᶜ) (fun _ => hB)
      (fun _ => hE.isOpen_compl) (fun _ => hAvoid)
  have hGlobalInt : ∀ z, JFour.IsInteriorPoint (d z) := by
    intro z
    by_cases hzS : z ∈ S
    · exact hdInt z hzS
    · have hzU : z ∉ U := fun hz => hzS (hUS hz)
      rw [← (hEnds z).2, hFix 1 z hzU]
      exact hInt z
  have hProtected : ∀ t z, z ∈ closedBall p r → H (t,z) = δ z := by
    intro t z hz
    exact hFix t z (fun hzu => hzu.2 hz)
  refine ⟨d, hd, hdRank, hGlobalInt, hdCont, r, hr, hrV, C, hC,
    (fun z hz => (hCU hz).1), hGerm, H, hEnds, hProtected, ?_, ?_⟩
  · intro t z hz
    exact hFix t z (fun hzu => hz hzu.1)
  · intro t z hzK
    by_cases hzSmall : z ∈ closedBall p r
    · rw [hProtected t z hzSmall]
      exact hInc z hzK
    · constructor
      · intro hzE
        have hzB : z ∈ B := ⟨hzK, fun hz => hzSmall (ball_subset_closedBall hz)⟩
        exact False.elim ((hControl () t z hzB) hzE)
      · intro hzp
        subst z
        exact False.elim (hzSmall (mem_closedBall_self (le_of_lt hr)))

end Poincare4D.ActualProtectedDiskImmersion
#print axioms Poincare4D.ActualProtectedDiskImmersion.protectedDiskImmersionTarget_holds
