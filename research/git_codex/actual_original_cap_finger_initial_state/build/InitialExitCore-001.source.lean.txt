import InitialExitTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerInitialState
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualImmersionSelfPairs (selfPairs doublePointImages)

theorem initialExitTarget_holds : initialExitTarget := by
  intro X _ _ _ _ ι S g R E i j D
  have hη := D.etaSmall
  have hηpos := D.etaPos
  have hTime : (1/2 : ℝ) ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) := by
    dsimp [originalJetLower, originalJetUpper]
    constructor <;> linarith
  have ht : (1/2 : ℝ) ∈ Ioo D.l D.u := by
    have hl := D.lowerTime
    have hu := D.upperTime
    constructor <;> linarith
  refine ⟨hTime,?_⟩
  intro hBall x hx he
  have hc := D.upperChart
  obtain ⟨hρ,hW,hSource,hTarget,hSheet,hc1⟩ := hc
  obtain ⟨hDiff,hInj,hNonzero,hRead⟩ := hc1
  have hr := hRead (1/2) ht
  have hSrc : (D.Δ (1/2), (0 : ℂ)) ∈ D.ΦD.source := by
    rw [hSource]
    exact ⟨hr.1, by simpa using hρ⟩
  have hVal : g (D.Δ (1/2)) ∈ D.ΦD.target := by
    have hEq : D.ΦD (D.Δ (1/2), (0 : ℂ)) = g (D.Δ (1/2)) := hr.2.1
    rw [← hEq]
    exact D.ΦD.map_source hSrc
  by_contra hne
  have hDouble : g (D.Δ (1/2)) ∈ doublePointImages g (closedBall (0 : ℂ) R) := by
    exact ⟨x,⟨(x,D.Δ (1/2)),⟨hx,ball_subset_closedBall hBall,hne,he⟩,rfl⟩,he⟩
  exact Set.disjoint_left.mp D.wholeSheetProtection.2 hVal
    (Or.inl (Or.inr hDouble))

end Poincare4D.ActualOriginalCapFingerInitialState
