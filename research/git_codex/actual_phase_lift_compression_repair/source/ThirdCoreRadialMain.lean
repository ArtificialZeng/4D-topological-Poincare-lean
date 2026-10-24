import ThirdCoreRadialFormula
import ThirdCoreRadialRank

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

theorem thirdCoreRadialTarget_holds : thirdCoreRadialTarget :=
  ⟨thirdCoreTrack_radial_formula, trackRadii_rank⟩

/-- Literal frozen target, without a supplied successful incidence or rank premise. -/
theorem thirdCoreRadial_exact_consumer :
  (∀ (T : LevelTree) (w : Vertex T 2) (t : I) (r : ℝ),
    1 / 8 < r → r < 1 / 4 →
    ∃ p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t
          (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
          (by norm_num : normalRadius ≤ portRadius) p =
        ((trackRadii (t,r)).1 • ((crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1 : ℂ),
         (trackRadii (t,r)).2 • ((crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2 : ℂ))) ∧
  (∀ x : ℝ × ℝ, -1 < x.1 → Function.Bijective (fderiv ℝ trackRadii x)) :=
  thirdCoreRadialTarget_holds

end Poincare4D.ActualThirdCoreTrack
#print axioms Poincare4D.ActualThirdCoreTrack.thirdCoreRadialTarget_holds
#print axioms Poincare4D.ActualThirdCoreTrack.thirdCoreRadial_exact_consumer
