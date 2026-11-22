import B7SmoothBranch

set_option autoImplicit false
open scoped ContDiff Manifold

namespace Poincare4D.B7SmoothChild

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage SmoothStage GeometricTower)
open SmoothStageLead B7BBranch

/-- Smoothness and injective derivative of the actual sibling on the original
positive-depth strict-normal locus, in the supplied original smooth structures. -/
def InteriorTarget {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)}
    {s : SeamIndex Q (m + 1)} {h lam : ℝ} (C : SeamCollar B s) (hs : s.d = 0)
    (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1)
    (G : GeometricTower Q (m + 1)) (S : SmoothStage (B7A.tree Q (seamPort s)) m) : Prop :=
  letI := S.charts
  letI := G.smoothStage.charts
  ∀ (q : ℂ × ℂ), q ∈ seamModel s.delta C.ε → 0 < q.1.im → ‖q.2‖ < s.delta →
  ∀ (x : Stage (B7A.tree Q (seamPort s)) m), B7A.into Q (seamPort s) m x = C.Γ q →
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (B7SmoothChild.canonical C hh hhε hp hl hs) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (B7SmoothChild.canonical C hh hhε hp hl hs) x)

end Poincare4D.B7SmoothChild
