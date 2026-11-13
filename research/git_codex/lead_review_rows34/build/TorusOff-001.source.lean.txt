import R34Transfer
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3
theorem torusPatch_not_core {n : ℕ} (s : Fin n → Bool) (k : Fin n) (p : S1 × S1) :
    FiniteKinkPlumbing.localInclusion s k (torusPatch (s k) p) ∉ FiniteKinkRetraction.coreSet s := by
  apply ThreeStageMeridian.local_not_core
  · change (KinkyPlumbing.closedRealization (s k) _ (torusPatch (s k) p)).1 ≠ 0
    have hr : KinkyPlumbing.closedRealization (s k) (by norm_num) (torusPatch (s k) p) = torusAmbient p := by
      change ((KinkyPlumbing.closedPlumbingHomeomorph (s k) _)
        ((KinkyPlumbing.closedPlumbingHomeomorph (s k) _).symm ⟨torusAmbient p,torusAmbient_mem p⟩)).val = _
      rw [Homeomorph.apply_symm_apply]
    rw [hr]
    change GlobalSelfPlumbing.normalRadius • (p.1 : ℂ) ≠ 0
    apply smul_ne_zero (by norm_num [GlobalSelfPlumbing.normalRadius])
    intro h
    have hz := mem_sphere_zero_iff_norm.mp p.1.property
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  · have hr : KinkyPlumbing.closedRealization (s k) (by norm_num) (torusPatch (s k) p) = torusAmbient p := by
      change ((KinkyPlumbing.closedPlumbingHomeomorph (s k) _)
        ((KinkyPlumbing.closedPlumbingHomeomorph (s k) _).symm ⟨torusAmbient p,torusAmbient_mem p⟩)).val = _
      rw [Homeomorph.apply_symm_apply]
    rw [hr]
    change ThreeStageMeridian.faceRadius • (p.2 : ℂ) ≠ 0
    apply smul_ne_zero (by norm_num [ThreeStageMeridian.faceRadius, GlobalSelfPlumbing.normalRadius, BoundaryPeriodicLocal.gap])
    intro h
    have hz := mem_sphere_zero_iff_norm.mp p.2.property
    rw [h, norm_zero] at hz
    exact zero_ne_one hz

theorem torusOffTarget_holds : torusOffTarget := by
  intro T v k p hp
  let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v
    (FiniteKinkPlumbing.localInclusion (T.sign 1 v) k (torusPatch (T.sign 1 v k) p))
  have hx := ThreeStageMeridian.child_mem T v _ (torusPatch_not_core (T.sign 1 v) k p)
  apply hx.2
  exact spine_pullback T x (distinguishedTorus T 2 1 one_le_two v k p) hp (compare_block T 1 v _)
end Poincare4D.Thm51Rows34
