import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_28_ScaledInnerFamilyGlue4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- Protected outer cores cannot be entered by a new interior point.
At the own cap's seam, the only old preimages occur at radius one;
pointwise outer agreement and injectivity exclude any competing
inner preimage. Foreign outer cores are excluded by original pairwise
disjointness. This is the exact separation hypothesis of the glue lemma. -/
theorem cdxS2P2_inner_seam_protection
    {K : Set M} {A : Type} {b₀ bᵢ : A → FramedDiskBoundary M K}
    (C : ∀ a, SmoothCap4D (b₀ a)) (I J : ∀ a, SmoothCap4D (bᵢ a))
    (hCinj : ∀ a, Injective (C a).disc.framing)
    (hCpw : Pairwise fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing))
    (hJinj : ∀ a, Injective (J a).disc.framing)
    (r₀ s κ : A → ℝ) (hr0 : ∀ a, 0 < r₀ a) (hr1 : ∀ a, r₀ a < 1)
    (hs1 : ∀ a, s a < 1) (hk0 : ∀ a, 0 < κ a) (hk1 : ∀ a, κ a ≤ 1)
    (hInit : ∀ a p, (I a).disc.framing p = (C a).disc.extMap
      (euc2ProdToEuc4 (r₀ a • p.1.1,κ a • p.2.1)))
    (hAnn : ∀ a p, s a ≤ ‖(p.1 : Euc2)‖ → (J a).disc.framing p = (I a).disc.framing p)
    (hKeep : ∀ a c, ∀ x ∈ (C c).disc.core '' {u : ClosedD2 | r₀ c ≤ ‖u.1‖},
      x ∈ range (J a).disc.framing → x ∈ range (I a).disc.framing) :
    (∀ a, Disjoint ((J a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ s a})
      ((C a).disc.core '' {u : ClosedD2 | r₀ a ≤ ‖u.1‖})) ∧
    (∀ a c, a ≠ c → Disjoint (range (J a).disc.framing)
      ((C c).disc.core '' {u : ClosedD2 | r₀ c ≤ ‖u.1‖})) := by
  classical
  let sc (a : A) (p : StandardHandle) : StandardHandle :=
    (⟨r₀ a • p.1.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (hr0 a).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2) (hr0 a).le).trans
        (by rw [mul_one]; exact (hr1 a).le))⟩,
      ⟨κ a • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (hk0 a).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hk0 a).le).trans
        (by rw [mul_one]; exact hk1 a))⟩)
  have hsc (a : A) (p : StandardHandle) : (I a).disc.framing p = (C a).disc.framing (sc a p) := by
    rw [hInit,← (C a).disc.extMap_eq]; rfl
  refine ⟨?_,?_⟩
  · intro a
    rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ hOut
    obtain ⟨q,hq⟩ := hKeep a a _ hOut (mem_range_self p)
    obtain ⟨u,hu,he⟩ := hOut
    have heq : (sc a q).1 = u := congrArg Prod.fst ((hCinj a) ((hsc a q).symm.trans (hq.trans he.symm)))
    have hnorm : ‖(sc a q).1.1‖ = r₀ a * ‖(q.1 : Euc2)‖ := by
      change ‖r₀ a • q.1.1‖ = _
      rw [norm_smul,Real.norm_of_nonneg (hr0 a).le]
    have hqge : 1 ≤ ‖(q.1 : Euc2)‖ := by
      change r₀ a ≤ ‖u.1‖ at hu
      rw [← heq,hnorm] at hu
      exact (le_mul_iff_one_le_right (hr0 a)).mp hu
    have hqnorm : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) hqge
    have hqAnn : s a ≤ ‖(q.1 : Euc2)‖ := by rw [hqnorm]; exact (hs1 a).le
    have hpq := hJinj a ((hAnn a q hqAnn).trans hq)
    have hpp : ‖(p.1 : Euc2)‖ = 1 := by rw [← hpq]; exact hqnorm
    exact (not_le_of_gt (hs1 a)) (hpp ▸ hp)
  · intro a c hn
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨p,hp⟩ := hKeep a c x hy hx
    exact disjoint_left.mp (hCpw hn) ⟨sc a p,(hsc a p).symm.trans hp⟩
      ((C c).disc.range_core_subset (image_subset_range _ _ hy))

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_inner_seam_protection
