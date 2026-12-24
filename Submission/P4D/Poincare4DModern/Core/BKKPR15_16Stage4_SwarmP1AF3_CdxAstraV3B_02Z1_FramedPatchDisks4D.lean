import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z_FiniteFramedSourceGerms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T3_FullFibersFromPrescribedGerms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Realize a finite family of chart germs on full framed disks. -/

set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxAstraV3B_prescribe_framed_patch_disks
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {I : Type} [Finite I] (c : I → Euc2) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (c i) (a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (a i)) (ball (c j) (a j)))
    (F : I → Euc4 → M)
    (hg : ∀ i, ∃ (d : ℝ) (A : Euc4 → Euc4), 0 < d ∧ A 0 = 0 ∧
      ContDiffOn ℝ ∞ A (ball 0 d) ∧ Bijective (fderiv ℝ A 0) ∧
      ∀ z ∈ ball 0 d, C.disc.extMap (euc2ProdToEuc4 (c i,0) + A z) = F i z) :
    ∃ (D : SmoothCap4D b) (σ : I → Bool) (d scale : I → ℝ),
      (∀ i, 0 < d i ∧ d i ≤ a i / 2 ∧ 0 < scale i ∧ scale i ≤ 1) ∧
      range D.disc.framing ⊆ range C.disc.framing ∧
      (∀ q : StandardHandle, (∀ i, a i ≤ ‖q.1.1 - c i‖) →
        D.disc.framing q = C.disc.framing q) ∧
      ∀ i (u v : Euc2), ‖u‖ ≤ d i → ‖v‖ ≤ 1 →
        D.disc.extMap (euc2ProdToEuc4 (c i + u,v)) =
          F i (cdxAstraV3B_coordinateFlip 0 (σ i) (euc2ProdToEuc4 (u,scale i • v))) := by
  let q (i : I) := euc2ProdToEuc4 (c i,0)
  let O (i : I) : Set Euc4 :=
    euc4FstCLM ⁻¹' ball (c i) (a i) ∩ euc4SndCLM ⁻¹' OpenD2
  have ho (i) : O i ∈ 𝓝 (q i) := by
    apply ((isOpen_ball.preimage euc4FstCLM.continuous).inter
      (isOpen_ball.preimage euc4SndCLM.continuous)).mem_nhds
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (c i,0))).1 ∈ ball (c i) (a i) ∧
      (euc4ToEuc2Prod (euc2ProdToEuc4 (c i,0))).2 ∈ OpenD2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨mem_ball_self (ha i),mem_ball_self zero_lt_one⟩
  have hint (i) : O i ⊆ handleToEuc4 '' handleInterior := by
    intro z hz
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1,ball_subset_closedBall (hInt i hz.1)⟩,
      ⟨(euc4ToEuc2Prod z).2,ball_subset_closedBall hz.2⟩)
    exact ⟨p,⟨hInt i hz.1,hz.2⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  have hqi : Injective q := by
    intro i j he
    have hc := congrArg (fun z => (euc4ToEuc2Prod z).1) he
    simp only [q,euc4ToEuc2Prod_euc2ProdToEuc4] at hc
    by_contra h
    exact disjoint_left.mp (hSep h) (mem_ball_self (ha i)) (hc ▸ mem_ball_self (ha j))
  obtain ⟨B,σ,hR,_,hFix,hIn⟩ := cdxAstraV3B_realize_finite_cap_germs C q hqi O ho hint F hg
  obtain ⟨D,d,scale,hd,_,hSub,hOut,hPatch⟩ := cdxAstraV3B_finite_full_fibers_of_prescribed_germs
    B c a ha hInt hSep (fun i => F i ∘ cdxAstraV3B_coordinateFlip 0 (σ i)) hIn
  refine ⟨D,σ,d,scale,hd,hSub.trans hR.le,?_,hPatch⟩
  intro p hp
  rw [hOut _ hp,← B.disc.extMap_eq,← C.disc.extMap_eq]
  exact hFix _ fun i hi => (not_lt_of_ge (hp i)) (by
    have hx : (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ ball (c i) (a i) := hi.1
    simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,mem_ball,dist_eq_norm] using hx)

#print axioms cdxAstraV3B_prescribe_framed_patch_disks
end Poincare4DModern.Core
