import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_22_PunctureInteriorClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Upgrade the raw graph-crossing clearance to the full framed
puncture, preserving the exact attaching boundary. The closed shell
can meet that boundary; only its open framed interior is required
to avoid it. The entire resulting framing also avoids the retained
base itself, since its normal radius at the boundary is greater than one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

theorem cdx25B2_full_puncture_shell_clear
    (G : CInfFramedSphere M K) (D : SmoothCap4D b)
    (σ : ClosedD2 → SphereS2) (hσ : Injective σ)
    (hCore : ∀ q, D.disc.core q = G.core (σ q))
    (γ : Euc 2 → Euc 3) {R : ℝ} (hR : 1 < R)
    (hRange : ∀ u : ClosedD2, (σ u).1 ∉ γ '' Metric.ball (0 : Euc 2) R)
    (hBoundary : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → (σ u).1 = γ (R • u.1))
    (A : Set (Euc 2)) (hA : IsCompact A)
    (Fstr : Euc4 → M) {U : Set Euc4}
    (hFcd : ContinuousOn Fstr U) (hFinj : InjOn Fstr U)
    (hSub : euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R) ⊆ U)
    (hGraph : ∀ (q : SphereS2) (u v : Euc 2), u ∈ A → ‖v‖ ≤ R →
      G.core q = Fstr (euc2ProdToEuc4 (u,v)) → q.1 = γ v)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hCollar : ∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ →
      ‖(p.1 : Euc 2)‖ < 1 → ∃ z : Euc4, z ∈ U ∧
        R < ‖(euc4ToEuc2Prod z).2‖ ∧ D.disc.framing p = Fstr z)
    (hBdyChart : ∀ q : attachingRegion, ∃ z : Euc4, z ∈ U ∧
      R = ‖(euc4ToEuc2Prod z).2‖ ∧ b.map q = Fstr z) :
    ∃ D' : SmoothCap4D b,
      Disjoint (D'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R))) ∧
      Disjoint (Set.range D'.disc.framing)
        (Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
      D'.disc.core = D.disc.core ∧ discCoreMap4D D'.disc = discCoreMap4D D.disc ∧
      D'.disc.doublePoints = D.disc.doublePoints := by
  let Z := Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R))
  let Zret := Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1))
  have hZ : IsClosed Z :=
    (((hA.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFcd.mono hSub)).isClosed
  have hZretSub : Zret ⊆ Z := Set.image_mono (Set.image_mono
    (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall hR.le)))
  have hCoreZ : Disjoint (D.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) Z :=
    cdx25B2_punctured_core_clear_shell G D σ hσ hCore γ (zero_lt_one.trans hR) hRange hBoundary A Fstr hGraph
  have hEntry : Disjoint (D.disc.framing '' {p : StandardHandle |
      a ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2}) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    obtain ⟨z,hz,hzR,hzEq⟩ := hCollar p hp.1 (mem_ball_zero_iff.mp hp.2)
    have hqU := hSub hq
    have hqR : ‖(euc4ToEuc2Prod q).2‖ ≤ R := by
      obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := hq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact mem_closedBall_zero_iff.mp hv
    have hEq := hFinj hqU hz (he.trans hzEq)
    rw [hEq] at hqR
    exact not_lt_of_ge hqR hzR
  obtain ⟨D',hDopen,hDsub,hDcore,hDmap,hDdp⟩ :=
    cdxUltra25_thin_open_child_clear D hZ ha ha1 hCoreZ hEntry
  refine ⟨D',hDopen,?_,hDsub,hDcore,hDmap,hDdp⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ hRet
  by_cases hp : ‖(p.1 : Euc 2)‖ < 1
  · exact Set.disjoint_left.mp hDopen ⟨p,mem_ball_zero_iff.mpr hp,rfl⟩ (hZretSub hRet)
  · have hpEq : ‖(p.1 : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt hp)
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hpEq⟩
    obtain ⟨z,hz,hzR,hze⟩ := hBdyChart q
    obtain ⟨y,hy,hye⟩ := hRet
    have hyU : y ∈ U := by
      apply hSub
      exact Set.image_mono (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall hR.le)) hy
    have hy1 : ‖(euc4ToEuc2Prod y).2‖ ≤ 1 := by
      obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := hy
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact mem_closedBall_zero_iff.mp hv
    have hEq := hFinj hyU hz (hye.trans ((D'.disc.agrees_boundary q).trans hze))
    rw [hEq,← hzR] at hy1
    exact not_lt_of_ge hy1 hR

#print axioms cdx25B2_full_puncture_shell_clear
end Poincare4DModern.Core
