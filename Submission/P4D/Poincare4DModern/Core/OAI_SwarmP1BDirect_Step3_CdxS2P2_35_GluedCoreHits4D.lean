import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_LocalPert4D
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

set_option maxHeartbeats 1000000 in
/-- Transverse hits and their finite incidence transfer across the radial
inner-cap gluing. No differentiability of a piecewise formula at the
seam is needed: the target patch misses the entire outer core annulus. -/
theorem cdxS2P2_glued_core_hits
    {K : Set M} {A H : Type}
    {b₀ bᵢ bG : A → FramedDiskBoundary M K}
    (C : ∀ a, SmoothCap4D (b₀ a)) (I : ∀ a, SmoothCap4D (bᵢ a)) (G : ∀ a, SmoothCap4D (bG a))
    {bF : H → FramedDiskBoundary M K} (F : ∀ h, CInfFramedDisc (bF h))
    (s : A → ℝ) (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a < 1)
    (hOuter : ∀ a (x : ClosedD2), s a ≤ ‖x.1‖ → (G a).disc.core x = (C a).disc.core x)
    (hInner : ∀ a (x : ClosedD2) (hx : ‖x.1‖ ≤ s a), (G a).disc.core x =
      (I a).disc.core ⟨(s a)⁻¹ • x.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hs0 a).le),inv_mul_le_iff₀ (hs0 a),mul_one]; exact hx)⟩)
    (hSep : ∀ a h, Disjoint ((C a).disc.core '' {x : ClosedD2 | s a ≤ ‖x.1‖}) (range (F h).core))
    (hHits : ∀ a h (x : ClosedD2), (I a).disc.core x ∈ range (F h).core →
      ∃ u ∈ OpenD2, discCoreMap4D (F h) u = (I a).disc.core x)
    (hTr : ∀ a h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D (I a).disc) (discCoreMap4D (F h)) x.1 u)
    (hFin : ∀ h, {p : A × ClosedD2 | (I p.1).disc.core p.2 ∈ range (F h).core}.Finite) :
    (∀ a h (x : ClosedD2), (G a).disc.core x ∈ range (F h).core →
      ∃ u ∈ OpenD2, discCoreMap4D (F h) u = (G a).disc.core x) ∧
    (∀ a h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D (G a).disc) (discCoreMap4D (F h)) x.1 u) ∧
    (∀ h, {p : A × ClosedD2 | (G p.1).disc.core p.2 ∈ range (F h).core}.Finite) := by
  classical
  have hlt (a : A) (h : H) (x : ClosedD2) (hx : (G a).disc.core x ∈ range (F h).core) :
      ‖x.1‖ < s a := by
    by_contra hn
    have hh : s a ≤ ‖x.1‖ := not_lt.mp hn
    exact disjoint_left.mp (hSep a h) ⟨x,hh,(hOuter a x hh).symm⟩ hx
  let inv (a : A) (x : ClosedD2) (hx : ‖x.1‖ ≤ s a) : ClosedD2 :=
    ⟨(s a)⁻¹ • x.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hs0 a).le),inv_mul_le_iff₀ (hs0 a),mul_one]; exact hx)⟩
  let sc (a : A) (x : ClosedD2) : ClosedD2 :=
    ⟨s a • x.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (hs0 a).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x.2) (hs0 a).le).trans
        (by rw [mul_one]; exact (hs1 a).le))⟩
  have hsc (a : A) (x : ClosedD2) (hx : ‖x.1‖ ≤ s a) : sc a (inv a x hx) = x := by
    apply Subtype.ext
    change s a • ((s a)⁻¹ • x.1) = x.1
    rw [smul_smul,mul_inv_cancel₀ (hs0 a).ne',one_smul]
  refine ⟨?_,?_,?_⟩
  · intro a h x hx
    have hn := (hlt a h x hx).le
    have he := hInner a x hn
    obtain ⟨u,hu,hh⟩ := hHits a h (inv a x hn) (he ▸ hx)
    exact ⟨u,hu,hh.trans he.symm⟩
  · intro a h x u hu he
    have heq : (G a).disc.core x = (F h).core ⟨u,ball_subset_closedBall hu⟩ :=
      (discCoreMap4D_eq_core _ x).symm.trans (he.trans (discCoreMap4D_eq_core _ ⟨u,ball_subset_closedBall hu⟩))
    have hx := hlt a h x ⟨_,heq.symm⟩
    have hTrsc : IsManifoldTransverseAt 4 (fun w : Euc2 => discCoreMap4D (I a).disc ((s a)⁻¹ • w))
        (discCoreMap4D (F h)) x.1 u := by
      have ht := hTr a h (inv a x hx.le) u hu
      have hc : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (discCoreMap4D (I a).disc) :=
        (I a).disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      simpa only [sub_zero] using isManifoldTransverseAt_comp_affInv_left (r := s a) (c := 0) (x := x.1) (hs0 a) hc
        (by simpa [inv] using ht)
    have hN : (fun w : Euc2 => discCoreMap4D (I a).disc ((s a)⁻¹ • w)) =ᶠ[𝓝 x.1] discCoreMap4D (G a).disc := by
      have hOpen : IsOpen {w : Euc2 | ‖w‖ < s a} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hOpen.mem_nhds hx] with w hw
      have hw' : ‖w‖ < s a := hw
      let v : ClosedD2 := ⟨w,mem_closedBall_zero_iff.mpr (hw'.le.trans (hs1 a).le)⟩
      have hV : ‖v.1‖ ≤ s a := hw'.le
      change discCoreMap4D (I a).disc (inv a v hV).1 = discCoreMap4D (G a).disc v.1
      rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core]
      exact (hInner a v hV).symm
    exact isManifoldTransverseAt_congr_eventuallyEq hN EventuallyEq.rfl hTrsc he
  · intro h
    apply ((hFin h).image (fun p : A × ClosedD2 => (p.1,sc p.1 p.2))).subset
    rintro ⟨a,x⟩ hx
    have hn := (hlt a h x hx).le
    have he := hInner a x hn
    refine ⟨(a,inv a x hn),?_,?_⟩
    · change (I a).disc.core (inv a x hn) ∈ range (F h).core
      exact he ▸ hx
    · exact Prod.ext rfl (hsc a x hn)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_glued_core_hits
