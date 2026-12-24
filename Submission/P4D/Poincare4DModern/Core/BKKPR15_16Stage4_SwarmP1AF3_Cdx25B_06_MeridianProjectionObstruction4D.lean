import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A degree-one projection test for the arbitrary-body interface.
A local collar and a local diffeomorphism do not by themselves fill a
longitude: the filling must leave any region on which its degree-one
projection stays nonzero. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A disk extension of the unit circle must hit zero. -/
theorem cdx25B_disk_extension_hits_zero
    (f : ClosedD2 → Euc 2) (hf : Continuous f)
    (hb : ∀ w : BoundaryS1, f (boundaryS1ToD2 w) = w.1) :
    ∃ u : ClosedD2, f u = 0 := by
  by_contra h
  push Not at h
  let g : ClosedD2 → Euc 2 := fun u => -(‖f u‖⁻¹ • f u)
  have hg_norm (u : ClosedD2) : ‖g u‖ = 1 := by
    dsimp [g]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h u))]
  let G : ClosedD2 → ClosedD2 :=
    fun u => ⟨g u, mem_closedBall_zero_iff.mpr (hg_norm u).le⟩
  have hg_cont : Continuous g := ((hf.norm.inv₀ (fun u => norm_ne_zero_iff.mpr (h u))).smul hf).neg
  have hG : Continuous G := hg_cont.subtype_mk _
  obtain ⟨u, hu⟩ := brouwer_fixed_point_closedBall G hG
  have hu_eq : g u = u.1 := congrArg Subtype.val hu
  have hun : ‖u.1‖ = 1 := hu_eq ▸ hg_norm u
  let w : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hun⟩
  have hw : boundaryS1ToD2 w = u := Subtype.ext rfl
  have hfu : f u = u.1 := by simpa only [hw] using hb w
  dsimp [g] at hu_eq
  rw [hfu, hun, inv_one, one_smul] at hu_eq
  have heq : (u.1 : Euc 2) + u.1 = 0 := calc
    _ = (-u.1) + u.1 := congrArg (fun a : Euc 2 => a + u.1) hu_eq.symm
    _ = 0 := neg_add_cancel _
  have hh : (2 : ℝ) • (u.1 : Euc 2) = 0 := by simpa only [two_smul] using heq
  have hn := congrArg (fun z : Euc 2 => ‖z‖) hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hun, norm_zero] at hn
  norm_num at hn

/-- In the canonical shell chart, the B-basis core has second coordinate
equal to its circle parameter. Any continuous filling must exit the
standard torus chart domain, which excludes that coordinate's zero. -/
theorem cdx25B_modelB_requires_leave_torus_dom
    (F : C(ClosedD2, Euc4))
    (hB : ∀ w : BoundaryS1, F (boundaryS1ToD2 w) =
      torusBasisBMap ⟨(boundaryS1ToD2 w, ⟨0, mem_closedBall_self zero_le_one⟩), w.2⟩) :
    ∃ u : ClosedD2, F u ∉ torusThickOpenDom := by
  obtain ⟨u, hu⟩ := cdx25B_disk_extension_hits_zero (euc4SndCLM ∘ F)
    (euc4SndCLM.continuous.comp F.continuous) (fun w => by
      change euc4SndCLM (F (boundaryS1ToD2 w)) = w.1
      rw [hB]
      unfold torusBasisBMap torusThickMap
      simp only [PiLp.zero_apply, mul_zero, rotAngle2D_zero]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (_, _))).2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [torusAntiE0, boundaryS1ToD2])
  refine ⟨u, fun h => ?_⟩
  change euc4SndCLM (F u) = 0 at hu
  have hn := h.2.2.1
  change (1 / 2 : ℝ) < ‖euc4SndCLM (F u)‖ at hn
  rw [hu, norm_zero] at hn
  linarith

section LiteralBody

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- A global degree-one projection on any proposed B seam forces a zero
in the open complement of every Stage-1 thickening, every Stage-2 body
and the Stage-1 external obstacle. This is necessary for the literal
ChildB data, irrespective of how the cap is constructed. -/
theorem cdx25B_childB_forces_exterior_zero
    (Body : Extra05ESub25BodyData G)
    (Child : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (π : M → Euc 2) (hπ : Continuous π)
    (hB : ∀ w : BoundaryS1, π (((Body.branch x).bB j).map
      ⟨(boundaryS1ToD2 w, ⟨0, mem_closedBall_self zero_le_one⟩), w.2⟩) = w.1) :
    ∃ z : M, π z = 0 ∧
      (∀ l, z ∉ (S1.T l).stage.toThickened.thickening) ∧
      (∀ y, z ∉ (Body.branch y).bodyEnv) ∧
      z ∉ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
  let C := Child.CB x j
  obtain ⟨u, hu⟩ := cdx25B_disk_extension_hits_zero (π ∘ C.disc.core)
    (hπ.comp C.disc.core.continuous) (fun w => by
      change π (C.disc.core (boundaryS1ToD2 w)) = w.1
      exact (congrArg π (C.disc.core_agrees_boundary w)).trans (hB w))
  have hu_open : u.1 ∈ OpenD2 := by
    by_contra h
    have hn : ‖u.1‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2)
        (le_of_not_gt fun hlt => h (mem_ball_zero_iff.mpr hlt))
    let w : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hn⟩
    have hw : boundaryS1ToD2 w = u := Subtype.ext rfl
    have hh : π (C.disc.core u) = u.1 := by
      rw [← hw, C.disc.core_agrees_boundary]
      exact hB w
    change π (C.disc.core u) = 0 at hu
    rw [hu] at hh
    rw [← hh, norm_zero] at hn
    norm_num at hn
  have hmem : C.disc.core u ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, rfl⟩
  exact ⟨C.disc.core u, hu,
    fun l => Set.disjoint_left.mp (Child.hOpen_disj_stage1 x j l) hmem,
    fun y => Set.disjoint_left.mp (Child.hOpen_disj_body x j y) hmem,
    Set.disjoint_left.mp (Child.hOpen_disj_ext x j) hmem⟩

/-- Exact conditional obstruction: if all projection zeros are in the
forbidden carrier, the literal cap package cannot exist. -/
theorem cdx25B_no_childB_of_projection_barrier
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (π : M → Euc 2) (hπ : Continuous π)
    (hB : ∀ w : BoundaryS1, π (((Body.branch x).bB j).map
      ⟨(boundaryS1ToD2 w, ⟨0, mem_closedBall_self zero_le_one⟩), w.2⟩) = w.1)
    (hzero : ∀ z, π z = 0 →
      (∃ l, z ∈ (S1.T l).stage.toThickened.thickening) ∨
      (∃ y, z ∈ (Body.branch y).bodyEnv) ∨
      z ∈ SwarmV5Close.v5cStage1ExtObstacle S1 x.1) :
    ¬ Nonempty (Extra05ESub25ChildBData Body) := by
  rintro ⟨Child⟩
  obtain ⟨z, hz, h1, h2, h3⟩ := cdx25B_childB_forces_exterior_zero Body Child x j π hπ hB
  rcases hzero z hz with ⟨l, hl⟩ | ⟨y, hy⟩ | he
  · exact h1 l hl
  · exact h2 y hy
  · exact h3 he

end LiteralBody

#print axioms cdx25B_disk_extension_hits_zero
#print axioms cdx25B_modelB_requires_leave_torus_dom
#print axioms cdx25B_childB_forces_exterior_zero
#print axioms cdx25B_no_childB_of_projection_barrier
end Poincare4DModern.Core
