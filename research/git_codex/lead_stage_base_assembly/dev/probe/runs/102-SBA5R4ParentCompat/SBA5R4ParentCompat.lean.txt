import SBA5R4BoundaryReduction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ParentCollarLead

theorem parentCompatibilityTargetR4_holds : ParentCompatibilityTargetR4 := by
  have hCanon : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
      (P : ParentCollarR2 sign k N), ParentJunctionCertified P → ∀ τ b,
      Compat (rawParentChart P τ) ((SBase.blockPatch sign b).half) := by
    intro n sign k N P hP τ b
    have hneg := P.smooth_neg τ b
    apply mem_groupoid_of_pregroupoid.mpr
    constructor <;> intro y hy <;> fun_prop
  apply parentCompatibilityTargetR4_of_shape_compat hCanon
  intro n sign k N P hP τ e he
  apply parent_compat_of_canonical_and_boundary P τ e (shape_good he) (hCanon n sign k N P hP τ)
  intro x hx hxe hb
  rw [rawParentChart_source] at hx
  obtain ⟨q,hq,hqx⟩ := hx
  have hzero : q.1.im = 0 := (P.boundary q ⟨hq.1.1,RevPC.parentPiece_im hq.1⟩).mp (by rw [hqx]; exact hb)
  have hnorm : ExplicitFiniteGeneratorTubes.radius sign k < ‖q.2‖ :=
    hq.1.2.resolve_left (by rw [hzero]; exact lt_irrefl _)
  have hregular := parent_regular P hq.1
  obtain ⟨localInv,hLocal⟩ := parent_local_model_inverse P
  have hLocalq := hLocal q hq.1
  have hCone := parent_cone_inverse P hP
  exact?
end Poincare4D.SBA5.R4
