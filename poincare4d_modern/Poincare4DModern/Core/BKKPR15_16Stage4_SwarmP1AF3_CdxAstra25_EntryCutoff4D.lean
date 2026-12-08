import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

/-! A uniform upper radius for the image of the closed straightened entry. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M}
  {b : FramedDiskBoundary M K_obs} {C_opp : SmoothCap4D b} {isB : Bool}
  {tr : S2BCollarTransition G V_inj C_opp (!isB)}
  {τ φ s ε_s ε_t0 ε_t1 r_lo r_cor_hi η_ext : ℝ} {sgn : Bool}

/-- The entry map stays uniformly inside radius one on the full closed
entry handle, including the entire normal fiber at the attaching circle. -/
theorem cdxAstra25_entry_cutoff
    (B : R2BChildAEntryBundle tr τ φ s ε_s ε_t0 ε_t1 sgn r_lo r_cor_hi η_ext) :
    ∃ R : ℝ, 1 - B.c_Lam / 64 ≤ R ∧ R < 1 ∧
      ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 →
        ‖euc4SndCLM z‖ ≤ 1 →
        ‖euc4FstCLM (r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn B.c_Lam z)‖ ≤ R := by
  let D : Set Euc4 := {z | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  let Q := r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn B.c_Lam
  have hcl : IsClosed D := (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
    ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hD : IsCompact D := (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl (by
    intro z hz
    change 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1 at hz
    rw [mem_closedBall_zero_iff]
    nlinarith only [v0_euc4_norm_sq_split z,
      sq_le_sq' (by linarith [norm_nonneg (euc4FstCLM z)] : -1 ≤ ‖euc4FstCLM z‖) hz.2.1,
      sq_le_sq' (by linarith [norm_nonneg (euc4SndCLM z)] : -1 ≤ ‖euc4SndCLM z‖) hz.2.2])
  have hne : D.Nonempty := by
    refine ⟨euc2ProdToEuc4 (torusBaseE0,0),?_⟩
    change 29 / 32 ≤ ‖(euc4ToEuc2Prod _).1‖ ∧ ‖(euc4ToEuc2Prod _).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod _).2‖ ≤ 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_torusBaseE0,norm_zero]
    norm_num
  have hQ : ContinuousOn (fun z => ‖euc4FstCLM (Q z)‖) D :=
    euc4FstCLM.continuous.norm.comp_continuousOn (B.hQ_cd.continuousOn.mono B.hKent_UQ)
  obtain ⟨z,hz,hmax⟩ := hD.exists_isMaxOn hne hQ
  let R := max (1 - B.c_Lam / 64) ‖euc4FstCLM (Q z)‖
  refine ⟨R,le_max_left _ _,max_lt (by linarith [B.hc_pos])
    (B.hQ_bounds z hz.1 hz.2.1 hz.2.2).2.1,?_⟩
  intro w h1 h2 h3
  exact (hmax (show w ∈ D from ⟨h1,h2,h3⟩)).trans (le_max_right _ _)

#print axioms cdxAstra25_entry_cutoff
end Poincare4DModern.Core
