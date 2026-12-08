import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D

/-! A strict contraction of the normal disk puts the entire closed donor
inside the ambient interior of its original thickening. This includes
the normal boundary at the receiving rim. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private v6attack_image_mem_nhds_of_bij from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D
open private torusThickInv_norm_coords from Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D

private theorem normal_interior {θ φ v : Euc2}
    (ht : ‖θ‖ = 1) (hp : ‖φ‖ = 1) (hv : ‖v‖ < 1) :
    torusThickMap θ φ v ∈ interior swarmFullThickTorus4D := by
  let U := torusThickOpenDom ∩ torusThickInvV ⁻¹' ball (0:Euc2) 1
  have hV : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hU : IsOpen U := hV.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_ball
  refine mem_interior.mpr ⟨U,?_,hU,torusThickMap_mem_openDom ht hp hv.le,?_⟩
  · intro z hz
    obtain ⟨hθ,hφ,_⟩ := torusThickInv_norm_coords hz.1
    exact ⟨_,_,_,hθ,hφ,(mem_ball_zero_iff.mp hz.2).le,(torusThickMap_rightInverse hz.1).symm⟩
  · change torusThickInvV (torusThickMap θ φ v) ∈ ball 0 1
    rw [(torusThickInv_leftInverse ht hp hv.le).2.2]
    exact mem_ball_zero_iff.mpr hv

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Q : P1APreparedStage3Output_v5 η P} {l : Q.Q.S.κ} {s : Bool}
  {α ρ : ℝ} {ha : |α| ≤ 1/16} {hw : 0 < ρ} {hw' : ρ ≤ 1/32}

/-- The whole contracted physical donor has an ambient margin, including
above angular points in the puncture. -/
theorem cdxAstra25_contracted_full_donor_interior
    (T : SwarmV5.SwarmLiftedParallelTorus Q l s α ρ ha hw hw')
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    (T.torusMap ∘ torusNormalScale d) '' swarmFullThickTorus4D ⊆
      interior (T.torusMap '' swarmFullThickTorus4D) := by
  rintro _ ⟨_,⟨θ,φ,v,hθ,hφ,hv,rfl⟩,rfl⟩
  rw [comp_apply,torusNormalScale_torusThickMap hθ hφ hv]
  have hnorm : ‖d • v‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_of_le_one_right hd.le hv).trans_lt hd'
  have h := normal_interior hθ hφ hnorm
  have hz := T.htor_dom_full (interior_subset h)
  exact mem_interior_iff_mem_nhds.mpr (v6attack_image_mem_nhds_of_bij
    T.htor_open hz T.htor_cd (T.htor_bij _ hz) (mem_interior_iff_mem_nhds.mp h))

/-- Uniform margin for all seam parameters on one contracted donor.
The width can depend on the donor and the contraction. -/
theorem cdxAstra25_contracted_donor_metric_margin
    (T : SwarmV5.SwarmLiftedParallelTorus Q l s α ρ ha hw hw')
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ ε > (0:ℝ), cthickening ε ((T.torusMap ∘ torusNormalScale d) '' swarmFullThickTorus4D)
      ⊆ interior (T.torusMap '' swarmFullThickTorus4D) := by
  have hMap : MapsTo (torusNormalScale d) swarmFullThickTorus4D T.torusOpenDom := by
    rintro _ ⟨θ,φ,v,hθ,hφ,hv,rfl⟩
    apply T.htor_dom_full
    rw [torusNormalScale_torusThickMap hθ hφ hv]
    refine ⟨_,_,_,hθ,hφ,?_,rfl⟩
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_of_le_one_right hd.le hv).trans hd'.le
  have hCont := T.htor_cd.continuousOn.comp ((contDiffOn_torusNormalScale d).continuousOn.mono
    (fun _ hz => (swarmFullThickTorus4D_subset_openDom hz).1)) hMap
  exact (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn hCont
    ).exists_cthickening_subset_open isOpen_interior (cdxAstra25_contracted_full_donor_interior T hd hd')

#print axioms cdxAstra25_contracted_full_donor_interior
#print axioms cdxAstra25_contracted_donor_metric_margin
end Poincare4DModern.Core
