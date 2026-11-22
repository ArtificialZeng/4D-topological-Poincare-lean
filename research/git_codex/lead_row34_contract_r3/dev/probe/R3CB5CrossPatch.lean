import R3CB4DoubleChart
import R3CB5CrossingTree
import Poincare4D.CrossGauge

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34.R2 (Plane FourSpace intersectionSign)
open GlobalSelfPlumbing (normalRadius portRadius LocalPatch)

abbrev ModelCross := KinkyPlumbing.closedCrossSet normalRadius portRadius

private theorem normal_le_port : normalRadius ≤ portRadius := by norm_num [normalRadius,portRadius]
private theorem port_pos : 0 < portRadius := by norm_num [portRadius]

/-- Small copies of the canonical closed cross in an arbitrary product ball.
The rescaling is uniform in both normal sheets. -/
def scaledCross {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    C(↥ModelCross, ↥(ball (0 : Plane) r₁ ×ˢ ball (0 : Plane) r₂)) := by
  let scale := min r₁ r₂ / (2 * portRadius)
  have hsmall : 0 < min r₁ r₂ := lt_min h₁ h₂
  have hlam : 0 < scale := div_pos hsmall (mul_pos zero_lt_two port_pos)
  have hscale : scale * portRadius = min r₁ r₂ / 2 := by
    dsimp [scale]
    field_simp [port_pos.ne']
  refine ⟨fun p => ⟨(scale • p.val.1, scale • p.val.2), ?_⟩, ?_⟩
  · have hb : ‖p.val.1‖ ≤ portRadius ∧ ‖p.val.2‖ ≤ portRadius := by
      rcases p.property with h | h
      · exact ⟨h.1, h.2.trans normal_le_port⟩
      · exact ⟨h.1.trans normal_le_port, h.2⟩
    rw [mem_prod, mem_ball_zero_iff, mem_ball_zero_iff]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam.le]
    have hs : min r₁ r₂ / 2 < min r₁ r₂ := by linarith
    have hbound : scale * portRadius < min r₁ r₂ := by rw [hscale]; exact hs
    exact ⟨((mul_le_mul_of_nonneg_left hb.1 hlam.le).trans_lt hbound).trans_le (min_le_left _ _),
      ((mul_le_mul_of_nonneg_left hb.2 hlam.le).trans_lt hbound).trans_le (min_le_right _ _)⟩
  · exact ((continuous_const_smul _).comp (continuous_fst.comp continuous_subtype_val) |>.prodMk
        ((continuous_const_smul _).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

private theorem scale_nonzero {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    min r₁ r₂ / (2 * portRadius) ≠ 0 := (div_pos (lt_min h₁ h₂) (mul_pos zero_lt_two port_pos)).ne'

theorem scaledCross_embedding {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    IsEmbedding (scaledCross h₁ h₂) := by
  let _ : CompactSpace ↥ModelCross :=
    isCompact_iff_compactSpace.mp (ClosedCrossBall.isCompact_closedCrossSet normalRadius portRadius)
  refine ((scaledCross h₁ h₂).continuous.isClosedEmbedding ?_).isEmbedding
  intro p q he
  have hpq := congrArg Subtype.val he
  change (min r₁ r₂ / (2 * portRadius)) • p.val = (min r₁ r₂ / (2 * portRadius)) • q.val at hpq
  exact Subtype.ext ((smul_right_injective FourSpace (scale_nonzero h₁ h₂)) hpq)

theorem scaledCross_axes {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (p : ↥ModelCross) :
    ((scaledCross h₁ h₂ p).val.1 = 0 ∨ (scaledCross h₁ h₂ p).val.2 = 0) ↔
      p.val.1 = 0 ∨ p.val.2 = 0 := by
  change ((min r₁ r₂ / (2 * portRadius)) • p.val.1 = 0 ∨
    (min r₁ r₂ / (2 * portRadius)) • p.val.2 = 0) ↔ _
  rw [smul_eq_zero_iff_right (scale_nonzero h₁ h₂), smul_eq_zero_iff_right (scale_nonzero h₁ h₂)]

/-- At each actual normal crossing, the signed compact kinky patch embeds in
the prescribed neighbourhood. Its spine read is exactly the two coordinate
arms of the original moved family. -/
theorem signedKinkPatch_at_doublePoint {Q : LevelTree} {E : Row3Geometry Q}
    (M : MovedCores E) (a : PortIndex Q 1) (i : Fin (M.crossings a).count)
    (U : Set (Complement Q)) (hU : IsOpen U)
    (hx : M.core a ((M.crossings a).first i) ∈ U) :
    let negative := decide (intersectionSign (M.immersion a) (M.immersion a)
      ((M.crossings a).first i) ((M.crossings a).second i) = -1)
    ∃ e : C(LocalPatch negative,Complement Q), IsEmbedding e ∧ range e ⊆ U ∧
      (∀ p, e p ∈ movedUnion M ↔
        (KinkyPlumbing.closedRealization negative normal_le_port p).1 = 0 ∨
        (KinkyPlumbing.closedRealization negative normal_le_port p).2 = 0) := by
  intro negative
  obtain ⟨C,h₁,h₂,_,hC,_⟩ := doublePoint_chart M a i U hU hx
  let e₀ := KinkyPlumbing.closedPlumbingHomeomorph negative normal_le_port
  let K := scaledCross C.hr₁ C.hr₂
  let φ : C(↥(ball (0 : Plane) C.r₁ ×ˢ ball (0 : Plane) C.r₂),Complement Q) :=
    ⟨C.Φ,C.emb.continuous⟩
  let e := φ.comp (K.comp ⟨e₀,e₀.continuous⟩)
  refine ⟨e,C.emb.isEmbedding.comp ((scaledCross_embedding C.hr₁ C.hr₂).comp e₀.isEmbedding),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact hC ⟨K (e₀ p),rfl⟩
  · intro p
    change C.Φ (K (e₀ p)) ∈ movedUnion M ↔ _
    rw [C.core,h₁,h₂]
    simp only [Set.mem_singleton_iff]
    change (K (e₀ p)).val.1 = 0 ∨ (K (e₀ p)).val.2 = 0 ↔
      (e₀ p).val.1 = 0 ∨ (e₀ p).val.2 = 0
    exact scaledCross_axes C.hr₁ C.hr₂ (e₀ p)

end Poincare4D.Row34R3
