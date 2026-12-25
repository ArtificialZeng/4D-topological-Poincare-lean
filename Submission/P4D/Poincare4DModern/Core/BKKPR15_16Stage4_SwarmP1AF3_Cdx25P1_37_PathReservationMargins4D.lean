import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_34_PathSpecificChildATaper4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Two exact clearance adapters for the constructive path witness:
compact normal reservation to uniform tube width, and the actual
straightened entry to its interior slab / outer entry subregions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private r2b_09b_norm_snd_le from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09B_ChildAStraightenAndCoreInj4D
open private r2b_09c_snd_euc2Prod from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- A single compact normal reservation disjoint from a closed body
union gives a positive-width normal thickening over the ENTIRE
reserved radial interval. The width works for every C-curve subset
of the reservation, so it is independent of the final central offset. -/
theorem cdx25p1_compact_corridor_uniform_thickening
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (N : Set (Euc 2)) (hN : IsCompact N)
    (Z : Set M) (hZ : IsClosed Z) (lo hi : ℝ)
    (hClear : Disjoint (C.disc.framing '' {p : StandardHandle |
      lo ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ hi ∧ (p.2 : Euc 2) ∈ N}) Z) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ C' : Set (Euc 2), C' ⊆ N →
        Disjoint (C.disc.framing '' {p : StandardHandle |
          lo ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ hi ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ C'}) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let A : Set StandardHandle := C.disc.framing ⁻¹' Z ∩
    {p | lo ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ hi}
  let V := (fun p : StandardHandle => (p.2 : Euc 2)) '' A
  have hn : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
    (continuous_subtype_val.comp continuous_fst).norm
  have hA : IsCompact A := ((hZ.preimage C.disc.framing.continuous).inter
    ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))).isCompact
  have hV : IsClosed V := (hA.image (continuous_subtype_val.comp continuous_snd)).isClosed
  have hNV : N ⊆ Vᶜ := by
    intro w hw
    rintro ⟨p,hp,rfl⟩
    exact Set.disjoint_left.mp hClear ⟨p,⟨hp.2.1,hp.2.2,hw⟩,rfl⟩ hp.1
  obtain ⟨δ,hδ,hs⟩ := hN.exists_thickening_subset_open hV.isOpen_compl hNV
  refine ⟨δ,hδ,fun C' hC' => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p,⟨hp1,hp2,hp3⟩,rfl⟩ hpZ
  exact hs (Metric.thickening_subset_of_subset _ hC' hp3) ⟨p,⟨hpZ,hp1,hp2⟩,rfl⟩

/-- The actual straightened entry stays within its vertical angular
slab. This bound applies both to the blended portion and the true
near-attachment entry, with exactly the chosen entry bundle. -/
theorem cdx25p1_straight_entry_slab_bound
    {T : Euc4 → M} {V : Set Euc4} {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} {C : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition T V C (!isB)}
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} {sgn : Bool} {lo hi η_ext : ℝ}
    (B : R2BChildAEntryBundle tr τ φ s ε_s ε_t0 ε_t1 sgn lo hi η_ext)
    (hε : 0 < ε_t1) {z : Euc4}
    (hz1 : 29/32 ≤ ‖euc4FstCLM z‖) (hz2 : ‖euc4FstCLM z‖ ≤ 1)
    (hz3 : ‖euc4SndCLM z‖ ≤ 1) :
    let Q := r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn B.c_Lam
    |(euc4SndCLM (Q z)) 0 - 8*τ| < η_ext + 8*ε_t1 := by
  intro Q
  let Vp := r2b_09b_prodEntryMap τ φ s ε_t1 sgn B.c_Lam
  let w := childA_wIn τ s ε_t1 sgn (euc4SndCLM z)
  have hQ := (B.hQ_bounds z hz1 hz2 hz3).2.2.2.1
  have hP : euc4SndCLM (Vp z) = w := r2b_09c_snd_euc2Prod _ _
  have hd := (r2b_09b_norm_snd_le (Q z - Vp z)).trans_lt hQ
  rw [map_sub,hP] at hd
  have hcoord : |(euc4SndCLM (Q z) - w) 0| ≤ ‖euc4SndCLM (Q z) - w‖ :=
    Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
  have h1 : |(euc4SndCLM (Q z)) 0 - w 0| < η_ext := hcoord.trans_lt hd
  have h2 : |w 0 - 8*τ| ≤ 8*ε_t1 := by
    dsimp only [w]
    rw [childA_wIn_apply0]
    have he : 8*(τ+ε_t1*(if !sgn then Real.sin ((1/8:ℝ)*(euc4SndCLM z) 1)
        else -Real.sin ((1/8:ℝ)*(euc4SndCLM z) 1)))-8*τ =
        8*ε_t1*(if !sgn then Real.sin ((1/8:ℝ)*(euc4SndCLM z) 1)
        else -Real.sin ((1/8:ℝ)*(euc4SndCLM z) 1)) := by ring
    rw [he,abs_mul,abs_of_pos (mul_pos (by norm_num) hε)]
    apply mul_le_of_le_one_right (by positivity)
    split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one ((1/8:ℝ)*(euc4SndCLM z) 1)
  have htri := abs_add_le ((euc4SndCLM (Q z)) 0 - w 0) (w 0 - 8*τ)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Turn the two *actual* entry subregions into exact full entry
clearance. The compact slab must only be clear below the fixed
ceiling. The other input is a statement about the chosen entry map,
not about an entire collar. This avoids the genus-zero obstruction. -/
theorem cdx25p1_entry_clear_of_reserved_slab_and_outer_path
    {T : Euc4 → M} {V : Set Euc4} {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} {C : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition T V C (!isB)}
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} {sgn : Bool} {lo hi δ_τ : ℝ}
    (B : R2BChildAEntryBundle tr τ φ s ε_s ε_t0 ε_t1 sgn lo hi ((δ_τ - 8*ε_t1)/2))
    (hε : 0 < ε_t1) (hδ : 8*ε_t1 < δ_τ)
    (Z : Set M)
    (hInterior : ∀ q : Euc4, lo < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ < 1 →
      ‖euc4SndCLM q‖ < 15/16 → |(euc4SndCLM q) 0 - 8*τ| < δ_τ →
      ‖euc4FstCLM q‖ ≤ 1 - B.c_Lam/64 → C.disc.extMap q ∉ Z)
    (hOuter : ∀ z : Euc4, 59/64 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 →
      ‖euc4SndCLM z‖ ≤ 1 →
      C.disc.extMap (r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn B.c_Lam z) ∉ Z) :
    ∀ z : Euc4, 29/32 < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
      C.disc.extMap (r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn B.c_Lam z) ∉ Z := by
  intro z hz1 hz2 hz3
  by_cases h : 59/64 ≤ ‖euc4FstCLM z‖
  · exact hOuter z h hz2 hz3
  · have hB := B.hQ_bounds z hz1.le hz2.le hz3
    have hS := cdx25p1_straight_entry_slab_bound B hε hz1.le hz2.le hz3
    exact hInterior _ hB.1 hB.2.1 hB.2.2.1 (by linarith [hS])
      ((hB.2.2.2.2 hz2).2 (le_of_not_ge h))

#print axioms cdx25p1_compact_corridor_uniform_thickening
#print axioms cdx25p1_straight_entry_slab_bound
#print axioms cdx25p1_entry_clear_of_reserved_slab_and_outer_path
end Poincare4DModern.Core
