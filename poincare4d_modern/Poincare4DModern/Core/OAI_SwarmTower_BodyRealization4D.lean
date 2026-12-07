import Poincare4DModern.Core.OAI_SwarmTower_StandardBodyTower4D

/-! Actual two-stage intrinsic atlas data. The Euclidean genus tree is
selected with the exact genera of the supplied grope; root and child
atlas maps are built in M, not in a substitute standard grope. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

def actualHeight2GenusTree_ST (G : SmoothModelHeight2Grope4D b) : GenusTree_ST 2 :=
  .branch G.stage1.toThickened.genus G.stage1.genus_pos fun j f =>
    match f with
    | .first => .single (G.stage2A j).toThickened.genus (G.stage2A j).genus_pos
    | .second => .single (G.stage2B j).toThickened.genus (G.stage2B j).genus_pos

theorem exists_actualHeight2_model_ST (G : SmoothModelHeight2Grope4D b) :
    Nonempty (StdUncappedTowerBox_ST (actualHeight2GenusTree_ST G)) :=
  exists_std_uncapped_tower_box_ST _

/-- The base image cannot meet any non-seam torus point. This is the
geometric exclusion required by the intrinsic stage-to-stage atlas
transport, including at the inside rim of the puncture. -/
theorem actual_base_ne_torus_offSeam_ST (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) {y : M}
    (hy : y ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
    (θφ : BoundaryS1 × BoundaryS1) (v : Euc2)
    (hθφ : θφ ∈ torusPunctured2D) (hnb : θφ ∉ torusPuncturedBdry)
    (hv : ‖v‖ ≤ 1) :
    y ≠ S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
  intro he
  have hm : y ∈ S.torusMap j '' modelPuncturedTorus4D :=
    ⟨_, ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩, he.symm⟩
  have hi := (S.base_inter_torus j).le ⟨hy, hm⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpy⟩ := hi
  have hp' : ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖ =
      punctureRadius S.toThickened.genus := hp
  let g := S.toThickened.genus
  have hr := punctureRadius_pos S.genus_pos
  let u := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
  have hu : ‖u‖ = 1 := by
    dsimp [u, g]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hp', inv_mul_cancel₀ hr.ne']
  let a : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, p.2),
    mem_sphere_zero_iff_norm.mpr hu⟩
  have ha : punctureSeamMap g S.genus_pos j a = p := by
    apply Prod.ext <;> apply Subtype.ext
    · change punctureCenter g j + punctureRadius g • u = (p.1 : Euc2)
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    · rfl
  let q := (S.seamParam j ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).1
  have hq : q ∈ torusPuncturedBdry := (S.seamParam j ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).2
  have hseam : y = S.torusMap j (torusThickMap q.1.1 q.2.1 p.2.1) := by
    rw [← hpy, ← ha, S.seam_glue]
    rfl
  have hqmem : torusThickMap q.1.1 q.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
    ⟨(q,p.2), ⟨le_of_eq hq.symm, mem_univ _⟩, rfl⟩
  have ht := S.injOn_torus j
    (show torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D from
      ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, mem_univ _⟩, rfl⟩)
    hqmem (he.symm.trans hseam)
  have hpair := congrArg Prod.fst (torusThickMap_injOn
    (a₁ := (θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩))
    (a₂ := (q, p.2)) ht)
  change θφ = q at hpair
  exact hnb (hpair.symm ▸ hq)

/-- Actual intrinsic parent atlas, in its unit normal coordinates. -/
theorem exists_actual_rootAtlas_ST (S : SmoothModelSurfaceStage4D b) :
    ∃ _E : IntrinsicOAIStageEmbedding_A9 S (1 / 8) (by norm_num) (by norm_num)
      false id (fun _ w => WithLp.toLp 2 ![w.re, (if true then (1 : ℝ) else -1) * w.im])
      (fun w => WithLp.toLp 2 ![w.re, (if true then (1 : ℝ) else -1) * w.im]), True := by
  let N_id : ℂ → Euc2 := fun w => WithLp.toLp 2 ![w.re, (if true then (1 : ℝ) else -1) * w.im]
  have hNid_eq : N_id = fun w => euc2ToComplex_A9.symm w := by
    funext w; ext i; fin_cases i <;> simp [N_id]
  have hNid_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => N_id p.2) (Set.univ ×ˢ ball (0 : ℂ) (1 / 2)) := by
    rw [hNid_eq]; exact (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd).contDiffOn
  have hNid_zero : N_id 0 = 0 := by rw [hNid_eq]; exact map_zero _
  have hNid_le1 : ∀ w ∈ ball (0 : ℂ) (1 / 2), ‖N_id w‖ ≤ 1 := fun w hw => by
    rw [hNid_eq, LinearIsometryEquiv.norm_map]; linarith [mem_ball_zero_iff.mp hw]
  have hNid_bij : ∀ w ∈ ball (0 : ℂ) (1 / 2), Function.Bijective (fderiv ℝ N_id w) := fun w _ => by
    rw [hNid_eq]
    change Function.Bijective (fderiv ℝ euc2ToComplex_A9.symm.toContinuousLinearEquiv w)
    rw [euc2ToComplex_A9.symm.toContinuousLinearEquiv.fderiv]; exact euc2ToComplex_A9.symm.bijective
  obtain ⟨E⟩ := exists_intrinsic_oai_stage_embedding_A9 S (1 / 8) (by norm_num) (by norm_num)
    false (G_outer := id)
    (hG_cd := contDiffOn_id) (hG_norm := fun _ _ => rfl) (hG_id := fun _ _ _ => rfl)
    (hG_inj := injOn_id _) (hG_bij := fun _ _ => by rw [fderiv_id]; exact Function.bijective_id)
    (R_v := 1 / 2) (hRv_pos := by norm_num)
    (N_norm := fun _ w => N_id w) (N_in := N_id)
    (hN_cd := hNid_cd) (hN_zero := fun _ => hNid_zero) (hN_in := fun _ _ _ _ => rfl)
    (hN_le1 := fun _ w hw => hNid_le1 w hw) (hN_bij := fun _ w hw => hNid_bij w hw)
  exact ⟨E, trivial⟩

/-- Per-outlet intrinsic transport is unconditional for the actual grope
once the root has been made by A9. The two exclusions in the Stage-2
theorem follow from the frozen grope intersection identities. -/
theorem actual_childAtlas_ST (G : SmoothModelHeight2Grope4D b)
    (E : IntrinsicOAIStageEmbedding_A9 G.stage1 (1 / 8) (by norm_num) (by norm_num)
      false id (fun _ w => WithLp.toLp 2 ![w.re, (if true then (1 : ℝ) else -1) * w.im])
      (fun w => WithLp.toLp 2 ![w.re, (if true then (1 : ℝ) else -1) * w.im]))
    (j : Fin G.stage1.toThickened.genus) (f : TorusFactor) :
    let S₁ := G.stage1
    let S₂ : SmoothModelSurfaceStage4D (match f with
        | .first => S₁.toThickened.basisA j
        | .second => S₁.toThickened.basisB j) :=
      match f with | .first => G.stage2A j | .second => G.stage2B j
    let side : Bool := match f with | .first => false | .second => true
    let C₁ := oaiHandleSites_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) (by norm_num)
    let p_j := oaiHandleSite_scaled_A9 S₁.toThickened.genus S₁.genus_pos (1 / 8) (by norm_num) j
    let C₂ := oaiHandleSites_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) (by norm_num)
    ∃ E₂ : IntrinsicStageAtlas_ST S₂ (1 / 8) (by norm_num) (by norm_num) (stage2OutImSign_ST side (E.oriPos j) true),
      (E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E.Ψ ∘ C₁.outletChart p_j f 1) ∧
      (E₂.Ψ '' C₂.zeroSection ⊆ S₂.toThickened.thickening ∪ S₁.torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (E₂.Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) (E.Ψ '' C₁.zeroSection) ∧
      (∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
        E₂.Ψ x ∈ S₂.toThickened.thickening ∨
        ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
          θφ ∈ torusPunctured2D ∧
          1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
          ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
          E₂.Ψ x = S₁.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) := by
  intro S₁ S₂ side C₁ p_j C₂
  have hInter : S₂.toThickened.thickening ∩ S₁.toThickened.thickening =
      range (match f with | .first => S₁.toThickened.basisA j | .second => S₁.toThickened.basisB j).map := by
    cases f
    · exact G.stage2A_inter_stage1 j
    · exact G.stage2B_inter_stage1 j
  have hDisj : Disjoint (E.Ψ '' C₁.zeroSection)
      (S₂.toThickened.thickening \ range (match f with
        | .first => S₁.toThickened.basisA j | .second => S₁.toThickened.basisB j).map) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    exact hy'.2 (hInter.le ⟨hy'.1, E.zeroSection_sub_thickening hy⟩)
  exact exists_stage2_atlas_ST G.stage1 E.toAtlas_ST j f S₂ hInter hDisj
    (fun z hz θφ v ht hd hv _ => actual_base_ne_torus_offSeam_ST G.stage1 j
      (E.zeroSection_base_sub z hz) θφ v ht (by
        intro he; change ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 at he
        linarith) hv)

#print axioms exists_actualHeight2_model_ST
#print axioms actual_base_ne_torus_offSeam_ST
#print axioms exists_actual_rootAtlas_ST
#print axioms actual_childAtlas_ST

end Poincare4DModern.Core
