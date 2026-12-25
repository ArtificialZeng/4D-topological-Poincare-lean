import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_ExactRootCollar4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The literal inward cut of the old root in the frozen disk
reparametrization. All handles stay on the inward side and the full
closed outer half of the reindexed collar can meet the cut carrier
only at its attaching region. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

open private handleToEuc4_inj_ST from Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodyStagesRecovery4D

section Root
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

def swarmRerootedBaseCarrier (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) (s : ℝ) : Set M :=
  (G_W k).stage1.baseMap '' (handleToEuc4 '' (puncturedDiscBase
    (G_W k).stage1.toThickened.genus (G_W k).stage1.genus_pos ∩
    {p : StandardHandle | ‖(Q.diskReparam k).symm p.1.1‖ ≤ s}))

def swarmRerootedRootCarrier (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) (s : ℝ) : Set M :=
  swarmRerootedBaseCarrier Q k s ∪ ⋃ j, (G_W k).stage1.torusMap j '' modelPuncturedTorus4D

theorem swarm_rerooted_root_sub (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) (s : ℝ) :
    swarmRerootedRootCarrier Q k s ⊆ (G_W k).stage1.toThickened.thickening := by
  rw [(G_W k).stage1.thickening_eq]
  exact union_subset_union (image_mono (image_mono inter_subset_left)) Subset.rfl

private lemma swarm_rootCollar_coord (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (k : OG.κ) {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2-2*δ)
    (p : outerCollarAnnulus) :
    ∃ q : StandardHandle,
      q.1.1 = Q.diskReparam k ((2:ℝ) • (swarmFixedCollarCoord δ p).1) ∧
      q.2.1 = (swarmFixedCollarCoord δ p).2 ∧
      (∀ j, punctureRadius (G_W k).stage1.toThickened.genus <
        ‖q.1.1 - punctureCenter (G_W k).stage1.toThickened.genus j‖) := by
  let u := (2:ℝ) • (swarmFixedCollarCoord δ p).1
  have hb := swarmFixedCollarRadius_bounds hδ p.2 (mem_closedBall_zero_iff.mp p.1.1.2)
  rw [← swarmFixedCollarCoord_norm hδ hδq p] at hb
  have hu : ‖u‖ ≤ 1 := by
    dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hu' : Q.diskReparam k u ∈ ClosedD2 := (Q.diskReparam_closed k).le
    (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hu))
  let q : StandardHandle := (⟨Q.diskReparam k u,hu'⟩,p.1.2)
  refine ⟨q,rfl,rfl,?_⟩
  intro j
  by_contra! hn
  have h := hnew j u hn
  dsimp [u] at h
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith

theorem swarm_root_exactCollar_disjoint_tori
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2-2*δ)
    {b : FramedDiskBoundary M OG.obstacleW} (C : OuterWhitneyCollar4D b (OG.b_W k))
    (hC : ∀ p, C.collarMap p = (G_W k).stage1.baseMap
      (euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) • (swarmFixedCollarCoord δ p).1),
        (swarmFixedCollarCoord δ p).2))) :
    ∀ j, Disjoint (range C.collarMap) ((G_W k).stage1.torusMap j '' modelPuncturedTorus4D) := by
  intro j
  let S := (G_W k).stage1
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ ht
  obtain ⟨q,hq1,hq2,hq⟩ := swarm_rootCollar_coord Q k hδ hδq hnew p
  have hqMem : q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun l => (hq l).le
  have hqEq : C.collarMap p = S.baseMap (handleToEuc4 q) := by
    rw [hC,handleToEuc4,hq1,hq2]
  have hinter : C.collarMap p ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    rw [← S.base_inter_torus j]
    exact ⟨⟨_,⟨q,hqMem,rfl⟩,hqEq.symm⟩,ht⟩
  obtain ⟨_,⟨z,hz,rfl⟩,heq⟩ := hinter
  have hzMem : z ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
    punctureSeam_subset_puncturedDiscBase S.genus_pos j hz
  have he := S.injOn_base ⟨z,hzMem,rfl⟩ ⟨q,hqMem,rfl⟩ (heq.trans hqEq)
  have he' := handleToEuc4_inj_ST he
  rw [he'] at hz
  exact (not_lt_of_ge hz.le) (hq j)

theorem swarm_root_exactCollar_clear_rerooted
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2-2*δ)
    {b : FramedDiskBoundary M OG.obstacleW} (C : OuterWhitneyCollar4D b (OG.b_W k))
    (hC : ∀ p, C.collarMap p = (G_W k).stage1.baseMap
      (euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) • (swarmFixedCollarCoord δ p).1),
        (swarmFixedCollarCoord δ p).2))) :
    Disjoint (swarmRerootedRootCarrier Q k (1/2-δ) \ range b.map)
      (C.collarMap '' outerCollarClosedHalf) := by
  let S := (G_W k).stage1
  rw [Set.disjoint_left]
  rintro x ⟨hx,hnb⟩ ⟨p,hp,rfl⟩
  rcases hx with hx | hx
  · obtain ⟨_,⟨q,⟨hq,hnq⟩,rfl⟩,hqe⟩ := hx
    obtain ⟨z,hz1,hz2,hz⟩ := swarm_rootCollar_coord Q k hδ hδq hnew p
    have hzMem : z ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => (hz j).le
    have hze : C.collarMap p = S.baseMap (handleToEuc4 z) := by
      rw [hC,handleToEuc4,hz1,hz2]
    have he := S.injOn_base ⟨q,hq,rfl⟩ ⟨z,hzMem,rfl⟩ (hqe.trans hze)
    have he' := handleToEuc4_inj_ST he
    have hn : ‖((2:ℝ) • (swarmFixedCollarCoord δ p).1 : Euc2)‖ ≤ 1/2-δ := by
      change ‖(Q.diskReparam k).symm q.1.1‖ ≤ 1/2-δ at hnq
      rw [he',hz1,(Q.diskReparam k).symm_apply_apply] at hnq
      exact hnq
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      swarmFixedCollarCoord_norm hδ hδq p] at hn
    have hhalf : ‖(p.1.1 : Euc2)‖ = 1/2 := by
      have hge : (1/2:ℝ) ≤ ‖(p.1.1 : Euc2)‖ := hp
      rcases hge.eq_or_lt with h | h
      · exact h.symm
      · have hlt := swarmFixedCollarRadius_strictMono hδ h
        rw [show swarmFixedCollarRadius δ (1/2) = 1/4-δ/2 by
          rw [swarmFixedCollarRadius,ite_eq_left (by norm_num)]; ring] at hlt
        linarith
    let u := (2:ℝ) • p.1.1.1
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hhalf]
      norm_num
    let qa : attachingRegion := ⟨(⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,p.1.2),mem_sphere_zero_iff_norm.mpr hu⟩
    have hpq : oaiSeamPoint qa = p := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change (1/2:ℝ) • ((2:ℝ) • p.1.1.1) = p.1.1.1
        rw [smul_smul]; norm_num
      · rfl
    apply hnb
    refine ⟨qa,?_⟩
    have hseam : C.collarMap (oaiSeamPoint qa) = b.map qa := C.seam_eq qa
    rw [hpq] at hseam
    exact hseam.symm
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (swarm_root_exactCollar_disjoint_tori Q k hδ hδq hnew C hC j)
      (mem_range_self p) hj

theorem swarm_root_exactCollar_disjoint_upper
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2-2*δ)
    {b : FramedDiskBoundary M OG.obstacleW} (C : OuterWhitneyCollar4D b (OG.b_W k))
    (hC : ∀ p, C.collarMap p = (G_W k).stage1.baseMap
      (euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) • (swarmFixedCollarCoord δ p).1),
        (swarmFixedCollarCoord δ p).2))) :
    ∀ j f, Disjoint (range C.collarMap)
      (stage2SurfaceOf_ST (G_W k) j f).toThickened.thickening := by
  intro j f
  let G := G_W k
  have ht := swarm_root_exactCollar_disjoint_tori Q k hδ hδq hnew C hC j
  have hroot : range C.collarMap ⊆ G.stage1.toThickened.thickening := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,hq1,hq2,hq⟩ := swarm_rootCollar_coord Q k hδ hδq hnew p
    rw [hC, G.stage1.thickening_eq]
    exact Or.inl ⟨_,⟨q,fun l => (hq l).le,by rw [handleToEuc4,hq1,hq2]⟩,rfl⟩
  rw [disjoint_left]
  intro x hx hy
  have hi : x ∈ (stage2SurfaceOf_ST G j f).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
    ⟨hy,hroot hx⟩
  have htor : x ∈ G.stage1.torusMap j '' modelPuncturedTorus4D := by
    cases f
    · exact (G.stage1.basisA_subset_bdry j).trans sdiff_subset (G.stage2A_inter_stage1 j ▸ hi)
    · exact (G.stage1.basisB_subset_bdry j).trans sdiff_subset (G.stage2B_inter_stage1 j ▸ hi)
  exact disjoint_left.mp ht hx htor

end Root
#print axioms swarm_root_exactCollar_clear_rerooted
#print axioms swarm_root_exactCollar_disjoint_upper
#print axioms swarm_rerooted_root_sub
#print axioms swarm_root_exactCollar_disjoint_tori
end Poincare4DModern.Core
