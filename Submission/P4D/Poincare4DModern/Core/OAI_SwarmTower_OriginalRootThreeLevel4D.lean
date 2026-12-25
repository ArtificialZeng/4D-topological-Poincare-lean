import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodySector4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual three-level graft at the original root, retaining a compact
incoming product guard and the exact controlled Stage-3 interior.
The physical normal width of this guard is the proven thinned width;
this statement does not identify it with the reindexed full collar. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

open private exists_annular_box_of_mem_nhdsSet_ST from Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodyStagesRecovery4D

def swarmIncomingGuard (t R : ℝ) : Set complexTwoSpace :=
  {p | t ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ R}

theorem swarmIncomingGuard_compact (t R : ℝ) : IsCompact (swarmIncomingGuard t R) := by
  have hc : IsClosed (swarmIncomingGuard t R) :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) R)).of_isClosed_subset hc
    (fun p hp => ⟨mem_closedBall_zero_iff.mpr hp.2.1,mem_closedBall_zero_iff.mpr hp.2.2⟩)

section Guard
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {G : SmoothModelHeight2Grope4D b} {U : Set M}

/-- Keep a genuine compact product guard in the actual incoming band,
outside the closure of every model terminal disk interior. -/
theorem swarm_body_exists_incoming_guard (B : BodyStagesChart_ST G U) :
    ∃ t R : ℝ, 3/4 < t ∧ t < 1 ∧ 0 < R ∧ R ≤ B.R_in ∧ B.t₀_in ≤ t ∧
      swarmIncomingGuard t R ⊆ B.W ∧
      (∀ j, Disjoint (B.outletDisk j '' zeroSlice (ball (0 : ℂ) 1)) (swarmIncomingGuard t R)) ∧
      B.Φ '' swarmIncomingGuard t R ⊆ G.stage1.toThickened.thickening ∧
      (∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
        z ∈ swarmIncomingGuard t R ∧
          B.bodyTower.attachingBoundary.chart z = z ∧
          B.Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u, (2*R) • v))) := by
  let A (j : B.bodyTower.Terminal) := B.outletDisk j '' zeroSlice closedUnitDisk
  have hAc (j : B.bodyTower.Terminal) : IsCompact (A j) :=
    (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (B.outletDisk_diffeo j).cont
  have hAtt : B.bodyTower.attachingBoundary.support = attachingCircle := by
    change B.r₁.surface.attachingBoundary.chart '' attachingCircle = attachingCircle
    rw [B.stage1_attaching_germ.image_attachingCircle_eq,image_id]
  have hAdisj (j : B.bodyTower.Terminal) : Disjoint (A j) attachingCircle := by
    rw [← hAtt,Set.disjoint_left]
    rintro _ ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩ hbd
    have hw0 : w = 0 := hw
    subst w
    rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with h1 | hlt
    · have hp : (z,(0:ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨h1,rfl⟩
      have hmem : B.outletDisk j (z,0) ∈ (B.bodyTower.terminalBoundary j).support := by
        rw [(B.outletDisk_germ j).eqOn_attachingCircle hp]
        exact mem_image_of_mem _ hp
      have hint : B.outletDisk j (z,0) ∈ B.bodyTower.interiorSupport :=
        B.bodyTower_admissible.prior j hmem
      exact hint.2 hbd
    · exact disjoint_left.mp (B.outletDisk_disj_body j)
        (mem_image_of_mem _ (show (z,(0:ℂ)) ∈ zeroSlice (ball (0:ℂ) 1) from ⟨mem_ball_zero_iff.mpr hlt,rfl⟩))
        (B.bodyTower.inlet_subset hbd)
  let O := (⋃ j, A j)ᶜ
  have hO : IsOpen O := (isCompact_iUnion hAc).isClosed.isOpen_compl
  have hAttO : attachingCircle ⊆ O := by
    intro p hp hmem
    obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
    exact disjoint_left.mp (hAdisj j) hj hp
  obtain ⟨d,hd,hdhalf,hBox⟩ := exists_annular_box_of_mem_nhdsSet_ST (hO.mem_nhdsSet.mpr hAttO)
  let t := max B.t₀_in (max (7/8) (1-d/2))
  let R := min B.R_in (d/2)
  have ht : t < 1 := max_lt B.t₀_in_lt (max_lt (by norm_num) (by linarith))
  have hR : 0 < R := lt_min B.R_in_pos (half_pos hd)
  have hRle : R ≤ B.R_in := min_le_left _ _
  have ht0 : B.t₀_in ≤ t := le_max_left _ _
  have htq : 3/4 < t := by dsimp [t]; linarith [le_max_left (7/8:ℝ) (1-d/2),le_max_right B.t₀_in (max (7/8) (1-d/2))]
  have hProd (u v : Euc2) (hu : t ≤ ‖u‖) (hu1 : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      let z : complexTwoSpace := (oaiEuc2Iso u,R • oaiEuc2Iso v)
      z ∈ B.W ∧ B.bodyTower.attachingBoundary.chart z = z ∧
        B.Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u,(2*R) • v)) := by
    let v' : Euc2 := (R/B.R_in) • v
    have hv' : ‖v'‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg hR.le B.R_in_pos.le)]
      exact (mul_le_mul_of_nonneg_left hv (div_nonneg hR.le B.R_in_pos.le)).trans (by simpa using (div_le_one B.R_in_pos).mpr hRle)
    have h := B.incoming_collar_eq u v' (ht0.trans hu) hu1 hv'
    have heq : B.R_in • oaiEuc2Iso v' = R • oaiEuc2Iso v := by
      unfold v'
      rw [LinearIsometryEquiv.map_smul]
      change B.R_in • ((R/B.R_in) • oaiEuc2Iso v) = R • oaiEuc2Iso v
      rw [smul_smul,show B.R_in * (R/B.R_in) = R by field_simp [B.R_in_pos.ne']]
    have heq' : (2 * B.R_in) • v' = (2*R) • v := by
      dsimp [v']; rw [smul_smul,show 2 * B.R_in * (R/B.R_in) = 2*R by field_simp [B.R_in_pos.ne']]
    rw [heq,heq'] at h
    exact h
  have hSurj (p : complexTwoSpace) (hp : p ∈ swarmIncomingGuard t R) :
      ∃ u v : Euc2, t ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ p = (oaiEuc2Iso u,R • oaiEuc2Iso v) := by
    let u := oaiEuc2Iso.symm p.1
    let v := R⁻¹ • oaiEuc2Iso.symm p.2
    refine ⟨u,v,?_,?_,?_,?_⟩
    · simpa [u] using hp.1
    · simpa [u] using hp.2.1
    · dsimp [v]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),LinearIsometryEquiv.norm_map,
        inv_mul_le_iff₀ hR]
      simpa using hp.2.2
    · apply Prod.ext
      · simp [u]
      · simp [v,map_smul,hR.ne']
  refine ⟨t,R,htq,ht,hR,hRle,ht0,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,v,hu,hu1,hv,rfl⟩ := hSurj p hp
    exact (hProd u v hu hu1 hv).1
  · intro j
    rw [Set.disjoint_left]
    intro p hp hL
    have hpO : p ∈ O := hBox p
      (by have h := le_max_right B.t₀_in (max (7/8:ℝ) (1-d/2)); have h' := le_max_right (7/8:ℝ) (1-d/2); dsimp [t] at hL; linarith [hL.1])
      (by linarith [hL.2.1])
      (by dsimp [R] at hL; linarith [hL.2.2,min_le_right B.R_in (d/2)])
    exact hpO (mem_iUnion.mpr ⟨j,image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl) hp⟩)
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨u,v,hu,hu1,hv,rfl⟩ := hSurj p hp
    rw [(hProd u v hu hu1 hv).2.2,G.stage1.thickening_eq]
    left
    have hv' : ‖(2*R) • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*R)]
      nlinarith [B.R_in_lt_quarter]
    let q : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu1⟩,⟨(2*R) • v,mem_closedBall_zero_iff.mpr hv'⟩)
    refine ⟨_,⟨q,?_,rfl⟩,rfl⟩
    intro j
    have hc := punctureCenter_norm_add_radius_lt_quarter G.stage1.genus_pos j
    have hnorm := norm_sub_norm_le u (punctureCenter G.stage1.toThickened.genus j)
    change punctureRadius G.stage1.toThickened.genus ≤ ‖u - punctureCenter G.stage1.toThickened.genus j‖
    linarith
  · intro u v hu hu1 hv
    refine ⟨?_,(hProd u v hu hu1 hv).2⟩
    exact ⟨by simpa using hu,by simpa using hu1,by rw [norm_smul,Real.norm_of_nonneg hR.le,LinearIsometryEquiv.norm_map]; nlinarith⟩

end Guard
#print axioms swarmIncomingGuard_compact
#print axioms swarm_body_exists_incoming_guard
section ActualCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}


theorem swarm_capSector_sub_controlled_interior
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (k : OG.κ) (i : Height2CapIndex (G_W k)) :
    swarmCapSector (G_W k) i false ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ := by
  intro x hx
  have hb : x ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier :=
    swarm_capSector_sub_body (G_W k) i false hx
  have hnot_root : x ∉ (G_W k).stage1.toThickened.thickening :=
    fun hr => disjoint_left.mp (swarm_capSector_disjoint_stage1 (G_W k) i) hx hr
  have hnot_b : x ∉ range (OG.b_W k).map := fun h =>
    hnot_root ((G_W k).stage1.toThickened.bdry_subset h)
  have hN : x ∈ N_sep k := E.N_sep_sup k (hGW k
    ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hb))
  refine ⟨interior_mono (E.N_sep_sup k) (hGW_int k
    ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hb,hnot_b⟩),?_⟩
  rintro (hObs | hCol)
  · exact disjoint_left.mp (E.N_sep_disj k) hN hObs
  · obtain ⟨l,p,hp,rfl⟩ := mem_iUnion.mp hCol
    by_cases hkl : k = l
    · subst l
      have hge : (1/2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := hp
      rcases hge.eq_or_lt with heq | hlt
      · apply hnot_root
        -- The literal old seam equals the root attaching region.
        let u : Euc2 := (2 : ℝ) • p.1.1.1
        have hu : ‖u‖ = 1 := by
          dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← heq]
          norm_num
        let q : attachingRegion := ⟨(⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,p.1.2),mem_sphere_zero_iff_norm.mpr hu⟩
        have hpq : oaiSeamPoint q = p := by
          apply Subtype.ext
          apply Prod.ext
          · apply Subtype.ext
            change (1/2 : ℝ) • ((2:ℝ) • p.1.1.1) = p.1.1.1
            rw [smul_smul]; norm_num
          · rfl
        rw [← hpq]
        have hseam : (OG.outerCollar k).collarMap (oaiSeamPoint q) = (OG.b_W k).map q :=
          (OG.outerCollar k).seam_eq q
        rw [hseam]
        exact (G_W k).stage1.toThickened.bdry_subset ⟨q,rfl⟩
      · exact disjoint_left.mp (E.N_sep_outer k k) hN ⟨p,hlt,rfl⟩
    · exact disjoint_left.mp (E.N_sep_other k l hkl) hN ⟨p,rfl⟩

#print axioms swarm_capSector_sub_controlled_interior
end ActualCap
end Poincare4DModern.Core
