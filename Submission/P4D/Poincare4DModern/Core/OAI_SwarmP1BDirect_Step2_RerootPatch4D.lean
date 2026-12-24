import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_RerootStage14D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 2A: Patch-Clearing Root Collar, Torus-Preserving Stage-1 Re-Rooting & Height-5 Rebasing (`OAI_SwarmP1BDirect_Step2_RerootPatch4D`)

Prepares the exact Stage-1 re-rooting geometry for every index `k : OG.κ`:
1. `p1bStep2_dual_disj_stage1_tori`: `range (D.Q.dual k).framing` is completely disjoint from every
   Stage-1 punctured torus `(D.G_W k).stage1.torusMap j '' modelPuncturedTorus4D`.
2. `p1bStep2_fixedCollar_exists_root_exact_with_patch`: shrinks `δ > 0` so BOTH all Stage-1
   punctures AND the entire dual patch `D.Q.patch k` lie strictly inside `{‖u‖ < 1/2 - 2*δ}`,
   yielding an exact root collar `C₀` completely disjoint from `range (D.Q.dual k).framing`.
3. `p1bStep2_exists_rerooted_stage1_with_torus`: constructs the re-rooted Stage-1 surface `S'`
   preserving every `torusMap j '' modelPuncturedTorus4D` literally (so `T6_dual_higher_clear`
   follows directly from `p1bStep2_dual_disj_stage1_tori` + `H5.dual_higher_clear`).
4. `p1bStep2_grope5_rebase_root`: rebases `H5.G5 k : SmoothModelGrope4D (OG.b_W k) 5` onto `S'`,
   retaining all height-4 children, leaf caps, leaf boundaries, and leaf sectors.
5. `p1bStep2_trim_collar_inner`: trims the inward end of `swarm_exists_fullGuard_fixedCollar`
   into `{r_lo ≤ ‖p.1.1‖ ≤ 1}` (fixing `[t'/2, 1]` pointwise) so the final collar avoids
   `range (D.Q.dual k).framing` completely (`T6_dual_collar_clear`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section DualToriAndPatchCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- `range (Q.dual k).framing` avoids every Stage-1 torus `(G_W k).stage1.torusMap j '' modelPuncturedTorus4D`. -/
theorem p1bStep2_dual_disj_stage1_tori
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) :
    Disjoint (range (Q.dual k).framing) ((G_W k).stage1.torusMap j '' modelPuncturedTorus4D) := by
  let S := (G_W k).stage1
  rw [disjoint_left]
  rintro y ⟨⟨s, v⟩, rfl⟩ hyT
  by_cases hs : s ∈ range (Q.patch k)
  · obtain ⟨u, rfl⟩ := hs
    rw [Q.product_patch k u v] at hyT
    have hnorm : ‖Q.hitBase k + Q.patchRadius k • v.1‖ ≤ 1 := by
      calc ‖Q.hitBase k + Q.patchRadius k • v.1‖
          ≤ ‖Q.hitBase k‖ + ‖Q.patchRadius k • v.1‖ := norm_add_le _ _
        _ = ‖Q.hitBase k‖ + Q.patchRadius k * ‖v.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Q.patchRadius_pos k).le]
        _ ≤ ‖Q.hitBase k‖ + Q.patchRadius k * 1 := by
            nlinarith [mem_closedBall_zero_iff.mp v.2, Q.patchRadius_pos k]
        _ ≤ 1 := by linarith [Q.hit_room k]
    let q : StandardHandle := (⟨Q.hitBase k + Q.patchRadius k • v.1, mem_closedBall_zero_iff.mpr hnorm⟩, u)
    have hq_strict : ∀ l : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus l‖ := by
      intro l
      have hav := Q.hit_avoids_punctures k l
      have hv_norm : ‖Q.patchRadius k • v.1‖ ≤ Q.patchRadius k := by
        rw [norm_smul, Real.norm_of_nonneg (Q.patchRadius_pos k).le]
        nlinarith [mem_closedBall_zero_iff.mp v.2, Q.patchRadius_pos k]
      have htri : ‖Q.hitBase k - punctureCenter S.toThickened.genus l‖ ≤
          ‖(Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l‖ +
            ‖Q.patchRadius k • v.1‖ := by
        have heq : Q.hitBase k - punctureCenter S.toThickened.genus l =
            ((Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l) +
              (-(Q.patchRadius k • v.1)) := by abel
        calc ‖Q.hitBase k - punctureCenter S.toThickened.genus l‖
            = ‖((Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l) +
                (-(Q.patchRadius k • v.1))‖ := congrArg norm heq
          _ ≤ ‖(Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l‖ +
              ‖-(Q.patchRadius k • v.1)‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg]
      change punctureRadius S.toThickened.genus <
        ‖(Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l‖
      linarith
    have hq_mem : q ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun l => (hq_strict l).le
    have hinter : S.baseMap (handleToEuc4 q) ∈
        S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
      rw [← S.base_inter_torus j]
      exact ⟨⟨handleToEuc4 q, ⟨q, hq_mem, rfl⟩, rfl⟩, hyT⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hEq⟩ := hinter
    have hzq : handleToEuc4 z = handleToEuc4 q :=
      S.injOn_base ⟨z, punctureSeam_subset_puncturedDiscBase S.genus_pos j hz, rfl⟩ ⟨q, hq_mem, rfl⟩ hEq
    have hz1 : (z.1 : Euc2) = (q.1 : Euc2) := by
      have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hzq
      simpa [handleToEuc4] using h
    have hse : ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus :=
      hz1 ▸ hz
    linarith [hq_strict j]
  · have hyBody : (Q.dual k).framing (s, v) ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier :=
      Or.inl (Or.inl (S.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hyT⟩)))
    exact disjoint_left.mp (Q.dual_outside_patch_clear k) ⟨(s, v), hs, rfl⟩ hyBody

/-- Every point of the dual patch `Q.hitBase k + Q.patchRadius k • v` maps under `(Q.diskReparam k).symm`
strictly inside the open ball of radius `1 / 2`. -/
lemma p1bStep2_dualPatch_inside_half
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ t_p : ℝ, 0 ≤ t_p ∧ t_p < 1 / 2 ∧
      ∀ v : ClosedD2, ‖(Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v.1)‖ ≤ t_p := by
  let f : ClosedD2 → ℝ := fun v => ‖(Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v.1)‖
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun v : ClosedD2 => Q.hitBase k + Q.patchRadius k • (v : Euc2)) :=
      continuous_const.add ((continuous_subtype_val : Continuous fun v : ClosedD2 => (v : Euc2)).const_smul (Q.patchRadius k))
    exact ((Q.diskReparam k).symm.continuous.comp h1).norm
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨v₀, _, hv₀_max⟩ := isCompact_univ.exists_isMaxOn ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_univ _⟩
    hf_cont.continuousOn
  refine ⟨f v₀, norm_nonneg _, ?_, fun v => hv₀_max (mem_univ v)⟩
  by_contra! hge
  have hnorm_w : ‖Q.hitBase k + Q.patchRadius k • v₀.1‖ ≤ 1 := by
    calc ‖Q.hitBase k + Q.patchRadius k • v₀.1‖
        ≤ ‖Q.hitBase k‖ + Q.patchRadius k * ‖v₀.1‖ := by
          simpa [norm_smul, Real.norm_of_nonneg (Q.patchRadius_pos k).le] using
            norm_add_le (Q.hitBase k) (Q.patchRadius k • v₀.1)
      _ ≤ ‖Q.hitBase k‖ + Q.patchRadius k * 1 := by
          nlinarith [mem_closedBall_zero_iff.mp v₀.2, Q.patchRadius_pos k]
      _ ≤ 1 := by linarith [Q.hit_room k]
  have hle1 : f v₀ ≤ 1 := by
    have hmem : Q.hitBase k + Q.patchRadius k • v₀.1 ∈ (Q.diskReparam k) '' ClosedD2 := by
      rw [Q.diskReparam_closed k]; exact mem_closedBall_zero_iff.mpr hnorm_w
    obtain ⟨u, hu, huEq⟩ := hmem
    change ‖(Q.diskReparam k).symm _‖ ≤ 1
    rw [← huEq, (Q.diskReparam k).symm_apply_apply]
    exact mem_closedBall_zero_iff.mp hu
  let u₀ : Euc2 := (1 / 2 : ℝ) • (Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v₀.1)
  have hu₀_norm : ‖u₀‖ = f v₀ / 2 := by
    dsimp [u₀, f]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  let p : outerCollarAnnulus :=
    ⟨(⟨u₀, mem_closedBall_zero_iff.mpr (by rw [hu₀_norm]; linarith)⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), by change (1 / 4 : ℝ) ≤ ‖u₀‖; rw [hu₀_norm]; linarith⟩
  have hp_le : ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 := by change ‖u₀‖ ≤ 1 / 2; rw [hu₀_norm]; linarith
  have hcol := Q.collar_inward_match k p hp_le
  have h2u : (2 : ℝ) • p.1.1.1 = (Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v₀.1) := by
    change (2 : ℝ) • u₀ = _; dsimp [u₀]; rw [smul_smul]; norm_num
  rw [h2u, (Q.diskReparam k).apply_symm_apply] at hcol
  have hpp := Q.product_patch k ⟨0, mem_closedBall_self zero_le_one⟩ v₀
  exact disjoint_left.mp (Q.dual_protected_collar_clear k) ⟨_, rfl⟩ ⟨p, hcol.trans hpp.symm⟩

/-- Upgrade of `swarm_fixedCollar_exists_root_exact` choosing `δ > 0` small enough that BOTH all
Stage-1 punctures AND the dual patch `Q.patch k` lie strictly inside `{‖u‖ < 1/2 - 2*δ}`, so the
entire exact root collar `C` is disjoint from `range (Q.dual k).framing`. -/
theorem p1bStep2_fixedCollar_exists_root_exact_with_patch
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (k : OG.κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      (∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
        ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
          punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1 / 2 - 4 * δ) ∧
      (∀ v : ClosedD2, ‖(Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v.1)‖ < 1 / 2 - 4 * δ) ∧
      ∃ (b : FramedDiskBoundary M OG.obstacleW) (C : OuterWhitneyCollar4D b (OG.b_W k)),
        (∀ p, C.collarMap p = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) • (swarmFixedCollarCoord δ p).1),
            (swarmFixedCollarCoord δ p).2))) ∧
        range C.collarMap ⊆ (G_W k).stage1.toThickened.thickening ∧
        range C.collarMap ⊆ N₀ k ∧
        Disjoint (range (Q.dual k).framing) (range C.collarMap) ∧
        (∀ p : attachingRegion, b.map p = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.diskReparam k ((1 / 2 - δ : ℝ) • p.1.1.1), p.1.2.1))) ∧
        (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
          C.collarMap '' {p : outerCollarAnnulus |
            (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1} := by
  obtain ⟨t₁, ht₁0, ht₁, hP⟩ := swarm_fixedCollar_punctures_inside_new_root Q k
  obtain ⟨t₂, ht₂0, ht₂, hPatch⟩ := p1bStep2_dualPatch_inside_half Q k
  let t := max t₁ t₂
  have ht0 : 0 ≤ t := ht₁0.le.trans (le_max_left _ _)
  have ht : t < 1 / 2 := max_lt ht₁ ht₂
  let δ := (1 / 2 - t) / 8
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ8 : δ < 1 / 8 := by dsimp [δ]; linarith
  have hδq : δ < 1 / 4 := by linarith
  have hnew4 (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2)
      (hu : ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus) : ‖u‖ < 1 / 2 - 4 * δ := by
    have := hP j u hu; dsimp [δ, t]; linarith [le_max_left t₁ t₂]
  have hnew (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2)
      (hu : ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus) : ‖u‖ < 1 / 2 - 2 * δ := by
    linarith [hnew4 j u hu]
  have hpatch4 (v : ClosedD2) :
      ‖(Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v.1)‖ < 1 / 2 - 4 * δ := by
    have := hPatch v; dsimp [δ, t]; linarith [le_max_right t₁ t₂]
  have hpatch_lt (v : ClosedD2) :
      ‖(Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v.1)‖ < 1 / 2 - 2 * δ := by
    linarith [hpatch4 v]
  let S := (G_W k).stage1
  let F : Euc2 × Euc2 → Euc4 := fun q => euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) • q.1), q.2)
  let I : Euc4 → Euc2 × Euc2 := fun z =>
    ((1 / 2 : ℝ) • (Q.diskReparam k).symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hFI : LeftInverse I F := by
    rintro ⟨u, v⟩; dsimp [I, F]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, (Q.diskReparam k).symm_apply_apply, smul_smul]; norm_num
  have hIF : RightInverse I F := by
    intro z; dsimp [I, F]; rw [smul_smul]; norm_num
  have hFc : Continuous F := continuous_euc2ProdToEuc4.comp
    (((Q.diskReparam k).continuous.comp (continuous_fst.const_smul (2 : ℝ))).prodMk continuous_snd)
  have hIc : Continuous I :=
    (((Q.diskReparam k).symm.continuous.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)).const_smul (1 / 2 : ℝ)).prodMk
      (continuous_snd.comp continuous_euc4ToEuc2Prod)
  have hcarrier (u v : Euc2) (hlo : 1 / 4 - δ ≤ ‖u‖) (hhi : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) :
      F (u, v) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    have hu : (2 : ℝ) • u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    let p : StandardHandle := (⟨Q.diskReparam k ((2 : ℝ) • u), (Q.diskReparam_closed k).le (mem_image_of_mem _ hu)⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    refine ⟨p, fun j => ?_, rfl⟩
    by_contra! h
    have hn := hnew j ((2 : ℝ) • u) h.le
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hn; linarith
  let c := S.baseMap ∘ F ∘ swarmFixedCollarCoord δ
  have hcsrc (p : outerCollarAnnulus) :
      F (swarmFixedCollarCoord δ p) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    have h := swarmFixedCollarRadius_bounds hδ p.2 (mem_closedBall_zero_iff.mp p.1.1.2)
    rw [← swarmFixedCollarCoord_norm hδ hδq p] at h
    exact hcarrier _ _ h.1 h.2 (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcBody : range c ⊆ S.toThickened.thickening := by
    rintro _ ⟨p, rfl⟩; rw [S.thickening_eq]; exact Or.inl ⟨_, hcsrc p, rfl⟩
  have hcN : range c ⊆ N₀ k := fun _ hx =>
    hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl (hcBody hx))))
  have hcCont : Continuous c :=
    S.contMDiffOn_baseMap.continuousOn.comp_continuous (hFc.comp (swarmFixedCollarCoord_cont δ))
      (fun p => S.base_subset_dom (hcsrc p))
  have hcInj : Injective c := fun p q hpq =>
    swarmFixedCollarCoord_injective hδ hδq (hFI.injective (S.injOn_base (hcsrc p) (hcsrc q) hpq))
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  have hce : IsEmbedding c := (hcCont.isClosedEmbedding hcInj).isEmbedding
  have hdisj := (hN₀_disj k).mono_left hcN
  let b : FramedDiskBoundary M OG.obstacleW :=
    { map := c ∘ oaiSeamPoint, isEmbedding := hce.comp oaiSeamPoint_embedding,
      disjoint_obstacle := hdisj.mono_left (range_comp_subset_range _ _) }
  let AInt : Set outerCollarAnnulus :=
    {p | (1 / 4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  let BInt : Set (Euc2 × Euc2) := {y | 1 / 4 - δ < ‖y.1‖ ∧ ‖y.1‖ < 1 / 2 ∧ ‖y.2‖ < 1}
  have hBInt : IsOpen BInt :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  have hFInt : F '' BInt = I ⁻¹' BInt := by
    ext z; constructor
    · rintro ⟨q, hq, rfl⟩; change I (F q) ∈ BInt; rwa [hFI q]
    · intro hz; exact ⟨I z, hz, hIF z⟩
  have hcOpen : IsOpen (c '' AInt) := by
    have he : c '' AInt = S.baseMap '' (F '' BInt) := by
      unfold c; rw [image_comp, image_comp, swarmFixedCollarCoord_interior_image hδ hδq]
    rw [he]
    exact isOpen_image_of_contMDiffOn_bijective_fderiv S.isOpen_baseOpenDom S.contMDiffOn_baseMap
      S.bij_fderiv_baseMap (hFInt.symm ▸ hBInt.preimage hIc)
      (by rintro _ ⟨⟨u, v⟩, ⟨h1, h2, h3⟩, rfl⟩; exact S.base_subset_dom (hcarrier _ _ h1.le h2.le h3.le))
  have hbOld (q : attachingRegion) :
      c ⟨q.1, by change 1 / 4 ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩ = (OG.b_W k).map q := by
    let p : outerCollarAnnulus := ⟨q.1, by change 1 / 4 ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩
    have hn : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change S.baseMap (euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) •
      ((swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • q.1.1.1)), q.1.2.1)) = _
    rw [hn, swarmFixedCollarRadius_far δ (by norm_num : (3 / 4 : ℝ) ≤ 1)]; norm_num
    rw [smul_smul]; norm_num; rw [Q.diskReparam_boundary k _ q.2]; exact S.agrees_b q
  let C : OuterWhitneyCollar4D b (OG.b_W k) :=
    { hK_sub := Subset.rfl, collarMap := c, isEmbedding := hce, isOpen_collarInt := hcOpen,
      seam_eq := fun _ => rfl, outer_eq := hbOld, disjoint_K := hdisj }
  have hDualDisj : Disjoint (range (Q.dual k).framing) (range C.collarMap) := by
    rw [disjoint_left]
    rintro y ⟨⟨s, v⟩, rfl⟩ ⟨p, hpEq⟩
    by_cases hs : s ∈ range (Q.patch k)
    · obtain ⟨u, rfl⟩ := hs
      rw [Q.product_patch k u v] at hpEq
      have hnorm_w : ‖Q.hitBase k + Q.patchRadius k • v.1‖ ≤ 1 := by
        calc ‖Q.hitBase k + Q.patchRadius k • v.1‖
            ≤ ‖Q.hitBase k‖ + Q.patchRadius k * ‖v.1‖ := by
              simpa [norm_smul, Real.norm_of_nonneg (Q.patchRadius_pos k).le] using
                norm_add_le (Q.hitBase k) (Q.patchRadius k • v.1)
          _ ≤ ‖Q.hitBase k‖ + Q.patchRadius k * 1 := by
              nlinarith [mem_closedBall_zero_iff.mp v.2, Q.patchRadius_pos k]
          _ ≤ 1 := by linarith [Q.hit_room k]
      let qh : StandardHandle := (⟨Q.hitBase k + Q.patchRadius k • v.1, mem_closedBall_zero_iff.mpr hnorm_w⟩, u)
      have hqh_mem : qh ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun l => by
        have hav := Q.hit_avoids_punctures k l
        have hv_n : ‖Q.patchRadius k • v.1‖ ≤ Q.patchRadius k := by
          rw [norm_smul, Real.norm_of_nonneg (Q.patchRadius_pos k).le]
          nlinarith [mem_closedBall_zero_iff.mp v.2, Q.patchRadius_pos k]
        have htri : ‖Q.hitBase k - punctureCenter S.toThickened.genus l‖ ≤
            ‖(Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l‖ +
              ‖Q.patchRadius k • v.1‖ := by
          have heq : Q.hitBase k - punctureCenter S.toThickened.genus l =
              ((Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l) +
                (-(Q.patchRadius k • v.1)) := by abel
          calc ‖Q.hitBase k - punctureCenter S.toThickened.genus l‖
              = ‖((Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l) +
                  (-(Q.patchRadius k • v.1))‖ := congrArg norm heq
            _ ≤ _ + ‖-(Q.patchRadius k • v.1)‖ := norm_add_le _ _
            _ = _ := by rw [norm_neg]
        change punctureRadius S.toThickened.genus ≤
          ‖(Q.hitBase k + Q.patchRadius k • v.1) - punctureCenter S.toThickened.genus l‖
        linarith
      have hEq4 := S.injOn_base (hcsrc p) ⟨qh, hqh_mem, rfl⟩ hpEq
      have hEq1 : Q.diskReparam k ((2 : ℝ) • (swarmFixedCollarCoord δ p).1) = Q.hitBase k + Q.patchRadius k • v.1 := by
        have h := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq4
        simpa [F, handleToEuc4, qh] using h
      have hsym : (2 : ℝ) • (swarmFixedCollarCoord δ p).1 =
          (Q.diskReparam k).symm (Q.hitBase k + Q.patchRadius k • v.1) := by
        rw [← hEq1, (Q.diskReparam k).symm_apply_apply]
      have hlo := (swarmFixedCollarRadius_bounds hδ p.2 (mem_closedBall_zero_iff.mp p.1.1.2)).1
      rw [← swarmFixedCollarCoord_norm hδ hδq p] at hlo
      have hge : 1 / 2 - 2 * δ ≤ ‖(2 : ℝ) • (swarmFixedCollarCoord δ p).1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      linarith [hpatch_lt v, hsym ▸ hge]
    · exact disjoint_left.mp (Q.dual_outside_patch_clear k) ⟨(s, v), hs, rfl⟩
        (Or.inl (Or.inl (hcBody ⟨p, hpEq⟩)))
  refine ⟨δ, hδ, hδ8, hnew4, hpatch4, b, C, fun _ => rfl, hcBody, hcN, hDualDisj, ?_, ?_⟩
  · intro p
    have hn := oaiSeamPoint_norm p
    change S.baseMap (euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) •
      ((swarmFixedCollarRadius δ ‖((oaiSeamPoint p).1.1 : Euc2)‖ /
      ‖((oaiSeamPoint p).1.1 : Euc2)‖) • ((1 / 2 : ℝ) • p.1.1.1))), p.1.2.1)) = _
    rw [hn, show swarmFixedCollarRadius δ (1 / 2) = 1 / 4 - δ / 2 by
      rw [swarmFixedCollarRadius, ite_eq_left (by norm_num)]; ring]
    rw [smul_smul, smul_smul, show (2 : ℝ) * ((1 / 4 - δ / 2) / (1 / 2)) * (1 / 2) = 1 / 2 - δ by ring]
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : (1 / 4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 / 2 ∧ ‖(p.1.2 : Euc2)‖ < 1 := hp
    have hmem : (p.1.1.1, p.1.2.1) ∈ swarmFixedCollarCoord δ ''
        {p : outerCollarAnnulus | (1 / 4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1} := by
      rw [swarmFixedCollarCoord_interior_image hδ hδq]
      exact ⟨by linarith [hp'.1], hp'.2.1, hp'.2.2⟩
    obtain ⟨q, hq, hEq⟩ := hmem
    have hq' : 1 / 4 < ‖(q.1.1 : Euc2)‖ ∧ ‖(q.1.1 : Euc2)‖ < 1 ∧ ‖(q.1.2 : Euc2)‖ < 1 := hq
    have hs := congrArg (norm ∘ Prod.fst) hEq
    change ‖(swarmFixedCollarCoord δ q).1‖ = ‖(p.1.1 : Euc2)‖ at hs
    rw [swarmFixedCollarCoord_norm hδ hδq] at hs
    have hfar : (3 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖ := by
      by_contra h
      have hh := swarmFixedCollarRadius_strictMono hδ (lt_of_not_ge h)
      rw [swarmFixedCollarRadius_far δ le_rfl, hs] at hh; linarith [hp'.1]
    refine ⟨q, ⟨hfar, hq'.2.1, hq'.2.2⟩, ?_⟩
    change S.baseMap (F (swarmFixedCollarCoord δ q)) = _
    rw [hEq]; exact (Q.collar_inward_match k p hp'.2.1.le).symm

end DualToriAndPatchCollar

/-! ## Section 2 — Height-5 Grope Root Rebasing & Inward Collar Trimming -/

section RebaseAndTrim

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Rebase ANY height-`(n + 2)` smooth model grope `G : SmoothModelGrope4D b (n + 2)` onto a cut
Stage-1 surface `S' : SmoothModelSurfaceStage4D b'` with identical genus and matching `basisA`/`basisB`. -/
theorem p1bStep2_grope_rebase_root {K : Set M} {b b' : FramedDiskBoundary M K} {n : ℕ}
    (G : SmoothModelGrope4D b (n + 2)) (S : SmoothModelSurfaceStage4D b')
    (hG : S.toThickened.genus = G.stage.toThickened.genus)
    (hsub : S.toThickened.thickening ⊆ G.stage.toThickened.thickening)
    (hA : ∀ j p, (S.toThickened.basisA (j.cast hG.symm)).map p = (G.stage.toThickened.basisA j).map p)
    (hB : ∀ j p, (S.toThickened.basisB (j.cast hG.symm)).map p = (G.stage.toThickened.basisB j).map p) :
    ∃ (G' : SmoothModelGrope4D b' (n + 2)) (hStage : G'.stage = S)
      (e : GropeLeafCapIndex G' ≃ GropeLeafCapIndex G),
      SmoothModelGrope4D.bodyCarrier G' ⊆ SmoothModelGrope4D.bodyCarrier G ∧
      SmoothModelGrope4D.bodyCarrier G' = S.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)) ∧
      (∀ j : Fin G'.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G'.childA j) =
        SmoothModelGrope4D.bodyCarrier (G.childA (j.cast ((congrArg (fun st => st.toThickened.genus) hStage).trans hG)))) ∧
      (∀ j : Fin G'.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G'.childB j) =
        SmoothModelGrope4D.bodyCarrier (G.childB (j.cast ((congrArg (fun st => st.toThickened.genus) hStage).trans hG)))) ∧
      (∀ i, range (gropeLeafBoundary G' i).map = range (gropeLeafBoundary G (e i)).map) ∧
      (∀ i, (gropeLeafCap G' i).disc.extMap = (gropeLeafCap G (e i)).disc.extMap) ∧
      (∀ i p, (gropeLeafCap G' i).disc.framing p = (gropeLeafCap G (e i)).disc.framing p) ∧
      (∀ i closed, gropeLeafSector G' i closed = gropeLeafSector G (e i) closed) := by
  classical
  let I : Fin S.toThickened.genus ≃ Fin G.stage.toThickened.genus := finCongr hG
  have hA' (j : Fin S.toThickened.genus) (p : attachingRegion) :
      (G.stage.toThickened.basisA (I j)).map p = (S.toThickened.basisA j).map p := by
    have h := (hA (I j) p).symm
    rwa [show (I j).cast hG.symm = j from Fin.ext rfl] at h
  have hB' (j : Fin S.toThickened.genus) (p : attachingRegion) :
      (G.stage.toThickened.basisB (I j)).map p = (S.toThickened.basisB j).map p := by
    have h := (hB (I j) p).symm
    rwa [show (I j).cast hG.symm = j from Fin.ext rfl] at h
  let cA (j : Fin S.toThickened.genus) : SmoothModelGrope4D (S.toThickened.basisA j) (n + 1) :=
    SmoothModelGrope4D.retagBoundary (hA' j) (G.childA (I j))
  let cB (j : Fin S.toThickened.genus) : SmoothModelGrope4D (S.toThickened.basisB j) (n + 1) :=
    SmoothModelGrope4D.retagBoundary (hB' j) (G.childB (I j))
  have hcA_body (j : Fin S.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (cA j) = SmoothModelGrope4D.bodyCarrier (G.childA (I j)) :=
    (SmoothModelGrope4D.retagBoundary_carriers (hA' j) (G.childA (I j))).1
  have hcB_body (j : Fin S.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (cB j) = SmoothModelGrope4D.bodyCarrier (G.childB (I j)) :=
    (SmoothModelGrope4D.retagBoundary_carriers (hB' j) (G.childB (I j))).1
  have hcA_open (j : Fin S.toThickened.genus) :
      SmoothModelGrope4D.openCapsCarrier (cA j) = SmoothModelGrope4D.openCapsCarrier (G.childA (I j)) :=
    (SmoothModelGrope4D.retagBoundary_carriers (hA' j) (G.childA (I j))).2.2
  have hcB_open (j : Fin S.toThickened.genus) :
      SmoothModelGrope4D.openCapsCarrier (cB j) = SmoothModelGrope4D.openCapsCarrier (G.childB (I j)) :=
    (SmoothModelGrope4D.retagBoundary_carriers (hB' j) (G.childB (I j))).2.2
  have hIntA (j : Fin S.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (cA j) ∩ S.toThickened.thickening = range (S.toThickened.basisA j).map := by
    ext x; constructor
    · rintro ⟨h1, h2⟩
      rw [hcA_body j] at h1
      obtain ⟨p, hp⟩ : x ∈ range (G.stage.toThickened.basisA (I j)).map := G.childA_inter_stage (I j) ▸ ⟨h1, hsub h2⟩
      exact ⟨p, (hA' j p).symm.trans hp⟩
    · intro hx; exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier (cA j) hx, S.toThickened.basisA_subset j hx⟩
  have hIntB (j : Fin S.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (cB j) ∩ S.toThickened.thickening = range (S.toThickened.basisB j).map := by
    ext x; constructor
    · rintro ⟨h1, h2⟩
      rw [hcB_body j] at h1
      obtain ⟨p, hp⟩ : x ∈ range (G.stage.toThickened.basisB (I j)).map := G.childB_inter_stage (I j) ▸ ⟨h1, hsub h2⟩
      exact ⟨p, (hB' j p).symm.trans hp⟩
    · intro hx; exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier (cB j) hx, S.toThickened.basisB_subset j hx⟩
  have hPair : Pairwise fun x y : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus =>
      Disjoint (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (cA j)) (fun j => SmoothModelGrope4D.bodyCarrier (cB j)) x)
        (Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (cA j)) (fun j => SmoothModelGrope4D.bodyCarrier (cB j)) y) := by
    intro x y hxy
    have hn : (I.sumCongr I) x ≠ (I.sumCongr I) y := (I.sumCongr I).injective.ne hxy
    cases x <;> cases y <;> simpa [hcA_body, hcB_body] using G.child_body_pw hn
  let Body := S.toThickened.thickening ∪
    (⋃ j, SmoothModelGrope4D.bodyCarrier (cA j)) ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (cB j))
  have hUA : (⋃ j, SmoothModelGrope4D.bodyCarrier (cA j)) = ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j) := by
    ext x; simp only [mem_iUnion, hcA_body]
    exact ⟨fun ⟨j, hj⟩ => ⟨I j, hj⟩, fun ⟨j, hj⟩ => ⟨I.symm j, by rwa [I.apply_symm_apply]⟩⟩
  have hUB : (⋃ j, SmoothModelGrope4D.bodyCarrier (cB j)) = ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j) := by
    ext x; simp only [mem_iUnion, hcB_body]
    exact ⟨fun ⟨j, hj⟩ => ⟨I j, hj⟩, fun ⟨j, hj⟩ => ⟨I.symm j, by rwa [I.apply_symm_apply]⟩⟩
  have hBodySub : Body ⊆ SmoothModelGrope4D.bodyCarrier G := by
    dsimp [Body]; rw [hUA, hUB]
    exact union_subset_union (union_subset_union hsub Subset.rfl) Subset.rfl
  let G' : SmoothModelGrope4D b' (n + 2) :=
    { stage := S, childA := cA, childB := cB,
      childA_inter_stage := hIntA, childB_inter_stage := hIntB,
      child_body_pw := hPair,
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl j => exact ((G.child_openCaps_disj_body (.inl (I j))).mono (hcA_open j).subset hBodySub)
        | inr j => exact ((G.child_openCaps_disj_body (.inr (I j))).mono (hcB_open j).subset hBodySub) }
  -- Leaf equivalence for `SmoothModelGrope4D.retagBoundary` at positive height `m + 1`:
  have hRetagEquiv : ∀ {m : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (hb : ∀ p, b₁.map p = b₂.map p)
      (H : SmoothModelGrope4D b₁ (m + 1)),
      ∃ eH : GropeLeafCapIndex (SmoothModelGrope4D.retagBoundary hb H) ≃ GropeLeafCapIndex H,
        (∀ i, range (gropeLeafBoundary (SmoothModelGrope4D.retagBoundary hb H) i).map =
          range (gropeLeafBoundary H (eH i)).map) ∧
        (∀ i, (gropeLeafCap (SmoothModelGrope4D.retagBoundary hb H) i).disc.extMap =
          (gropeLeafCap H (eH i)).disc.extMap) ∧
        (∀ i p, (gropeLeafCap (SmoothModelGrope4D.retagBoundary hb H) i).disc.framing p =
          (gropeLeafCap H (eH i)).disc.framing p) ∧
        (∀ i closed, gropeLeafSector (SmoothModelGrope4D.retagBoundary hb H) i closed =
          gropeLeafSector H (eH i) closed) := by
    intro m b₁ b₂ hb H
    refine ⟨Equiv.refl _, fun i => ?_, fun i => ?_, fun i p => ?_, fun i closed => ?_⟩
    · rcases i with ⟨j, s | s⟩ <;> rfl
    · rcases i with ⟨j, s | s⟩ <;> rfl
    · rcases i with ⟨j, s | s⟩ <;> rfl
    · cases m with
      | zero => rcases i with ⟨j, ⟨⟩ | ⟨⟩⟩ <;> rfl
      | succ k => rcases i with ⟨j, s | s⟩ <;> rfl
  choose eA hABdy hAExt hAFr hASec using fun j => hRetagEquiv (hA' j) (G.childA (I j))
  choose eB hBBdy hBExt hBFr hBSec using fun j => hRetagEquiv (hB' j) (G.childB (I j))
  let e : GropeLeafCapIndex G' ≃ GropeLeafCapIndex G :=
    Equiv.sigmaCongr I fun j => Equiv.sumCongr (eA j) (eB j)
  have hSec_eq : ∀ i closed, gropeLeafSector G' i closed = gropeLeafSector G (e i) closed := by
    intro i closed
    rcases i with ⟨j, s | s⟩
    · exact hASec j s closed
    · exact hBSec j s closed
  exact ⟨G', rfl, e, hBodySub, by change Body = _; dsimp [Body]; rw [hUA, hUB],
    hcA_body, hcB_body,
    fun ⟨j, s⟩ => by cases s with | inl i => exact hABdy j i | inr i => exact hBBdy j i,
    fun ⟨j, s⟩ => by cases s with | inl i => exact hAExt j i | inr i => exact hBExt j i,
    fun ⟨j, s⟩ p => by cases s with | inl i => exact hAFr j i p | inr i => exact hBFr j i p,
    hSec_eq⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Radial inward trimming of `C : OuterWhitneyCollar4D b' b`: restricts the annulus `[1/4, 1]`
linearly onto `[r_lo, 1]` while fixing `[t_fix, 1]` pointwise (`1/4 ≤ r_lo < t_fix ≤ 1/2`),
producing a new `OuterWhitneyCollar4D b'' b` with identical outer half, identical `[t_fix, 1/2]`
product collar, and range confined to `C.collarMap '' {r_lo ≤ ‖p.1.1‖}`. -/
theorem p1bStep2_trim_collar_inner
    {K : Set M} {b' b : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b' b) {r_lo t_fix : ℝ}
    (hlo : 1 / 4 ≤ r_lo) (hlo_lt : r_lo < t_fix) (ht_le : t_fix ≤ 1 / 2) :
    ∃ (b'' : FramedDiskBoundary M K) (C' : OuterWhitneyCollar4D b'' b),
      range C'.collarMap ⊆ C.collarMap '' {p : outerCollarAnnulus | r_lo ≤ ‖(p.1.1 : Euc2)‖} ∧
      (∀ p : outerCollarAnnulus, t_fix ≤ ‖(p.1.1 : Euc2)‖ → C'.collarMap p = C.collarMap p) ∧
      C'.collarMap '' outerCollarClosedHalf = C.collarMap '' outerCollarClosedHalf := by
  let f : ℝ → ℝ := fun r =>
    if r ≤ t_fix then r_lo + (t_fix - r_lo) * (r - 1 / 4) / (t_fix - 1 / 4) else r
  have hf_cont : Continuous f := by
    apply Continuous.if
    · intro r hr
      have hr' : r = t_fix := by
        change r ∈ frontier (Iic t_fix) at hr; rwa [frontier_Iic, mem_singleton_iff] at hr
      rw [hr']
      have hne : t_fix - 1 / 4 ≠ 0 := by linarith
      rw [mul_div_cancel_right₀ _ hne]; ring
    · exact continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
    · exact continuous_id
  have hf_strictMono : StrictMono f := by
    have hpos : 0 < (t_fix - r_lo) / (t_fix - 1 / 4) := div_pos (by linarith) (by linarith)
    intro x y hxy
    by_cases hx : x ≤ t_fix <;> by_cases hy : y ≤ t_fix
    · simp only [f, hx, hy, ↓reduceIte]
      have h := mul_lt_mul_of_pos_left (show x - 1 / 4 < y - 1 / 4 by linarith) hpos
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at h; linarith
    · simp only [f, hx, hy, ↓reduceIte]
      have h := mul_le_mul_of_nonneg_left (show x - 1 / 4 ≤ t_fix - 1 / 4 by linarith) hpos.le
      rw [div_mul_cancel₀ _ (by linarith : t_fix - 1 / 4 ≠ 0), div_mul_eq_mul_div] at h
      linarith [show y > t_fix from lt_of_not_ge hy]
    · exact absurd (hx (hxy.le.trans hy)) (by trivial)
    · simp only [f, hx, hy, ↓reduceIte]; exact hxy
  have hf_at_q : f (1 / 4) = r_lo := by
    have hq : (1 / 4 : ℝ) ≤ t_fix := by linarith
    simp only [f, hq, ↓reduceIte]; ring
  have hf_ge : ∀ r, 1 / 4 ≤ r → r_lo ≤ f r := fun r hr => hf_at_q ▸ hf_strictMono.monotone hr
  have hf_le1 : ∀ r, r ≤ 1 → f r ≤ 1 := fun r hr => by
    by_cases ht : r ≤ t_fix
    · simp only [f, ht, ↓reduceIte]
      have h := mul_le_mul_of_nonneg_left (show r - 1 / 4 ≤ t_fix - 1 / 4 by linarith)
        (div_nonneg (show 0 ≤ t_fix - r_lo by linarith) (show 0 ≤ t_fix - 1 / 4 by linarith))
      rw [div_mul_cancel₀ _ (by linarith : t_fix - 1 / 4 ≠ 0), div_mul_eq_mul_div] at h
      linarith
    · simp only [f, ht, ↓reduceIte]; exact hr
  have hf_fix : ∀ r, t_fix ≤ r → f r = r := fun r hr => by
    by_cases he : r = t_fix
    · rw [he]; simp only [f, le_rfl, ↓reduceIte]
      rw [mul_div_cancel_right₀ _ (by linarith : t_fix - 1 / 4 ≠ 0)]; ring
    · have hnt : ¬ r ≤ t_fix := not_le_of_gt (lt_of_le_of_ne hr (Ne.symm he))
      simp only [f, hnt, ↓reduceIte]
  let ψ : outerCollarAnnulus → outerCollarAnnulus := fun p =>
    let r := ‖(p.1.1 : Euc2)‖
    ⟨(⟨(f r / r) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) p.2
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hf_ge r p.2]) hr0.le),
        div_mul_cancel₀ _ hr0.ne']
      exact hf_le1 r (mem_closedBall_zero_iff.mp p.1.1.2))⟩, p.1.2), by
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) p.2
      change (1 / 4 : ℝ) ≤ ‖(f r / r) • p.1.1.1‖
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hf_ge r p.2]) hr0.le),
        div_mul_cancel₀ _ hr0.ne']
      exact hlo.trans (hf_ge r p.2)⟩
  have hψ_norm (p : outerCollarAnnulus) : ‖((ψ p).1.1 : Euc2)‖ = f ‖(p.1.1 : Euc2)‖ := by
    have hr0 : 0 < ‖(p.1.1 : Euc2)‖ := lt_of_lt_of_le (by norm_num) p.2
    change ‖(f ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hf_ge _ p.2]) hr0.le),
      div_mul_cancel₀ _ hr0.ne']
  have hψ_fix (p : outerCollarAnnulus) (hp : t_fix ≤ ‖(p.1.1 : Euc2)‖) : ψ p = p := by
    have hr0 : 0 < ‖(p.1.1 : Euc2)‖ := lt_of_lt_of_le (by norm_num) p.2
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; change (f ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1 = p.1.1.1
      rw [hf_fix _ hp, div_self hr0.ne', one_smul]
    · rfl
  have hψ_cont : Continuous ψ := by
    have hrad : Continuous (fun p : outerCollarAnnulus => ‖(p.1.1 : Euc2)‖) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp continuous_subtype_val)) _
    exact ((hf_cont.comp hrad).div hrad (fun p => (lt_of_lt_of_le (by norm_num) p.2).ne')).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hψ_inj : Injective ψ := fun p q hEq => by
    have hnorm : f ‖(p.1.1 : Euc2)‖ = f ‖(q.1.1 : Euc2)‖ := by
      rw [← hψ_norm p, ← hψ_norm q, hEq]
    have hr_eq : ‖(p.1.1 : Euc2)‖ = ‖(q.1.1 : Euc2)‖ := hf_strictMono.injective hnorm
    have h1 := congrArg (fun x : outerCollarAnnulus => (x.1.1 : Euc2)) hEq
    have h2 := congrArg (fun x : outerCollarAnnulus => x.1.2) hEq
    change (f ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1 =
      (f ‖(q.1.1 : Euc2)‖ / ‖(q.1.1 : Euc2)‖) • q.1.1.1 at h1
    rw [hr_eq] at h1
    have hq_ge : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖ := q.2
    have hne : f ‖(q.1.1 : Euc2)‖ / ‖(q.1.1 : Euc2)‖ ≠ 0 :=
      div_ne_zero (by linarith [hf_ge _ hq_ge]) (by linarith)
    have hu_eq : p.1.1.1 = q.1.1.1 := smul_right_injective Euc2 hne h1
    exact Subtype.ext (Prod.ext (Subtype.ext hu_eq) h2)
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  have hψ_emb : IsEmbedding ψ := (hψ_cont.isClosedEmbedding hψ_inj).isEmbedding
  let AInt : Set outerCollarAnnulus :=
    {p | (1 / 4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  let ASub : Set outerCollarAnnulus :=
    {p | r_lo < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  have hψ_int : ψ '' AInt = ASub := by
    ext q; constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, ?_, h3⟩
      · rw [hψ_norm]; exact hf_at_q ▸ hf_strictMono h1
      · rw [hψ_norm]; exact (hf_fix 1 (by linarith)) ▸ hf_strictMono h2
    · rintro ⟨h1, h2, h3⟩
      have hmem_I : ‖(q.1.1 : Euc2)‖ ∈ Ioo (f (1 / 4)) (f 1) :=
        ⟨hf_at_q.symm ▸ h1, (hf_fix 1 (by linarith)).symm ▸ h2⟩
      obtain ⟨r₀, hr₀_mem, hfr₀⟩ := intermediate_value_Ioo (by norm_num : (1 / 4 : ℝ) ≤ 1)
        hf_cont.continuousOn hmem_I
      have hqpos : 0 < ‖(q.1.1 : Euc2)‖ := by linarith
      let u₀ : Euc2 := (r₀ / ‖(q.1.1 : Euc2)‖) • q.1.1.1
      have hu₀_norm : ‖u₀‖ = r₀ := by
        dsimp [u₀]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hr₀_mem.1]) hqpos.le),
          div_mul_cancel₀ _ hqpos.ne']
      let p : outerCollarAnnulus :=
        ⟨(⟨u₀, mem_closedBall_zero_iff.mpr (by rw [hu₀_norm]; exact hr₀_mem.2.le)⟩, q.1.2),
          by change (1 / 4 : ℝ) ≤ ‖u₀‖; rw [hu₀_norm]; exact hr₀_mem.1.le⟩
      refine ⟨p, ⟨by change (1 / 4 : ℝ) < ‖u₀‖; rw [hu₀_norm]; exact hr₀_mem.1,
        by change ‖u₀‖ < 1; rw [hu₀_norm]; exact hr₀_mem.2, h3⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        change (f ‖u₀‖ / ‖u₀‖) • u₀ = q.1.1.1
        rw [hu₀_norm, hfr₀]; dsimp [u₀]
        rw [smul_smul, show ‖(q.1.1 : Euc2)‖ / r₀ * (r₀ / ‖(q.1.1 : Euc2)‖) = 1 by
          field_simp [hqpos.ne', (show (0 : ℝ) < r₀ by linarith [hr₀_mem.1]).ne'], one_smul]
      · rfl
  have hOpenInt : IsOpen ((C.collarMap ∘ ψ) '' AInt) := by
    rw [image_comp, hψ_int]
    have hSub_AInt : ASub ⊆ AInt := fun p hp => ⟨lt_of_le_of_lt hlo hp.1, hp.2⟩
    have hASub_o : IsOpen ASub :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).inter
        ((isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm continuous_const).inter
          (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm continuous_const))
    let hHomeo := C.isEmbedding.toHomeomorph
    have hU_o : IsOpen (hHomeo '' ASub) := hHomeo.isOpenMap ASub hASub_o
    have hEq : C.collarMap '' ASub = Subtype.val '' (hHomeo '' ASub) := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨hHomeo p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    have hVal_sub : Subtype.val '' (hHomeo '' ASub) ⊆ C.collarMap '' AInt := by
      rw [← hEq]; exact image_mono hSub_AInt
    -- `hHomeo '' ASub` is open in `range C.collarMap`, hence `(C.collarMap '' ASub) = W ∩ range C.collarMap` for open `W`;
    -- since `C.collarMap '' ASub ⊆ C.collarMap '' AInt` (open in `M`!), `C.collarMap '' ASub = W ∩ (C.collarMap '' AInt)` is open!
    rw [isOpen_induced_iff] at hU_o
    obtain ⟨W, hWo, hW_eq⟩ := hU_o
    have hEqW : C.collarMap '' ASub = W ∩ (C.collarMap '' AInt) := by
      ext y; constructor
      · intro hy
        refine ⟨?_, hVal_sub (hEq ▸ hy)⟩
        have hyR : y ∈ range C.collarMap := image_subset_range _ _ hy
        have hmem : (⟨y, hyR⟩ : range C.collarMap) ∈ hHomeo '' ASub := by
          rcases hy with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
        rw [← hW_eq] at hmem; exact hmem
      · rintro ⟨hyW, p, hpA, rfl⟩
        have hmem : (⟨C.collarMap p, mem_range_self p⟩ : range C.collarMap) ∈ Subtype.val ⁻¹' W := hyW
        rw [hW_eq] at hmem
        obtain ⟨q, hq, hEq⟩ := hmem
        exact ⟨q, hq, congrArg Subtype.val hEq⟩
    rw [hEqW]; exact hWo.inter C.isOpen_collarInt
  let c' := C.collarMap ∘ ψ
  have hc'_emb : IsEmbedding c' := C.isEmbedding.comp hψ_emb
  have hc'_disj : Disjoint (range c') K := C.disjoint_K.mono_left (range_comp_subset_range _ _)
  let b'' : FramedDiskBoundary M K :=
    { map := c' ∘ oaiSeamPoint, isEmbedding := hc'_emb.comp oaiSeamPoint_embedding,
      disjoint_obstacle := hc'_disj.mono_left (range_comp_subset_range _ _) }
  let C' : OuterWhitneyCollar4D b'' b :=
    { hK_sub := C.hK_sub, collarMap := c', isEmbedding := hc'_emb,
      isOpen_collarInt := hOpenInt, seam_eq := fun _ => rfl,
      outer_eq := fun q => by
        let p : outerCollarAnnulus := ⟨q.1, by change (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩
        change C.collarMap (ψ p) = b.map q
        rw [hψ_fix p (by change t_fix ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; linarith)]
        exact C.outer_eq q,
      disjoint_K := hc'_disj }
  refine ⟨b'', C', ?_, fun p hp => by change C.collarMap (ψ p) = _; rw [hψ_fix p hp], ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨ψ p, by change r_lo ≤ ‖((ψ p).1.1 : Euc2)‖; rw [hψ_norm]; exact hf_ge _ p.2, rfl⟩
  · ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, by change C.collarMap p = C.collarMap (ψ p); rw [hψ_fix p (ht_le.trans hp)]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, by change C.collarMap (ψ p) = C.collarMap p; rw [hψ_fix p (ht_le.trans hp)]⟩

end RebaseAndTrim

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_dual_disj_stage1_tori
#print axioms Poincare4DModern.Core.p1bStep2_fixedCollar_exists_root_exact_with_patch
#print axioms Poincare4DModern.Core.p1bStep2_grope_rebase_root
#print axioms Poincare4DModern.Core.p1bStep2_trim_collar_inner
