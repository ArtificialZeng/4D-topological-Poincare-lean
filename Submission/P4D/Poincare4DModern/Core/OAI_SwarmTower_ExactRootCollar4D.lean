import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level4FromActual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A reindexed fixed collar defined directly in the actual root base
coordinates, including its full normal fibers. Unlike an arbitrary
extension of the old collar, it does not require an equality of two
smooth extensions below the old inlet. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

section Root
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

theorem swarm_fixedCollar_exists_root_exact
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (k : OG.κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧
      (∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
        ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
          punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2 - 2*δ) ∧
      ∃ (b : FramedDiskBoundary M OG.obstacleW) (C : OuterWhitneyCollar4D b (OG.b_W k)),
        (∀ p, C.collarMap p = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) • (swarmFixedCollarCoord δ p).1),
            (swarmFixedCollarCoord δ p).2))) ∧
        range C.collarMap ⊆ (G_W k).stage1.toThickened.thickening ∧
        range C.collarMap ⊆ N₀ k ∧
        (∀ p : attachingRegion, b.map p = (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.diskReparam k ((1/2-δ : ℝ) • p.1.1.1),p.1.2.1))) ∧
        (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
          C.collarMap '' {p : outerCollarAnnulus |
            (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1} := by
  obtain ⟨t,ht0,ht,hP⟩ := swarm_fixedCollar_punctures_inside_new_root Q k
  let δ := (1/2-t)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδq : δ < 1/4 := by dsimp [δ]; linarith
  have hnew (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2)
      (hu : ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus) : ‖u‖ < 1/2-2*δ := by
    have := hP j u hu
    dsimp [δ]; linarith
  let S := (G_W k).stage1
  let F : Euc2 × Euc2 → Euc4 := fun q => euc2ProdToEuc4 (Q.diskReparam k ((2 : ℝ) • q.1),q.2)
  let I : Euc4 → Euc2 × Euc2 := fun z =>
    ((1/2 : ℝ) • (Q.diskReparam k).symm (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
  have hFI : LeftInverse I F := by
    rintro ⟨u,v⟩
    dsimp [I,F]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,(Q.diskReparam k).symm_apply_apply,smul_smul]
    norm_num
  have hIF : RightInverse I F := by
    intro z
    dsimp [I,F]
    rw [smul_smul]
    norm_num
  have hFc : Continuous F := continuous_euc2ProdToEuc4.comp
    (((Q.diskReparam k).continuous.comp (continuous_fst.const_smul (2:ℝ))).prodMk continuous_snd)
  have hIc : Continuous I :=
    (((Q.diskReparam k).symm.continuous.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)).const_smul (1/2:ℝ)).prodMk
      (continuous_snd.comp continuous_euc4ToEuc2Prod)
  have hcarrier (u v : Euc2) (hlo : 1/4-δ ≤ ‖u‖) (hhi : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1) :
      F (u,v) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    have hu : (2 : ℝ) • u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    have huz := (Q.diskReparam_closed k).le (mem_image_of_mem _ hu)
    let p : StandardHandle := (⟨Q.diskReparam k ((2:ℝ) • u),huz⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩)
    refine ⟨p,?_,rfl⟩
    intro j
    have hlt : punctureRadius S.toThickened.genus <
        ‖Q.diskReparam k ((2:ℝ) • u)-punctureCenter S.toThickened.genus j‖ := by
      by_contra! h
      have hn := hnew j ((2:ℝ) • u) h
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hn
      linarith
    exact hlt.le
  let c := S.baseMap ∘ F ∘ swarmFixedCollarCoord δ
  have hcsrc (p : outerCollarAnnulus) :
      F (swarmFixedCollarCoord δ p) ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    have h := swarmFixedCollarRadius_bounds hδ p.2 (mem_closedBall_zero_iff.mp p.1.1.2)
    rw [← swarmFixedCollarCoord_norm hδ hδq p] at h
    exact hcarrier _ _ h.1 h.2 (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcBody : range c ⊆ S.toThickened.thickening := by
    rintro _ ⟨p,rfl⟩
    rw [S.thickening_eq]
    exact Or.inl ⟨_,hcsrc p,rfl⟩
  have hcN : range c ⊆ N₀ k := by
    intro x hx
    exact hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (Or.inl (Or.inl (hcBody hx))))
  have hcCont : Continuous c :=
    S.contMDiffOn_baseMap.continuousOn.comp_continuous
      (hFc.comp (swarmFixedCollarCoord_cont δ)) (fun p => S.base_subset_dom (hcsrc p))
  have hcInj : Injective c := by
    intro p q hpq
    exact swarmFixedCollarCoord_injective hδ hδq
      (hFI.injective (S.injOn_base (hcsrc p) (hcsrc q) hpq))
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {q : StandardHandle | (1/4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  have hce : IsEmbedding c := (hcCont.isClosedEmbedding hcInj).isEmbedding
  have hdisj := (hN₀_disj k).mono_left hcN
  let b : FramedDiskBoundary M OG.obstacleW :=
    { map := c ∘ oaiSeamPoint
      isEmbedding := hce.comp oaiSeamPoint_embedding
      disjoint_obstacle := hdisj.mono_left (range_comp_subset_range _ _) }
  let AInt : Set outerCollarAnnulus := {p |
    (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  let BInt : Set (Euc2 × Euc2) :=
    {y | 1/4-δ < ‖y.1‖ ∧ ‖y.1‖ < 1/2 ∧ ‖y.2‖ < 1}
  have hBInt : IsOpen BInt :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  have hFInt : F '' BInt = I ⁻¹' BInt := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      change I (F q) ∈ BInt
      rw [hFI q]; exact hq
    · intro hz
      exact ⟨I z,hz,hIF z⟩
  have hSrc : F '' BInt ⊆ S.baseOpenDom := by
    rintro _ ⟨⟨u,v⟩,⟨h1,h2,h3⟩,rfl⟩
    exact S.base_subset_dom (hcarrier _ _ h1.le h2.le h3.le)
  have hcOpen : IsOpen (c '' AInt) := by
    have he : c '' AInt = S.baseMap '' (F '' BInt) := by
      unfold c
      rw [image_comp,image_comp,swarmFixedCollarCoord_interior_image hδ hδq]
    rw [he]
    exact isOpen_image_of_contMDiffOn_bijective_fderiv S.isOpen_baseOpenDom S.contMDiffOn_baseMap
      S.bij_fderiv_baseMap (hFInt.symm ▸ hBInt.preimage hIc) hSrc
  have hbOld (q : attachingRegion) :
      c ⟨q.1,by change 1/4 ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩ = (OG.b_W k).map q := by
    let p : outerCollarAnnulus := ⟨q.1,by change 1/4 ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩
    change c p = _
    have hn : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change S.baseMap (euc2ProdToEuc4 (Q.diskReparam k ((2:ℝ) •
      ((swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • q.1.1.1)),q.1.2.1)) = _
    rw [hn,swarmFixedCollarRadius_far δ (by norm_num : (3/4:ℝ) ≤ 1)]
    norm_num
    rw [smul_smul]
    norm_num
    rw [Q.diskReparam_boundary k _ q.2]
    exact S.agrees_b q
  let C : OuterWhitneyCollar4D b (OG.b_W k) :=
    { hK_sub := Subset.rfl
      collarMap := c
      isEmbedding := hce
      isOpen_collarInt := hcOpen
      seam_eq := fun _ => rfl
      outer_eq := hbOld
      disjoint_K := hdisj }
  refine ⟨δ,hδ,hδq,hnew,b,C,fun _ => rfl,hcBody,hcN,?_,?_⟩
  · intro p
    have hn := oaiSeamPoint_norm p
    change S.baseMap (euc2ProdToEuc4 (Q.diskReparam k ((2:ℝ) •
      ((swarmFixedCollarRadius δ ‖((oaiSeamPoint p).1.1 : Euc2)‖ /
      ‖((oaiSeamPoint p).1.1 : Euc2)‖) • ((1/2:ℝ) • p.1.1.1))),p.1.2.1)) = _
    rw [hn,show swarmFixedCollarRadius δ (1/2) = 1/4-δ/2 by
      rw [swarmFixedCollarRadius,ite_eq_left (by norm_num)]; ring]
    rw [smul_smul,smul_smul]
    rw [show (2:ℝ) * ((1/4-δ/2)/(1/2))*(1/2) = 1/2-δ by ring]
  · rintro _ ⟨p,hp,rfl⟩
    have hp' : (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1/2 ∧ ‖(p.1.2 : Euc2)‖ < 1 := hp
    have hmem : (p.1.1.1,p.1.2.1) ∈ BInt := ⟨by linarith [hp'.1],hp'.2.1,hp'.2.2⟩
    have he : swarmFixedCollarCoord δ '' AInt = BInt := swarmFixedCollarCoord_interior_image hδ hδq
    obtain ⟨q,hq,hEq⟩ := he.symm ▸ hmem
    have hq' : 1/4 < ‖(q.1.1 : Euc2)‖ ∧ ‖(q.1.1 : Euc2)‖ < 1 ∧ ‖(q.1.2 : Euc2)‖ < 1 := hq
    have hs := congrArg (norm ∘ Prod.fst) hEq
    change ‖(swarmFixedCollarCoord δ q).1‖ = ‖(p.1.1 : Euc2)‖ at hs
    rw [swarmFixedCollarCoord_norm hδ hδq] at hs
    have hfar : (3/4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖ := by
      by_contra h
      have hh := swarmFixedCollarRadius_strictMono hδ (lt_of_not_ge h)
      rw [swarmFixedCollarRadius_far δ le_rfl,hs] at hh
      linarith [hp'.1]
    refine ⟨q,⟨hfar,hq'.2.1,hq'.2.2⟩,?_⟩
    change S.baseMap (F (swarmFixedCollarCoord δ q)) = _
    rw [hEq]
    exact (Q.collar_inward_match k p hp'.2.1.le).symm

end Root
#print axioms swarm_fixedCollar_exists_root_exact
end Poincare4DModern.Core
