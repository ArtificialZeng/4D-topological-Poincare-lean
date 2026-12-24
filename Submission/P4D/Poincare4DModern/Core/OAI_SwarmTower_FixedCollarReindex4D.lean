import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RouteB4D
import Submission.P4D.Poincare4DModern.Core.OAIV3RegularLatitudeProducer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A fixed inward extension of the actual frozen collar. The old inner
half must be moved to the far part of a NEW collar whose outer boundary
is b_W, not simply identified with the old full collar (whose outer
boundary is b_W_K). -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold

section FixedCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- The actual closed inner half of the old product collar lies in the
body carrier, including its full normal-disk fibers. -/
theorem swarm_fixedCollar_oldInnerClosed_sub_body
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (k : OG.κ) (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc2)‖ ≤ 1/2) :
    (OG.outerCollar k).collarMap p ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier := by
  have h2 : (2 : ℝ) • p.1.1.1 ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hf : Q.diskReparam k ((2 : ℝ) • p.1.1.1) ∈ ClosedD2 :=
    (Q.diskReparam_closed k).le (mem_image_of_mem _ h2)
  let q : StandardHandle := (⟨_,hf⟩,p.1.2)
  have hq : q ∈ puncturedDiscBase (G_W k).stage1.toThickened.genus (G_W k).stage1.genus_pos :=
    fun j => (Q.collar_inward_clear_punctures k p hp j).le
  rw [Q.collar_inward_match k p hp]
  apply Or.inl; apply Or.inl
  rw [(G_W k).stage1.thickening_eq]
  exact Or.inl ⟨_,⟨q,hq,rfl⟩,rfl⟩

/-- The full normal disk at the old collar inlet lies in the interior
of the original grope neighborhood. -/
theorem swarm_fixedCollar_oldInlet_int
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (k : OG.κ) (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc2)‖ = 1/4) :
    (OG.outerCollar k).collarMap p ∈ interior (N₀ k) := by
  apply hGW_int k
  refine ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
    (swarm_fixedCollar_oldInnerClosed_sub_body Q k p (by linarith)),?_⟩
  rintro ⟨q,hq⟩
  have he := (OG.outerCollar k).isEmbedding.injective
    ((OG.outerCollar k).seam_eq q |>.trans hq)
  have hn := congrArg (fun a : outerCollarAnnulus => ‖(a.1.1 : Euc2)‖) he
  change ‖(1/2 : ℝ) • q.1.1.1‖ = _ at hn
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    mem_sphere_zero_iff_norm.mp q.2, hp] at hn
  norm_num at hn

/-- Compactness of the full inward edge supplies a uniform positive
extension below radius 1/4 in the frozen collar diffeomorphism W.
The extended inner annulus stays in N₀. -/
theorem swarm_fixedCollar_exists_extended_inner_room
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (k : OG.κ) {W : Set Euc4}
    (hWopen : IsOpen W)
    (hWcontains : ∀ p : outerCollarAnnulus, handleToEuc4 p.1 ∈ W)
    (hWsub : W ⊆ Q.collarDomain k) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧
      ∀ u v : Euc2, 1/4 - δ ≤ ‖u‖ → ‖u‖ ≤ 1/2 → ‖v‖ ≤ 1 →
        euc2ProdToEuc4 (u,v) ∈ W ∧ Q.collarExt k (euc2ProdToEuc4 (u,v)) ∈ N₀ k := by
  let S : Set (Euc2 × Euc2) := sphere 0 (1/4) ×ˢ closedBall 0 1
  let O : Set (Euc2 × Euc2) :=
    euc2ProdToEuc4 ⁻¹' (W ∩ Q.collarExt k ⁻¹' interior (N₀ k))
  have hScompact : IsCompact S := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hOopen : IsOpen O :=
    (((Q.collarExt_smooth k).mono hWsub).continuousOn.isOpen_inter_preimage
      hWopen isOpen_interior).preimage continuous_euc2ProdToEuc4
  have hSsub : S ⊆ O := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have hn : ‖u‖ = 1/4 := mem_sphere_zero_iff_norm.mp hu
    let p : outerCollarAnnulus :=
      ⟨(⟨u,mem_closedBall_zero_iff.mpr (by linarith)⟩,⟨v,hv⟩),hn.ge⟩
    change handleToEuc4 p.1 ∈ W ∧ Q.collarExt k (handleToEuc4 p.1) ∈ interior (N₀ k)
    rw [Q.collarExt_eq]
    exact ⟨hWcontains p,swarm_fixedCollar_oldInlet_int Q hGW_int k p hn⟩
  obtain ⟨ε,hε,hεO⟩ := hScompact.exists_thickening_subset_open hOopen hSsub
  let δ := min (ε/2) (1/8)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδq : δ < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨δ,hδ,hδq,?_⟩
  intro u v hlu hhu hv
  by_cases hu : (1/4 : ℝ) ≤ ‖u‖
  · let p : outerCollarAnnulus :=
      ⟨(⟨u,mem_closedBall_zero_iff.mpr (by linarith)⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩),hu⟩
    change handleToEuc4 p.1 ∈ W ∧ Q.collarExt k (handleToEuc4 p.1) ∈ N₀ k
    rw [Q.collarExt_eq]
    exact ⟨hWcontains p,hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (swarm_fixedCollar_oldInnerClosed_sub_body Q k p hhu))⟩
  · have hupos : 0 < ‖u‖ := by linarith
    let u' := ((1/4 : ℝ) / ‖u‖) • u
    have hu' : ‖u'‖ = 1/4 := by
      dsimp [u']; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hupos.le),
        div_mul_cancel₀ _ hupos.ne']
    have hd : dist (u,v) (u',v) < ε := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      change ‖u - ((1/4 : ℝ) / ‖u‖) • u‖ < ε
      have he : u - ((1/4 : ℝ) / ‖u‖) • u =
          (1 - (1/4 : ℝ) / ‖u‖) • u := by rw [sub_smul,one_smul]
      rw [he,norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
        apply sub_nonpos.mpr
        exact (le_div_iff₀ hupos).mpr (by linarith))]
      have heq : -(1 - (1/4 : ℝ) / ‖u‖) * ‖u‖ = 1/4 - ‖u‖ := by
        field_simp
        ring
      rw [heq]
      dsimp [δ] at hlu
      linarith [min_le_left (ε/2) (1/8 : ℝ)]
    have hmem : (u,v) ∈ O :=
      hεO (mem_thickening_iff.mpr ⟨(u',v),⟨mem_sphere_zero_iff_norm.mpr hu',
        mem_closedBall_zero_iff.mpr hv⟩,hd⟩)
    exact ⟨hmem.1,interior_subset hmem.2⟩

/-- The radial reindexing of the enlarged old inner half: the new far
interval [3/4,1] is exactly the old [1/4,1/2]. -/
def swarmFixedCollarRadius (δ s : ℝ) : ℝ :=
  if s ≤ 3/4 then 1/4 - δ + 2*δ*(s-1/4) else s-1/2

theorem swarmFixedCollarRadius_far (δ : ℝ) {s : ℝ} (hs : 3/4 ≤ s) :
    swarmFixedCollarRadius δ s = s-1/2 := by
  by_cases h : s ≤ 3/4
  · have he : s = 3/4 := le_antisymm h hs
    subst s
    norm_num [swarmFixedCollarRadius]
    ring
  · simp [swarmFixedCollarRadius,h]

theorem swarmFixedCollarRadius_strictMono {δ : ℝ} (hδ : 0 < δ) :
    StrictMono (swarmFixedCollarRadius δ) := by
  intro s t hst
  by_cases hs : s ≤ 3/4 <;> by_cases ht : t ≤ 3/4
  · simp only [swarmFixedCollarRadius,hs,ht,ite_true]
    nlinarith [mul_pos hδ (sub_pos.mpr hst)]
  · simp only [swarmFixedCollarRadius,hs,ht,ite_true,ite_false]
    have h₁ : 1/4 - δ + 2*δ*(s-1/4) ≤ 1/4 := by
      nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hs)]
    linarith
  · linarith
  · simp [swarmFixedCollarRadius,hs,ht,hst]

theorem swarmFixedCollarRadius_cont (δ : ℝ) : Continuous (swarmFixedCollarRadius δ) := by
  apply Continuous.piecewise (s := {s : ℝ | s ≤ 3/4})
  · intro s hs
    have he : s = 3/4 := by
      change s ∈ frontier (Iic (3/4 : ℝ)) at hs
      simpa only [frontier_Iic,mem_singleton_iff] using hs
    subst s
    ring
  · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  · exact continuous_id.sub continuous_const

/-- The normalized coordinates of the new closed collar, in the
unreparametrized coordinates of the old collar diffeomorphism. -/
def swarmFixedCollarCoord (δ : ℝ) (p : outerCollarAnnulus) : Euc2 × Euc2 :=
  ((swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1,p.1.2.1)

theorem swarmFixedCollarRadius_bounds {δ s : ℝ} (hδ : 0 < δ)
    (hlo : 1/4 ≤ s) (hhi : s ≤ 1) :
    1/4 - δ ≤ swarmFixedCollarRadius δ s ∧ swarmFixedCollarRadius δ s ≤ 1/2 := by
  have hL := (swarmFixedCollarRadius_strictMono hδ).monotone hlo
  have hH := (swarmFixedCollarRadius_strictMono hδ).monotone hhi
  have he : swarmFixedCollarRadius δ (1/4) = 1/4-δ := by norm_num [swarmFixedCollarRadius]
  rw [he] at hL
  rw [swarmFixedCollarRadius_far δ (by norm_num : (3/4 : ℝ) ≤ 1)] at hH
  exact ⟨hL,by linarith⟩

theorem swarmFixedCollarCoord_norm {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4)
    (p : outerCollarAnnulus) :
    ‖(swarmFixedCollarCoord δ p).1‖ = swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ := by
  have hp : (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := p.2
  have hpos : 0 < ‖(p.1.1 : Euc2)‖ := by linarith
  have hb := swarmFixedCollarRadius_bounds hδ hp (mem_closedBall_zero_iff.mp p.1.1.2)
  have hr : 0 < swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ := by linarith
  change ‖(swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1‖ = _
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr.le hpos.le),div_mul_cancel₀ _ hpos.ne']

theorem swarmFixedCollarCoord_cont (δ : ℝ) :
    Continuous (swarmFixedCollarCoord δ) := by
  have h1 : Continuous (fun p : outerCollarAnnulus => p.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have h2 : Continuous (fun p : outerCollarAnnulus => p.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact (((swarmFixedCollarRadius_cont δ).comp h1.norm).div h1.norm
    (fun p => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) p.2))).smul h1 |>.prodMk h2

theorem swarmFixedCollarCoord_injective {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4) :
    Injective (swarmFixedCollarCoord δ) := by
  intro p q he
  have h1 := congrArg (norm ∘ Prod.fst) he
  change ‖(swarmFixedCollarCoord δ p).1‖ = ‖(swarmFixedCollarCoord δ q).1‖ at h1
  rw [swarmFixedCollarCoord_norm hδ hδq,swarmFixedCollarCoord_norm hδ hδq] at h1
  have hn := (swarmFixedCollarRadius_strictMono hδ).injective h1
  have hp : (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := p.2
  have hpos : 0 < ‖(p.1.1 : Euc2)‖ := by linarith
  have hb := swarmFixedCollarRadius_bounds hδ hp (mem_closedBall_zero_iff.mp p.1.1.2)
  have hr : 0 < swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ := by linarith
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    have hfst := congrArg Prod.fst he
    change (swarmFixedCollarRadius δ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1 =
      (swarmFixedCollarRadius δ ‖(q.1.1 : Euc2)‖ / ‖(q.1.1 : Euc2)‖) • q.1.1.1 at hfst
    rw [← hn] at hfst
    exact smul_right_injective Euc2 (div_pos hr hpos).ne' hfst
  · exact Subtype.ext (congrArg Prod.snd he)

/-- Every point of the open normalized annulus is reached by this
coordinate map, using the two exact radial branches. -/
theorem swarmFixedCollarCoord_interior_image {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4) :
    swarmFixedCollarCoord δ '' {p : outerCollarAnnulus |
      (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1} =
    {y : Euc2 × Euc2 | 1/4-δ < ‖y.1‖ ∧ ‖y.1‖ < 1/2 ∧ ‖y.2‖ < 1} := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hp' : (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1 := hp
    have hl := swarmFixedCollarRadius_strictMono hδ hp'.1
    have hh := swarmFixedCollarRadius_strictMono hδ hp'.2.1
    have he : swarmFixedCollarRadius δ (1/4) = 1/4-δ := by norm_num [swarmFixedCollarRadius]
    rw [he] at hl
    rw [swarmFixedCollarRadius_far δ (by norm_num : (3/4 : ℝ) ≤ 1)] at hh
    change 1/4-δ < ‖(swarmFixedCollarCoord δ p).1‖ ∧ ‖(swarmFixedCollarCoord δ p).1‖ < 1/2 ∧ ‖p.1.2.1‖ < 1
    rw [swarmFixedCollarCoord_norm hδ hδq]
    exact ⟨hl,by linarith,hp'.2.2⟩
  · intro hy
    have hy' : 1/4-δ < ‖y.1‖ ∧ ‖y.1‖ < 1/2 ∧ ‖y.2‖ < 1 := hy
    let ρ := ‖y.1‖
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    let s := if ρ ≤ 1/4 then 1/4 + (ρ - (1/4-δ))/(2*δ) else ρ+1/2
    have hs : 1/4 < s ∧ s < 1 ∧ swarmFixedCollarRadius δ s = ρ := by
      by_cases hρq : ρ ≤ 1/4
      · have hd : 0 < (2:ℝ)*δ := by positivity
        have hfrac0 : 0 < (ρ-(1/4-δ))/(2*δ) := div_pos (sub_pos.mpr hy'.1) hd
        have hfrac1 : (ρ-(1/4-δ))/(2*δ) ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
        have hsq : s ≤ 3/4 := by dsimp [s]; rw [ite_eq_left hρq]; linarith
        refine ⟨by dsimp [s]; rw [ite_eq_left hρq]; linarith,by linarith,?_⟩
        rw [swarmFixedCollarRadius,ite_eq_left hsq]
        dsimp [s]; rw [ite_eq_left hρq]
        field_simp
        ring
      · have hsq : 3/4 < s := by dsimp [s]; rw [ite_eq_right hρq]; linarith
        refine ⟨by linarith,?_,?_⟩
        · dsimp [s,ρ]; rw [ite_eq_right hρq]; linarith [hy'.2.1]
        · rw [swarmFixedCollarRadius_far δ hsq.le]
          dsimp [s]; rw [ite_eq_right hρq]; ring
    let u := (s / ρ) • y.1
    have hnu : ‖u‖ = s := by
      dsimp [u,ρ]
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by linarith [hs.1]) hρ.le),
        div_mul_cancel₀ _ hρ.ne']
    let p : outerCollarAnnulus :=
      ⟨(⟨u,mem_closedBall_zero_iff.mpr (by rw [hnu]; exact hs.2.1.le)⟩,
        ⟨y.2,mem_closedBall_zero_iff.mpr hy'.2.2.le⟩),by change (1/4:ℝ) ≤ ‖u‖; rw [hnu]; exact hs.1.le⟩
    refine ⟨p,?_,?_⟩
    · change 1/4 < ‖u‖ ∧ ‖u‖ < 1 ∧ ‖y.2‖ < 1
      rw [hnu]; exact ⟨hs.1,hs.2.1,hy'.2.2⟩
    · apply Prod.ext
      · change (swarmFixedCollarRadius δ ‖u‖ / ‖u‖) • u = y.1
        rw [hnu,hs.2.2]
        change (ρ/s) • ((s/ρ) • y.1) = y.1
        rw [smul_smul]
        have he : ρ/s*(s/ρ) = 1 := by field_simp [hρ.ne',ne_of_gt (by linarith [hs.1] : 0 < s)]
        rw [he,one_smul]
      · rfl

/-- All actual punctures, pulled back by the frozen disk reparametrization,
lie strictly inside one radius below 1/2. Thus moving the root seam a
little inward of the old inlet need not remove any handle site.
This is the quantitative strict clearance needed before the intrinsic
root atlas is rebuilt with the new attaching boundary. -/
theorem swarm_fixedCollar_punctures_inside_new_root
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧
      ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
        ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
          punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < t := by
  let g := (G_W k).stage1.toThickened.genus
  let e := Q.diskReparam k
  let A (j : Fin g) := e.symm '' closedBall (punctureCenter g j) (punctureRadius g)
  let S : Set Euc2 := ⋃ j, A j
  have hSc : IsCompact S := isCompact_iUnion fun j => (isCompact_closedBall _ _).image e.symm.continuous
  have hSin : S ⊆ ball (0 : Euc2) (1/2) := by
    intro x hx
    obtain ⟨j,⟨y,hy,he⟩⟩ := mem_iUnion.mp hx
    have hybd : ‖y - punctureCenter g j‖ ≤ punctureRadius g :=
      mem_closedBall_iff_norm.mp hy
    have hyn : ‖y‖ < 1/4 :=
      punctureBall_norm_lt_quarter (G_W k).stage1.genus_pos j hybd
    have hyD : y ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
    have hyIm : y ∈ e '' ClosedD2 := (Q.diskReparam_closed k).symm.le hyD
    obtain ⟨z,hz,hzy⟩ := hyIm
    have hxz : x = z := by rw [← he,← hzy,e.symm_apply_apply]
    have hxn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hxz.symm ▸ hz)
    refine mem_ball_zero_iff.mpr ?_
    by_contra hn
    let u : Euc2 := (1/2 : ℝ) • x
    have hu : ‖u‖ = ‖x‖ / 2 := by
      dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; ring
    let p : outerCollarAnnulus :=
      ⟨(⟨u,mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,
        ⟨0,mem_closedBall_self zero_le_one⟩),by change 1/4 ≤ ‖u‖; rw [hu]; linarith⟩
    have hp : ‖(p.1.1 : Euc2)‖ ≤ 1/2 := by change ‖u‖ ≤ 1/2; rw [hu]; linarith
    have hclear := Q.collar_inward_clear_punctures k p hp j
    have hxx : (2 : ℝ) • p.1.1.1 = x := by
      change (2 : ℝ) • ((1/2 : ℝ) • x) = x
      rw [smul_smul]; norm_num
    rw [hxx,← he] at hclear
    change punctureRadius g < ‖e (e.symm y) - punctureCenter g j‖ at hclear
    rw [e.apply_symm_apply] at hclear
    exact (not_lt_of_ge hybd) hclear
  by_cases hne : S.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hSc.exists_isMaxOn hne continuous_norm.continuousOn
    have hxn := mem_ball_zero_iff.mp (hSin hx)
    let t : ℝ := (‖x‖+1/2)/2
    refine ⟨t,by dsimp [t]; linarith [norm_nonneg x],by dsimp [t]; linarith,?_⟩
    intro j u hu
    have hmem : u ∈ S := mem_iUnion.mpr ⟨j,e u,mem_closedBall_iff_norm.mpr hu,e.symm_apply_apply u⟩
    have h : ‖u‖ ≤ ‖x‖ := hmax hmem
    dsimp [t]; linarith
  · refine ⟨1/4,by norm_num,by norm_num,?_⟩
    intro j u hu
    exact (hne ⟨u,mem_iUnion.mpr ⟨j,e u,mem_closedBall_iff_norm.mpr hu,e.symm_apply_apply u⟩⟩).elim

/-- The exact frozen collar extension and inverse produce a new
embedded fixed collar whose OUTER boundary is b_W, entirely inside N₀,
and whose far part contains the whole old inner open collar. The new
inner boundary is given by its literal half-radius seam. No assertion
that the two-level body chart has already been shifted to this new
inner boundary is included. -/
theorem swarm_fixedCollar_exists_reindexed
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (k : OG.κ) {W : Set Euc4} (inv : M → Euc4)
    (hWopen : IsOpen W)
    (hWcontains : ∀ p : outerCollarAnnulus, handleToEuc4 p.1 ∈ W)
    (hWsub : W ⊆ Q.collarDomain k)
    (hWinj : InjOn (Q.collarExt k) W)
    (hWimage : IsOpen (Q.collarExt k '' W))
    (hInv : ContinuousOn inv (Q.collarExt k '' W))
    (hleft : ∀ z ∈ W, inv (Q.collarExt k z) = z)
    (hright : ∀ y ∈ Q.collarExt k '' W, Q.collarExt k (inv y) = y) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧
      (∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
        ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
          punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2 - 2*δ) ∧
      ∃ (b : FramedDiskBoundary M OG.obstacleW) (C : OuterWhitneyCollar4D b (OG.b_W k)),
        (∀ p, C.collarMap p = Q.collarExt k (euc2ProdToEuc4 (swarmFixedCollarCoord δ p))) ∧
        range C.collarMap ⊆ N₀ k ∧
        (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
          C.collarMap '' {p : outerCollarAnnulus |
            (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1} := by
  obtain ⟨δ₀,hδ₀,hδ₀q,hroom₀⟩ :=
    swarm_fixedCollar_exists_extended_inner_room Q hGW hGW_int k hWopen hWcontains hWsub
  obtain ⟨t,_,ht,hPuncture⟩ := swarm_fixedCollar_punctures_inside_new_root Q k
  let δ := min δ₀ ((1/2-t)/4)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδq : δ < 1/4 := (min_le_left _ _).trans_lt hδ₀q
  have hroom (u v : Euc2) (hlo : 1/4-δ ≤ ‖u‖) (hhi : ‖u‖ ≤ 1/2) (hv : ‖v‖ ≤ 1) :
      euc2ProdToEuc4 (u,v) ∈ W ∧ Q.collarExt k (euc2ProdToEuc4 (u,v)) ∈ N₀ k :=
    hroom₀ u v (by linarith [min_le_left δ₀ ((1/2-t)/4)]) hhi hv
  have hnewPuncture (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2)
      (hu : ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus) : ‖u‖ < 1/2-2*δ :=
    (hPuncture j u hu).trans (by dsimp [δ]; linarith [min_le_right δ₀ ((1/2-t)/4)])

  let H := euc2ProdToEuc4 ∘ swarmFixedCollarCoord δ
  let c := Q.collarExt k ∘ H
  have hcW : ∀ p, H p ∈ W := by
    intro p
    have h := swarmFixedCollarRadius_bounds hδ p.2 (mem_closedBall_zero_iff.mp p.1.1.2)
    rw [← swarmFixedCollarCoord_norm hδ hδq p] at h
    exact (hroom _ _ h.1 h.2 (mem_closedBall_zero_iff.mp p.1.2.2)).1
  have hcN : range c ⊆ N₀ k := by
    rintro _ ⟨p,rfl⟩
    have h := swarmFixedCollarRadius_bounds hδ p.2 (mem_closedBall_zero_iff.mp p.1.1.2)
    rw [← swarmFixedCollarCoord_norm hδ hδq p] at h
    exact (hroom _ _ h.1 h.2 (mem_closedBall_zero_iff.mp p.1.2.2)).2
  have hHc : Continuous H := continuous_euc2ProdToEuc4.comp (swarmFixedCollarCoord_cont δ)
  have hcc : Continuous c :=
    ((Q.collarExt_smooth k).mono hWsub).continuousOn.comp_continuous hHc hcW
  have hci : Injective c := by
    intro p q he
    have h := congrArg euc4ToEuc2Prod (hWinj (hcW p) (hcW q) he)
    change euc4ToEuc2Prod (euc2ProdToEuc4 (swarmFixedCollarCoord δ p)) =
      euc4ToEuc2Prod (euc2ProdToEuc4 (swarmFixedCollarCoord δ q)) at h
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at h
    exact swarmFixedCollarCoord_injective hδ hδq h
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {q : StandardHandle | (1/4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  have hce : IsEmbedding c := (hcc.isClosedEmbedding hci).isEmbedding
  have hcDisj : Disjoint (range c) OG.obstacleW := (hN₀_disj k).mono_left hcN
  let b : FramedDiskBoundary M OG.obstacleW :=
    { map := c ∘ oaiSeamPoint
      isEmbedding := hce.comp oaiSeamPoint_embedding
      disjoint_obstacle := hcDisj.mono_left (range_comp_subset_range _ _) }
  let AInt : Set outerCollarAnnulus := {p |
    (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  let BInt : Set (Euc2 × Euc2) :=
    {y | 1/4-δ < ‖y.1‖ ∧ ‖y.1‖ < 1/2 ∧ ‖y.2‖ < 1}
  let V := euc4ToEuc2Prod ⁻¹' BInt
  have hVeq : H '' AInt = V := by
    change (euc2ProdToEuc4 ∘ swarmFixedCollarCoord δ) '' AInt = _
    rw [image_comp]
    have he : swarmFixedCollarCoord δ '' AInt = BInt := swarmFixedCollarCoord_interior_image hδ hδq
    rw [he]
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      change euc4ToEuc2Prod (euc2ProdToEuc4 v) ∈ BInt
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hv
    · intro hz
      exact ⟨euc4ToEuc2Prod z,hz,euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hVo : IsOpen V :=
    ((isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))).preimage continuous_euc4ToEuc2Prod
  have hVW : V ⊆ W := by
    rw [← hVeq]
    rintro _ ⟨p,_,rfl⟩
    exact hcW p
  have hcOpen : IsOpen (c '' AInt) := by
    have he : c '' AInt = Q.collarExt k '' W ∩ inv ⁻¹' V := by
      change (Q.collarExt k ∘ H) '' AInt = _
      rw [image_comp, hVeq]
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,hVW hz,rfl⟩,by change inv (Q.collarExt k z) ∈ V; rw [hleft z (hVW hz)]; exact hz⟩
      · rintro ⟨hy,hv⟩
        exact ⟨inv y,hv,hright y hy⟩
    rw [he]
    exact hInv.isOpen_inter_preimage hWimage hVo
  let C : OuterWhitneyCollar4D b (OG.b_W k) :=
    { hK_sub := Subset.rfl
      collarMap := c
      isEmbedding := hce
      isOpen_collarInt := hcOpen
      seam_eq := fun _ => rfl
      outer_eq := by
        intro p
        let q : outerCollarAnnulus := ⟨p.1,by
          change 1/4 ≤ ‖(p.1.1 : Euc2)‖
          rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
        change c q = _
        have hH : H q = handleToEuc4 (oaiSeamPoint p).1 := by
          have hn : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          change euc2ProdToEuc4
            ((swarmFixedCollarRadius δ ‖(q.1.1 : Euc2)‖ / ‖(q.1.1 : Euc2)‖) • p.1.1.1,p.1.2.1) =
            euc2ProdToEuc4 ((1/2 : ℝ) • p.1.1.1,p.1.2.1)
          rw [hn,swarmFixedCollarRadius_far δ (by norm_num : (3/4:ℝ) ≤ 1)]
          norm_num
        change Q.collarExt k (H q) = _
        rw [hH,Q.collarExt_eq]
        exact (OG.outerCollar k).seam_eq p
      disjoint_K := hcDisj }
  refine ⟨δ,hδ,hδq,hnewPuncture,b,C,fun _ => rfl,hcN,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hp' : (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1/2 ∧ ‖(p.1.2 : Euc2)‖ < 1 := hp
  have hmem : (p.1.1.1,p.1.2.1) ∈ BInt :=
    ⟨by linarith [hp'.1],hp'.2.1,hp'.2.2⟩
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
  change Q.collarExt k (euc2ProdToEuc4 (swarmFixedCollarCoord δ q)) = _
  rw [hEq]
  exact Q.collarExt_eq k p

#print axioms swarm_fixedCollar_oldInnerClosed_sub_body
#print axioms swarm_fixedCollar_oldInlet_int
#print axioms swarm_fixedCollar_exists_extended_inner_room
#print axioms swarmFixedCollarRadius_far
#print axioms swarmFixedCollarRadius_strictMono
#print axioms swarmFixedCollarRadius_cont
#print axioms swarmFixedCollarRadius_bounds
#print axioms swarmFixedCollarCoord_norm
#print axioms swarmFixedCollarCoord_cont
#print axioms swarmFixedCollarCoord_injective
#print axioms swarmFixedCollarCoord_interior_image
#print axioms swarm_fixedCollar_exists_reindexed
#print axioms swarm_fixedCollar_punctures_inside_new_root

end FixedCollar

end Poincare4DModern.Core
