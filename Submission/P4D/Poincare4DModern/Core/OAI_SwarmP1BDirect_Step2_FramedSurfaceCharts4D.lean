import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SurfaceSlide4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 2 — Module 4A-2a2: OAI FramedSurface Charts & Universal Surface Sliding

Constructs canonical 4D flat product charts (`p1bStep2_planeChartMap`, `p1bStep2_torusChartMap`)
on any embedded OAI `FramedSurface` `S`, proves the exact `-1` seam orientation transition sign via
`sphereInversion`, defines the globally consistent surface intersection sign
`p1bStep2_surfaceOrientedSign4D`, and proves `p1bStep2_slide_surface_to_plane`: sliding any
crossing in `S.sites.regularInterior` to any planar target `z₁ ∈ ball 0 1 ∩ S.sites.puncturedPlane`
in `≤ 2` flat-chart slides while preserving all cap invariants, collar germ, `Z_prot`, an open
neighborhood of any finite forbidden set `X_forbid`, and `p1bStep2_surfaceOrientedSign4D`.
-/

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

section FramedSurfaceSlide

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: finite set disjoint from a compact set admits an open neighborhood whose closure
remains disjoint from the compact set. -/
lemma p1bStep2_exists_open_nhd_closure_disjoint
    {X_fin K : Set M} (hX : X_fin.Finite) (hK : IsCompact K) (hDisj : Disjoint K X_fin) :
    ∃ O_X : Set M, IsOpen O_X ∧ X_fin ⊆ O_X ∧ Disjoint K (closure O_X) := by
  classical
  have hBall : ∀ x ∈ X_fin, ∃ r : ℝ, 0 < r ∧ Disjoint K (closedBall x r) := fun x hx => by
    have hnot : x ∈ Kᶜ := fun hk => disjoint_left.mp hDisj hk hx
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x hnot
    refine ⟨ρ / 2, half_pos hρ, disjoint_left.mpr fun y hyK hyb => ?_⟩
    exact hsub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hyb) (half_lt_self hρ))) hyK
  choose rx hrx_pos hrx_disj using hBall
  let O_X : Set M := ⋃ x : X_fin, ball x.1 (rx x.1 x.2)
  have hOX_open : IsOpen O_X := isOpen_iUnion fun x => isOpen_ball
  have hOX_sub : X_fin ⊆ O_X := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrx_pos x hx)⟩
  have : Finite X_fin := hX.to_subtype
  have hcl : closure O_X ⊆ ⋃ x : X_fin, closedBall x.1 (rx x.1 x.2) := by
    rw [closure_iUnion_of_finite]
    exact iUnion_mono fun x => closure_ball_subset_closedBall
  refine ⟨O_X, hOX_open, hOX_sub, disjoint_left.mpr fun y hyK hycl => ?_⟩
  obtain ⟨x, hxb⟩ := mem_iUnion.mp (hcl hycl)
  exact disjoint_left.mp (hrx_disj x.1 x.2) hyK hxb

/-- Helper: smooth sphere inversion on `Euc2` has strictly negative Jacobian determinant at every
nonzero point (`det(D inv2 x) = -‖x‖⁻⁴ < 0`). -/
lemma p1bStep2_sphereInversion_euc2_det_neg {x : Euc2} (hx : x ≠ 0) :
    let inv2 : Euc2 → Euc2 := fun u => (‖u‖ ^ 2)⁻¹ • u
    ContDiffAt ℝ ∞ inv2 x ∧ LinearMap.det (fderiv ℝ inv2 x).toLinearMap < 0 := by
  intro inv2
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hnorm2_cd : ContDiffAt ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hcd : ContDiffAt ℝ ∞ inv2 x := (hnorm2_cd.inv hn2).smul contDiffAt_id
  -- Compute exact Fréchet derivative of `inv2` at `x`:
  have hsq_hd : HasFDerivAt (fun u : Euc2 => ‖u‖ ^ 2) (2 • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hEq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u : Euc2 => inner ℝ u u := funext fun u =>
      (real_inner_self_eq_norm_sq u).symm
    rw [hEq]
    refine h1.congr_fderiv ?_
    ext v; simp [two_smul, real_inner_comm]
  have hinv_hd : HasFDerivAt (fun u : Euc2 => (‖u‖ ^ 2)⁻¹)
      ((-((‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x :=
    (hasDerivAt_inv hn2).comp_hasFDerivAt x hsq_hd
  have hd : HasFDerivAt inv2
      ((‖x‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ Euc2 +
        ((-((‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)).smulRight x) x :=
    hinv_hd.smul (hasFDerivAt_id x)
  set L := fderiv ℝ inv2 x
  have hL : ∀ v : Euc2, L v = (‖x‖ ^ 2)⁻¹ • v - (2 * inner ℝ x v / ‖x‖ ^ 4) • x := fun v => by
    dsimp [L]; rw [hd.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply]
    have hpow : (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 := by ring
    rw [hpow, sub_eq_add_neg, ← neg_smul]
    congr 1; congr 1; simp only [smul_eq_mul]; ring
  refine ⟨hcd, ?_⟩
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  have hEntry (i j : Fin 2) :
      LinearMap.toMatrix b2 b2 L.toLinearMap i j = (L (b2 j)) i := by
    rw [LinearMap.toMatrix_apply]; simp [b2]
  simp only [hEntry, hL, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have h00 : (b2 0 : Euc2) 0 = 1 := by simp [b2, EuclideanSpace.basisFun_apply]
  have h01 : (b2 0 : Euc2) 1 = 0 := by simp [b2, EuclideanSpace.basisFun_apply]
  have h10 : (b2 1 : Euc2) 0 = 0 := by simp [b2, EuclideanSpace.basisFun_apply]
  have h11 : (b2 1 : Euc2) 1 = 1 := by simp [b2, EuclideanSpace.basisFun_apply]
  have hi0 : inner ℝ x (b2 0) = x 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [b2, EuclideanSpace.basisFun_apply]
  have hi1 : inner ℝ x (b2 1) = x 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [b2, EuclideanSpace.basisFun_apply]
  have hnsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [h00, h01, h10, h11, hi0, hi1]
  have hdet_eq :
      ((‖x‖ ^ 2)⁻¹ * 1 - 2 * x 0 / ‖x‖ ^ 4 * x 0) * ((‖x‖ ^ 2)⁻¹ * 1 - 2 * x 1 / ‖x‖ ^ 4 * x 1) -
      ((‖x‖ ^ 2)⁻¹ * 0 - 2 * x 1 / ‖x‖ ^ 4 * x 0) * ((‖x‖ ^ 2)⁻¹ * 0 - 2 * x 0 / ‖x‖ ^ 4 * x 1) =
      -(‖x‖ ^ 4)⁻¹ := by
    have h4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by rw [← hnsq]; ring
    have hne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hnsq ▸ hn2
    rw [hnsq, h4]
    field_simp [hne]
    ring
  rw [hdet_eq]
  exact neg_lt_zero.mpr (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hx) 4))

/-- Canonical plane-chart 4D map `Euc4 → M` for an embedded OAI `FramedSurface`. -/
noncomputable def p1bStep2_planeChartMap
    (S : FramedSurface) (Φ_emb : complexTwoSpace → M) (z : Euc4) : M :=
  Φ_emb (S.chart (S.sites.thickenedBase (complexTwoToEuc4CLE_A8.symm z)))

/-- Canonical torus-handle 4D chart map `Euc4 → M` for handle `p` of an embedded OAI `FramedSurface`. -/
noncomputable def p1bStep2_torusChartMap
    (S : FramedSurface) (Φ_emb : complexTwoSpace → M) (p : ScaledDisk) (z : Euc4) : M :=
  Φ_emb (S.chart
    (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1)),
      complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).2))

/-- Open tubular neighborhood `O ⊇ S.sites.zeroSection` on which `S.chart` is a diffeomorphism
mapping into `W_amb`. -/
lemma p1bStep2_framedSurface_openTubular
    (S : FramedSurface) {W_amb : Set complexTwoSpace}
    (hW_open : IsOpen W_amb) (hImg_sub : S.image ⊆ W_amb) :
    ∃ O : Set (S.sites.ambientSurface × ℂ),
      IsOpen O ∧ S.sites.zeroSection ⊆ O ∧ DiffeoOn S.chart O ∧ S.chart '' O ⊆ W_amb := by
  obtain ⟨O₀, hO₀_open, hZ_O₀, hO₀_diffeo⟩ := S.diffeoOn.extends_to_open S.sites.isCompact_zeroSection
  let O := O₀ ∩ S.chart ⁻¹' W_amb
  have hO_open : IsOpen O := hO₀_diffeo.cont.isOpen_inter_preimage hO₀_open hW_open
  have hZ_O : S.sites.zeroSection ⊆ O := fun z hz =>
    ⟨hZ_O₀ hz, hImg_sub (S.image_eq ▸ mem_image_of_mem S.chart hz)⟩
  exact ⟨O, hO_open, hZ_O, hO₀_diffeo.mono inter_subset_left,
    image_subset_iff.mpr fun _ hz => hz.2⟩

/-- Helper: build an open 4D diffeomorphism `(W, inv)` around a compact `K_e ×ˢ {0} ⊆ Euc4`
from an OAI `DiffeoOn ψ U_c` on open `U_c ⊆ complexTwoSpace` composed with an open smooth
embedding `Φ_emb` on `W_amb`. -/
lemma p1bStep2_openDiffeo_of_OAI_diffeoOn
    {W_amb U_c : Set complexTwoSpace} {ψ : complexTwoSpace → complexTwoSpace}
    {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hUc_open : IsOpen U_c) (hψ_diffeo : DiffeoOn ψ U_c) (hψ_W : ψ '' U_c ⊆ W_amb)
    {K_base : Set Euc2} (hK_cpt : IsCompact K_base)
    (hK_sub : ∀ u ∈ K_base, (complexToEuc2CLE_A8.symm u, (0 : ℂ)) ∈ U_c) :
    let F : Euc4 → M := fun z => Φ_emb (ψ (complexTwoToEuc4CLE_A8.symm z))
    ∃ (W : Set Euc4) (inv : M → Euc4) (r_norm : ℝ),
      0 < r_norm ∧ IsOpen W ∧ IsOpen (F '' W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W) ∧
      (∀ z ∈ W, inv (F z) = z) ∧
      (∀ y ∈ F '' W, F (inv y) = y) ∧
      (∀ z ∈ W, complexTwoToEuc4CLE_A8.symm z ∈ U_c) ∧
      (∀ u ∈ K_base, ∀ w : Euc2, ‖w‖ < r_norm → euc2ProdToEuc4 (u, w) ∈ W) := by
  intro F
  let U_e : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' U_c
  let K_e : Set Euc4 := (fun u => euc2ProdToEuc4 (u, 0)) '' K_base
  have hUe_open : IsOpen U_e := hUc_open.preimage complexTwoToEuc4CLE_A8.symm.continuous
  have hKe_cpt : IsCompact K_e :=
    hK_cpt.image (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hKe_sub : K_e ⊆ U_e := by
    rintro _ ⟨u, hu, rfl⟩
    change complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) ∈ U_c
    simpa [complexTwoToEuc4CLE_A8_symm_prod] using hK_sub u hu
  have hψ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ ψ U_c := fun x hx =>
    (hψ_diffeo.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_e :=
    hΦ_cd.comp (hψ_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn
      (fun _ hq => hq)) (fun _ hq => hψ_W (mem_image_of_mem ψ hq))
  have hF_bij : ∀ q ∈ U_e, Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q) := by
    intro q hq
    let x := complexTwoToEuc4CLE_A8.symm q
    let y := ψ x
    have hyW : y ∈ W_amb := hψ_W (mem_image_of_mem ψ hq)
    have hψ_d : DifferentiableAt ℝ ψ x := (hψ_diffeo.smoothAt x hq).contDiffAt.differentiableAt (by simp)
    have hΦ_at := hΦ_cd.contMDiffAt (hW_open.mem_nhds hyW)
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Φ_emb y)) (Φ_emb y) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hch_at.comp y hΦ_at)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hψ_d.hasFDerivAt).comp q complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    have hEq : chartAt Euc4 (F q) ∘ F = ((chartAt Euc4 (Φ_emb y) ∘ Φ_emb) ∘ ψ) ∘ complexTwoToEuc4CLE_A8.symm := rfl
    rw [hEq, hcomp.fderiv]
    have hψ_bij : Function.Bijective (fderiv ℝ ψ x) := by
      rw [← differential_eq_fderiv]; exact (hψ_diffeo.localDiffeoAt x hq).iso.bijective
    exact (hΦ_reg y hyW).comp (hψ_bij.comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hF_inj : InjOn F K_e := fun q₁ hq₁ q₂ hq₂ heq =>
    complexTwoToEuc4CLE_A8.symm.injective
      (hψ_diffeo.injOn (hKe_sub hq₁) (hKe_sub hq₂)
        (hΦ_inj (hψ_W (mem_image_of_mem ψ (hKe_sub hq₁)))
          (hψ_W (mem_image_of_mem ψ (hKe_sub hq₂))) heq))
  obtain ⟨W, inv, hW_o, hKe_W, hW_Ue, _, hFW_o, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hUe_open hKe_cpt hKe_sub hF_cd hF_bij hF_inj
  -- Uniform normal radius `r_norm > 0` around compact `K_base ×ˢ {0}` inside open `W`:
  have hTube : ∀ u ∈ K_base, ∃ (Uu : Set Euc2) (ru : ℝ),
      IsOpen Uu ∧ u ∈ Uu ∧ 0 < ru ∧ ∀ u' ∈ Uu, ∀ w : Euc2, ‖w‖ < ru → euc2ProdToEuc4 (u', w) ∈ W := by
    intro u hu
    have hmem : (u, (0 : Euc2)) ∈ euc2ProdToEuc4 ⁻¹' W := hKe_W ⟨u, hu, rfl⟩
    obtain ⟨U₁, V₁, hU₁, hV₁, huU₁, h0V₁, hUV⟩ :=
      isOpen_prod_iff.mp (hW_o.preimage continuous_euc2ProdToEuc4) u 0 hmem
    obtain ⟨ru, hru, hball⟩ := Metric.isOpen_iff.mp hV₁ 0 h0V₁
    exact ⟨U₁, ru, hU₁, huU₁, hru, fun u' hu' w hw => hUV ⟨hu', hball (mem_ball_zero_iff.mpr hw)⟩⟩
  choose Uu ru hUu_o huUu hru_pos hUu_W using hTube
  obtain ⟨F_cov, hcov⟩ := hK_cpt.elim_finite_subcover (fun x : K_base => Uu x.1 x.2)
    (fun x => hUu_o x.1 x.2) (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, huUu u hu⟩)
  let rads : Finset ℝ := insert 1 (F_cov.image fun x => ru x.1 x.2)
  let r_norm : ℝ := rads.min' (Finset.insert_nonempty _ _)
  have hr_pos : 0 < r_norm := by
    rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hr' with ⟨x, _, rfl⟩; exact hru_pos x.1 x.2
  refine ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd.mono hW_Ue, hinv_cd, hleft, hright,
    fun z hz => hW_Ue hz, fun u hu w hw => ?_⟩
  obtain ⟨x, hxF, huUx⟩ := mem_iUnion₂.mp (hcov hu)
  have hle : r_norm ≤ ru x.1 x.2 :=
    Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF))
  exact hUu_W x.1 x.2 u huUx w (lt_of_lt_of_le hw hle)

/-- **Plane-Chart Open Diffeo Builder (`p1bStep2_framedSurface_planeChart`)**:
Given any compact `K_pl ⊆ Euc2` in `S.sites.planeChartSource ∩ closedUnitDisk`, builds an open 4D
chart `(W, inv, r_norm)` for `p1bStep2_planeChartMap S Φ_emb` with exact surface intersection
property `F z ∈ Φ_emb '' S.image → (euc4ToEuc2Prod z).2 = 0 ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1`. -/
theorem p1bStep2_framedSurface_planeChart
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {K_pl : Set Euc2} (hK_cpt : IsCompact K_pl)
    (hK_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource)
    (hK_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1) :
    let F := p1bStep2_planeChartMap S Φ_emb
    ∃ (W : Set Euc4) (inv : M → Euc4) (r_norm : ℝ),
      0 < r_norm ∧ IsOpen W ∧ IsOpen (F '' W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W) ∧
      (∀ z ∈ W, inv (F z) = z) ∧
      (∀ y ∈ F '' W, F (inv y) = y) ∧
      F '' W ⊆ Φ_emb '' W_amb ∧
      (∀ z ∈ W, F z ∈ Φ_emb '' S.image →
        (euc4ToEuc2Prod z).2 = 0 ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1) ∧
      (∀ u ∈ K_pl, ∀ w : Euc2, ‖w‖ < r_norm → euc2ProdToEuc4 (u, w) ∈ W) := by
  intro F
  obtain ⟨O, hO_open, hZ_O, hO_diffeo, hO_W⟩ := p1bStep2_framedSurface_openTubular S hW_open hImg_sub
  let U_c : Set complexTwoSpace :=
    (S.sites.planeChartSource ×ˢ univ) ∩ S.sites.thickenedBase ⁻¹' O
  have htb_diffeo : DiffeoOn S.sites.thickenedBase (S.sites.planeChartSource ×ˢ univ) :=
    S.sites.diffeoOn_planeInclusion.prodMap (DiffeoOn.id univ)
  have hUc_open : IsOpen U_c :=
    htb_diffeo.cont.isOpen_inter_preimage (S.sites.open_planeChartSource.prod isOpen_univ) hO_open
  have hψ_diffeo : DiffeoOn (S.chart ∘ S.sites.thickenedBase) U_c :=
    (htb_diffeo.mono inter_subset_left).join hO_diffeo (fun _ hq => hq.2)
  have hψ_W : (S.chart ∘ S.sites.thickenedBase) '' U_c ⊆ W_amb := by
    rintro _ ⟨q, hq, rfl⟩; exact hO_W (mem_image_of_mem S.chart hq.2)
  have hK_sub : ∀ u ∈ K_pl, (complexToEuc2CLE_A8.symm u, (0 : ℂ)) ∈ U_c := fun u hu => by
    refine ⟨⟨hK_src u hu, trivial⟩, hZ_O ⟨?_, rfl⟩⟩
    exact (S.sites.planeInclusion_mem_surface_iff (hK_src u hu)).mpr
      (mem_closedUnitDisk_iff.mpr (by rw [complexToEuc2CLE_A8_symm_norm]; exact hK_disk u hu))
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, hW_Uc, hBox⟩ :=
    p1bStep2_openDiffeo_of_OAI_diffeoOn hW_open hΦ_cd hΦ_inj hΦ_reg hUc_open hψ_diffeo hψ_W hK_cpt hK_sub
  refine ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, ?_, ?_, hBox⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem Φ_emb (hψ_W (mem_image_of_mem _ (hW_Uc z hz)))
  · intro z hz hmem
    obtain ⟨y, hyImg, hyEq⟩ := hmem
    have hq_Uc : complexTwoToEuc4CLE_A8.symm z ∈ U_c := hW_Uc z hz
    have hch_eq : S.chart (S.sites.thickenedBase (complexTwoToEuc4CLE_A8.symm z)) = y :=
      hΦ_inj (hψ_W (mem_image_of_mem _ hq_Uc)) (hImg_sub hyImg) hyEq.symm
    rw [S.image_eq] at hyImg
    obtain ⟨p₀, hp₀Z, hp₀Eq⟩ := hyImg
    have htb_eq : S.sites.thickenedBase (complexTwoToEuc4CLE_A8.symm z) = p₀ :=
      hO_diffeo.injOn hq_Uc.2 (hZ_O hp₀Z) (hch_eq.trans hp₀Eq.symm)
    have h2 : (complexTwoToEuc4CLE_A8.symm z).2 = 0 := by
      have := congrArg Prod.snd htb_eq
      change (complexTwoToEuc4CLE_A8.symm z).2 = p₀.2 at this
      exact this.trans (mem_singleton_iff.mp hp₀Z.2)
    have h1 : S.sites.planeInclusion (complexTwoToEuc4CLE_A8.symm z).1 ∈ S.sites.surface := by
      have := congrArg Prod.fst htb_eq
      change S.sites.planeInclusion (complexTwoToEuc4CLE_A8.symm z).1 = p₀.1 at this
      exact this ▸ hp₀Z.1
    have hnorm : ‖(complexTwoToEuc4CLE_A8.symm z).1‖ ≤ 1 :=
      mem_closedUnitDisk_iff.mp ((S.sites.planeInclusion_mem_surface_iff hq_Uc.1.1).mp h1)
    exact ⟨by simpa [complexTwoToEuc4CLE_A8_symm_apply] using congrArg complexToEuc2CLE_A8 h2,
      by simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hnorm⟩

/-- **Torus-Handle Open Diffeo Builder (`p1bStep2_framedSurface_torusChart`)**:
Given `p ∈ S.sites.sites` and compact `K_tor ⊆ Euc2` mapping into
`openUnitSquare \ punctureDisk.parametrize '' closedDisk (1/2)`, builds an open 4D chart
`(W, inv, r_norm)` for `p1bStep2_torusChartMap S Φ_emb p` with exact surface intersection property
`F z ∈ Φ_emb '' S.image → (euc4ToEuc2Prod z).2 = 0`. -/
theorem p1bStep2_framedSurface_torusChart
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {K_tor : Set Euc2} (hK_cpt : IsCompact K_tor)
    (hK_dom : ∀ u ∈ K_tor,
      complexToEuc2CLE_A8.symm u ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :
    let F := p1bStep2_torusChartMap S Φ_emb p
    ∃ (W : Set Euc4) (inv : M → Euc4) (r_norm : ℝ),
      0 < r_norm ∧ IsOpen W ∧ IsOpen (F '' W) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W) ∧
      (∀ z ∈ W, inv (F z) = z) ∧
      (∀ y ∈ F '' W, F (inv y) = y) ∧
      F '' W ⊆ Φ_emb '' W_amb ∧
      (∀ z ∈ W, F z ∈ Φ_emb '' S.image → (euc4ToEuc2Prod z).2 = 0) ∧
      (∀ u ∈ K_tor, ∀ w : Euc2, ‖w‖ < r_norm → euc2ProdToEuc4 (u, w) ∈ W) := by
  intro F
  obtain ⟨O, hO_open, hZ_O, hO_diffeo, hO_W⟩ := p1bStep2_framedSurface_openTubular S hW_open hImg_sub
  let D_tor : Set ℂ := openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)
  have hD_open : IsOpen D_tor := by
    have hsq_open : IsOpen openUnitSquare :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    exact hsq_open.sdiff ((isCompact_closedDisk _).image punctureDisk.continuous_parametrize).isClosed
  have hD_src : ∀ z ∈ D_tor, torusParam z ∈ torusChartSource := fun z hz => by
    rintro ⟨w, hw, heq⟩
    have hwm : ‖w‖ ≤ 2 := (closedDisk_mem.mp hw).trans (by norm_num)
    have hzeq : punctureDisk.parametrize w = z :=
      torusParam_eq_of_interior (openUnitSquare_subset (punctureDisk_mem_openUnitSquare hwm)) hz.1 heq
    exact hz.2 ⟨w, hw, hzeq⟩
  let g_tor : complexTwoSpace → S.sites.ambientSurface × ℂ :=
    fun q => (S.sites.torusInclusion p (torusParam q.1), q.2)
  have hgtor_diffeo : DiffeoOn g_tor (D_tor ×ˢ univ) := by
    have h1 : DiffeoOn (Prod.map torusParam (id : ℂ → ℂ)) (D_tor ×ˢ univ) :=
      ⟨fun q _ => (localDiffeoAt_torusParam q.1).prodMap (LocalDiffeoAt.id q.2),
        fun q₁ hq₁ q₂ hq₂ heq => Prod.ext
          (torusParam_eq_of_interior (openUnitSquare_subset hq₁.1.1) hq₂.1.1 (congrArg Prod.fst heq))
          (by simpa using congrArg Prod.snd heq)⟩
    have h2 : DiffeoOn (Prod.map (S.sites.torusInclusion p) (id : ℂ → ℂ)) (torusChartSource ×ˢ univ) :=
      (S.sites.diffeoOn_torusInclusion hp).prodMap (DiffeoOn.id univ)
    exact h1.join h2 fun q hq => ⟨hD_src q.1 hq.1, trivial⟩
  let U_c : Set complexTwoSpace := (D_tor ×ˢ univ) ∩ g_tor ⁻¹' O
  have hUc_open : IsOpen U_c :=
    hgtor_diffeo.cont.isOpen_inter_preimage (hD_open.prod isOpen_univ) hO_open
  have hψ_diffeo : DiffeoOn (S.chart ∘ g_tor) U_c :=
    (hgtor_diffeo.mono inter_subset_left).join hO_diffeo (fun _ hq => hq.2)
  have hψ_W : (S.chart ∘ g_tor) '' U_c ⊆ W_amb := by
    rintro _ ⟨q, hq, rfl⟩; exact hO_W (mem_image_of_mem S.chart hq.2)
  have hK_sub : ∀ u ∈ K_tor, (complexToEuc2CLE_A8.symm u, (0 : ℂ)) ∈ U_c := fun u hu =>
    ⟨⟨hK_dom u hu, trivial⟩, hZ_O ⟨S.sites.torusInclusion_mem_surface hp (hD_src _ (hK_dom u hu)), rfl⟩⟩
  have hFeq : F = fun z => Φ_emb ((S.chart ∘ g_tor) (complexTwoToEuc4CLE_A8.symm z)) := by
    funext z; rfl
  rw [hFeq]
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, hW_Uc, hBox⟩ :=
    p1bStep2_openDiffeo_of_OAI_diffeoOn hW_open hΦ_cd hΦ_inj hΦ_reg hUc_open hψ_diffeo hψ_W hK_cpt hK_sub
  refine ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, ?_, ?_, hBox⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem Φ_emb (hψ_W (mem_image_of_mem _ (hW_Uc z hz)))
  · intro z hz hmem
    obtain ⟨y, hyImg, hyEq⟩ := hmem
    have hq_Uc : complexTwoToEuc4CLE_A8.symm z ∈ U_c := hW_Uc z hz
    have hch_eq : S.chart (g_tor (complexTwoToEuc4CLE_A8.symm z)) = y :=
      hΦ_inj (hψ_W (mem_image_of_mem _ hq_Uc)) (hImg_sub hyImg) hyEq.symm
    rw [S.image_eq] at hyImg
    obtain ⟨p₀, hp₀Z, hp₀Eq⟩ := hyImg
    have hgt_eq : g_tor (complexTwoToEuc4CLE_A8.symm z) = p₀ :=
      hO_diffeo.injOn hq_Uc.2 (hZ_O hp₀Z) (hch_eq.trans hp₀Eq.symm)
    have h2 : (complexTwoToEuc4CLE_A8.symm z).2 = 0 := by
      have := congrArg Prod.snd hgt_eq
      change (complexTwoToEuc4CLE_A8.symm z).2 = p₀.2 at this
      exact this.trans (mem_singleton_iff.mp hp₀Z.2)
    simpa [complexTwoToEuc4CLE_A8_symm_apply] using congrArg complexToEuc2CLE_A8 h2

/-- **Seam Orientation Transition Sign (`p1bStep2_framedSurface_seam_sign`)**:
On the radial-inversion overlap between `p1bStep2_planeChartMap` and `p1bStep2_torusChartMap p`,
transverse intersection signs with any smooth 2D map `α` are exact negatives of each other. -/
theorem p1bStep2_framedSurface_seam_sign
    (orient : SmoothOrientation4D M)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {x : ℂ} (hx : x ∈ openSeamAnnulus)
    {α : Euc2 → M} {u₀ : Euc2}
    (hEq : α u₀ = p1bStep2_planeChartMap S Φ_emb
      (euc2ProdToEuc4 (complexToEuc2CLE_A8 (p.parametrize x), 0))) :
    manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
        u₀ (complexToEuc2CLE_A8 (p.parametrize x)) =
      - manifoldTransverseSign4D orient α
        (fun u => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0)))
        u₀ (complexToEuc2CLE_A8 (punctureDisk.parametrize (sphereInversion x))) := by
  let z_pl : ℂ := p.parametrize x
  let w_tor : ℂ := punctureDisk.parametrize (sphereInversion x)
  let u_pl : Euc2 := complexToEuc2CLE_A8 z_pl
  let u_tor : Euc2 := complexToEuc2CLE_A8 w_tor
  let F_pl : Euc2 → M := fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))
  let F_tor : Euc2 → M := fun u => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0))
  let τ : Euc2 → Euc2 := fun u =>
    complexToEuc2CLE_A8 (punctureDisk.parametrize (sphereInversion (p.inverse.parametrize (complexToEuc2CLE_A8.symm u))))
  have hτ_at : τ u_pl = u_tor := by
    dsimp [τ, u_pl, u_tor, z_pl, w_tor]
    rw [complexToEuc2CLE_A8.symm_apply_apply, ScaledDisk.op_parametrize]
  -- Local agreement `F_pl =ᶠ[𝓝 u_pl] F_tor ∘ τ`:
  have hU_seam : IsOpen {u : Euc2 | p.inverse.parametrize (complexToEuc2CLE_A8.symm u) ∈ openSeamAnnulus} :=
    open_openSeamAnnulus.preimage (p.inverse.continuous_parametrize.comp complexToEuc2CLE_A8.symm.continuous)
  have hupl_seam : u_pl ∈ {u : Euc2 | p.inverse.parametrize (complexToEuc2CLE_A8.symm u) ∈ openSeamAnnulus} := by
    change p.inverse.parametrize (complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 (p.parametrize x))) ∈ openSeamAnnulus
    rw [complexToEuc2CLE_A8.symm_apply_apply, ScaledDisk.op_parametrize]; exact hx
  have hev_F : F_pl =ᶠ[𝓝 u_pl] F_tor ∘ τ :=
    Filter.eventually_of_mem (hU_seam.mem_nhds hupl_seam) fun u hu => by
      let y : ℂ := p.inverse.parametrize (complexToEuc2CLE_A8.symm u)
      have hpy : p.parametrize y = complexToEuc2CLE_A8.symm u := by
        dsimp [y]; exact ScaledDisk.parametrize_op p _
      have hseam := S.sites.seam_identification hp hu
      rw [hpy] at hseam
      change Φ_emb (S.chart (S.sites.planeInclusion (complexToEuc2CLE_A8.symm u), 0)) =
        Φ_emb (S.chart (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (τ u))), 0))
      have hτ_u : complexToEuc2CLE_A8.symm (τ u) = punctureDisk.parametrize (sphereInversion y) :=
        complexToEuc2CLE_A8.symm_apply_apply _
      rw [hτ_u]
      exact congrArg (fun a => Φ_emb (S.chart (a, (0 : ℂ)))) hseam
  -- Differentiability of `chartAt ∘ F_tor` at `u_tor`:
  have hw_dom : w_tor ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) := by
    have hix := inversion_mem_openSeamAnnulus hx
    refine ⟨punctureDisk_mem_openUnitSquare hix.2.le, ?_⟩
    rintro ⟨q, hq, heq⟩
    have hqe := punctureDisk.injective_parametrize heq
    have hle : ‖sphereInversion x‖ ≤ 1 / 2 := hqe ▸ closedDisk_mem.mp hq
    linarith [hix.1]
  obtain ⟨W_t, _, r_t, hr_t, hWt_o, _, hFt_cd, _, _, _, _, _, hBox_t⟩ :=
    p1bStep2_framedSurface_torusChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp
      (isCompact_singleton (x := u_tor)) (by intro u hu; rw [mem_singleton_iff.mp hu]; simpa [u_tor] using hw_dom)
  have hFtor_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F_tor u_tor := by
    have h1 := hFt_cd.contMDiffAt (hWt_o.mem_nhds (hBox_t u_tor rfl 0 (by simpa using hr_t)))
    have hinl : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u_tor :=
      (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp u_tor (contDiffAt_id.prodMk contDiffAt_const)).contMDiffAt
    exact ContMDiffAt.comp u_tor (g := p1bStep2_torusChartMap S Φ_emb p)
      (f := fun u : Euc2 => euc2ProdToEuc4 (u, 0)) h1 hinl
  have hFtor_diff : DifferentiableAt ℝ (chartAt Euc4 (F_tor (τ u_pl)) ∘ F_tor) (τ u_pl) := by
    rw [hτ_at]
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_tor u_tor)) (F_tor u_tor) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp u_tor hFtor_at)).differentiableAt (by simp)
  -- Express `τ` cleanly as affine ∘ inv2 ∘ affine on `Euc2` to compute `det(D τ) < 0`:
  let inv2 : Euc2 → Euc2 := fun v => (‖v‖ ^ 2)⁻¹ • v
  let A1 : Euc2 → Euc2 := fun u => p.radius⁻¹ • (u - complexToEuc2CLE_A8 p.center)
  let A2 : Euc2 → Euc2 := fun v => complexToEuc2CLE_A8 squareCenter + (1 / 64 : ℝ) • v
  have hτ_eq : τ = A2 ∘ inv2 ∘ A1 := funext fun u => by
    have h1 : complexToEuc2CLE_A8 (p.inverse.parametrize (complexToEuc2CLE_A8.symm u)) = A1 u := by
      have : p.inverse.parametrize (complexToEuc2CLE_A8.symm u) =
          p.radius⁻¹ • (complexToEuc2CLE_A8.symm u - p.center) := by
        simp only [ScaledDisk.parametrize, ScaledDisk.inverse, smul_sub, neg_smul]; abel
      rw [this, map_smul, map_sub, complexToEuc2CLE_A8.apply_symm_apply]
    have h2 : complexToEuc2CLE_A8 (sphereInversion (p.inverse.parametrize (complexToEuc2CLE_A8.symm u))) =
        inv2 (A1 u) := by
      rw [← h1]; simp only [sphereInversion, inv2, map_smul, complexToEuc2CLE_A8_norm]
    change complexToEuc2CLE_A8 (squareCenter + ↑(1 / 64 : ℝ) *
      sphereInversion (p.inverse.parametrize (complexToEuc2CLE_A8.symm u))) = A2 (inv2 (A1 u))
    rw [map_add, ← Complex.real_smul, map_smul, h2]
  have hA1_at : A1 u_pl = complexToEuc2CLE_A8 x := by
    dsimp [A1, u_pl, z_pl, ScaledDisk.parametrize]
    rw [map_add, ← Complex.real_smul, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ p.radius_pos.ne', one_smul]
  have hx_ne : complexToEuc2CLE_A8 x ≠ 0 := by
    intro h0; exact closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus hx)
      (complexToEuc2CLE_A8.injective (h0.trans (map_zero _).symm))
  obtain ⟨hinv2_cd, hinv2_det⟩ := p1bStep2_sphereInversion_euc2_det_neg hx_ne
  have hA1_hd : HasFDerivAt A1 (p.radius⁻¹ • ContinuousLinearMap.id ℝ Euc2) u_pl :=
    ((hasFDerivAt_id u_pl).sub_const _).const_smul p.radius⁻¹
  have hA2_hd : HasFDerivAt A2 ((1 / 64 : ℝ) • ContinuousLinearMap.id ℝ Euc2) (inv2 (A1 u_pl)) :=
    ((hasFDerivAt_id _).const_smul (1 / 64 : ℝ)).const_add _
  have hτ_hd : HasFDerivAt τ
      (((1 / 64 : ℝ) • ContinuousLinearMap.id ℝ Euc2).comp
        ((fderiv ℝ inv2 (A1 u_pl)).comp (p.radius⁻¹ • ContinuousLinearMap.id ℝ Euc2))) u_pl := by
    rw [hτ_eq]
    exact hA2_hd.comp u_pl (((hA1_at.symm ▸ hinv2_cd).differentiableAt (by simp)).hasFDerivAt.comp u_pl hA1_hd)
  have hdet_neg : LinearMap.det (fderiv ℝ τ u_pl).toLinearMap < 0 := by
    rw [hτ_hd.fderiv]
    change LinearMap.det
      (((1 / 64 : ℝ) • LinearMap.id) ∘ₗ (fderiv ℝ inv2 (A1 u_pl)).toLinearMap ∘ₗ
        (p.radius⁻¹ • LinearMap.id)) < 0
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_smul,
      LinearMap.det_id, mul_one, mul_one]
    have hc1 : (0 : ℝ) < (1 / 64 : ℝ) ^ Module.finrank ℝ Euc2 := by positivity
    have hc2 : (0 : ℝ) < (p.radius⁻¹) ^ Module.finrank ℝ Euc2 :=
      pow_pos (inv_pos.mpr p.radius_pos) _
    rw [hA1_at]
    exact mul_neg_of_pos_of_neg hc1 (mul_neg_of_neg_of_pos hinv2_det hc2)
  have hEq2 : α u₀ = F_tor u_tor := hEq.trans (by rw [← hτ_at]; exact hev_F.eq_of_nhds)
  rw [← manifoldTransverseSign4D_swap orient hEq, ← manifoldTransverseSign4D_swap orient hEq2]
  have hcongr : manifoldTransverseSign4D orient F_pl α u_pl u₀ =
      manifoldTransverseSign4D orient (F_tor ∘ τ) α u_pl u₀ := by
    unfold manifoldTransverseSign4D; rw [hev_F.eq_of_nhds]; unfold transverseSign
    have hfd : fderiv ℝ (chartAt Euc4 ((F_tor ∘ τ) u_pl) ∘ F_pl) u_pl =
        fderiv ℝ (chartAt Euc4 ((F_tor ∘ τ) u_pl) ∘ (F_tor ∘ τ)) u_pl :=
      (hev_F.fun_comp (chartAt Euc4 ((F_tor ∘ τ) u_pl))).fderiv_eq
    simp only [transverseDiffMap, hfd]; rfl
  rw [hcongr, manifoldTransverseSign4D_comp_diffeo_left orient hFtor_diff hτ_hd.differentiableAt hdet_neg.ne]
  have hnotpos : ¬ (0 < LinearMap.det (fderiv ℝ τ u_pl).toLinearMap) := not_lt.mpr hdet_neg.le
  simp only [hnotpos, ↓reduceIte, neg_one_mul, hτ_at]

/-- Globally consistent oriented intersection sign of a smooth 2D map `α` at `u₀` with an embedded
OAI `FramedSurface` `S` at `x_s ∈ S.sites.regularInterior`. Agrees with `+` plane-chart sign on the
planar region and `-` torus-chart sign on every handle (consistent across the radial-inversion seam). -/
noncomputable def p1bStep2_surfaceOrientedSign4D
    (orient : SmoothOrientation4D M) (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (α : Euc2 → M) (u₀ : Euc2) (x_s : S.sites.ambientSurface) : ℤ :=
  if hpl : ∃ z ∈ S.sites.planeChartSource, S.sites.planeInclusion z = x_s then
    manifoldTransverseSign4D orient α
      (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
      u₀ (complexToEuc2CLE_A8 hpl.choose)
  else if htor : ∃ p ∈ S.sites.sites, ∃ w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
      S.sites.torusInclusion p (torusParam w) = x_s then
    - manifoldTransverseSign4D orient α
      (fun u => p1bStep2_torusChartMap S Φ_emb htor.choose (euc2ProdToEuc4 (u, 0)))
      u₀ (complexToEuc2CLE_A8 htor.choose_spec.2.choose)
  else 0

lemma p1bStep2_surfaceOrientedSign4D_plane
    (orient : SmoothOrientation4D M) (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (α : Euc2 → M) (u₀ : Euc2) {z : ℂ} (hz : z ∈ S.sites.planeChartSource) :
    p1bStep2_surfaceOrientedSign4D orient S Φ_emb α u₀ (S.sites.planeInclusion z) =
      manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
        u₀ (complexToEuc2CLE_A8 z) := by
  have hpl : ∃ z' ∈ S.sites.planeChartSource, S.sites.planeInclusion z' = S.sites.planeInclusion z :=
    ⟨z, hz, rfl⟩
  unfold p1bStep2_surfaceOrientedSign4D
  rw [dite_eq_left hpl]
  have hEq : hpl.choose = z :=
    S.sites.diffeoOn_planeInclusion.injOn hpl.choose_spec.1 hz hpl.choose_spec.2
  rw [hEq]

lemma p1bStep2_surfaceOrientedSign4D_torus
    (orient : SmoothOrientation4D M)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (α : Euc2 → M) (u₀ : Euc2)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {w : ℂ} (hw : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))
    (hEq : α u₀ = p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w, 0))) :
    p1bStep2_surfaceOrientedSign4D orient S Φ_emb α u₀ (S.sites.torusInclusion p (torusParam w)) =
      - manifoldTransverseSign4D orient α
        (fun u => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0)))
        u₀ (complexToEuc2CLE_A8 w) := by
  have htor_src : torusParam w ∈ torusChartSource := by
    rintro ⟨q, hq, heq⟩
    have hqe := torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))))
      hw.1 heq
    exact hw.2 ⟨q, hq, hqe⟩
  by_cases hpl : ∃ z ∈ S.sites.planeChartSource,
      S.sites.planeInclusion z = S.sites.torusInclusion p (torusParam w)
  · obtain ⟨z, hz_src, hz_eq⟩ := hpl
    rw [← hz_eq, p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb α u₀ hz_src]
    obtain ⟨x, hx_ann, rfl, htw⟩ := S.sites.exists_seam_coordinates hp hz_src htor_src hz_eq
    have hw_eq : w = punctureDisk.parametrize (sphereInversion x) :=
      torusParam_eq_of_interior (openUnitSquare_subset hw.1)
        (punctureDisk_mem_openUnitSquare (inversion_mem_openSeamAnnulus hx_ann).2.le) htw
    subst hw_eq
    have hEq_pl : α u₀ = p1bStep2_planeChartMap S Φ_emb
        (euc2ProdToEuc4 (complexToEuc2CLE_A8 (p.parametrize x), 0)) := by
      refine hEq.trans ?_
      simp only [p1bStep2_torusChartMap, p1bStep2_planeChartMap, euc4ToEuc2Prod_euc2ProdToEuc4,
        complexTwoToEuc4CLE_A8_symm_prod, complexToEuc2CLE_A8.symm_apply_apply, map_zero,
        HandleSites.thickenedBase, Prod.map_apply, id_eq]
      exact congrArg (fun a => Φ_emb (S.chart (a, (0 : ℂ)))) (S.sites.seam_identification hp hx_ann).symm
    exact p1bStep2_framedSurface_seam_sign orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp hx_ann hEq_pl
  · have htor : ∃ p' ∈ S.sites.sites, ∃ w' ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        S.sites.torusInclusion p' (torusParam w') = S.sites.torusInclusion p (torusParam w) :=
      ⟨p, hp, w, hw, rfl⟩
    unfold p1bStep2_surfaceOrientedSign4D
    rw [dite_eq_right hpl, dite_eq_left htor]
    have hsrc' : torusParam htor.choose_spec.2.choose ∈ torusChartSource := by
      rintro ⟨q, hq, heq⟩
      have hqe := torusParam_eq_of_interior
        (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))))
        htor.choose_spec.2.choose_spec.1.1 heq
      exact htor.choose_spec.2.choose_spec.1.2 ⟨q, hq, hqe⟩
    obtain ⟨hp_eq, ht_eq⟩ := S.sites.torusInclusion_eq htor.choose_spec.1 hp hsrc' htor_src
      htor.choose_spec.2.choose_spec.2
    have hw_eq : htor.choose_spec.2.choose = w :=
      torusParam_eq_of_interior (openUnitSquare_subset htor.choose_spec.2.choose_spec.1.1) hw.1 ht_eq
    rw [hw_eq, hp_eq]


end FramedSurfaceSlide

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_framedSurface_planeChart
#print axioms Poincare4DModern.Core.p1bStep2_framedSurface_torusChart
#print axioms Poincare4DModern.Core.p1bStep2_framedSurface_seam_sign
#print axioms Poincare4DModern.Core.p1bStep2_surfaceOrientedSign4D_plane
#print axioms Poincare4DModern.Core.p1bStep2_surfaceOrientedSign4D_torus
