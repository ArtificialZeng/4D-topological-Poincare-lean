import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04A2_ShellThresholdAndPinch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04A3: Open Embedding Inverse & Collar Transition Sign
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04A3_CollarPullbackAndHit4D`)

Connects any Stage-1 torus chart `(G, UG, V_inj)` (`s2b_stage1Shell_threshold`) to any smooth cap
`C : SmoothCap4D b` attached along `G ∘ (if isB then torusBasisBMap else torusBasisAMap)` whose open
core avoids `G '' modelPuncturedTorus4D`:

1. **`s2b_bijective_of_near_bij`**, **`s2b_isOpen_bijective_fderiv`**, and **`s2b_open_embedding_inv`**:
   Openness of `Bijective` in `Euc n →L[ℝ] Euc n` and global `ContMDiffOn ∞` inverse `F_inv` of any
   regular smooth embedding `F : Euc4 → M` on open `U_F`.
2. **`s2b_exists_collar_transition`**:
   Constructs mutual `C^∞` transition maps `H = G⁻¹ ∘ C.disc.extMap` (`W_col → V_col`) and
   `H_inv = C.disc.extMap⁻¹ ∘ G` (`V_col → W_col`) around `s2bAttachingCompact`, and proves via
   connectedness of `S¹ × D²` that the outward radial derivative
   `fderiv ℝ (fun z => ‖torusThickInvV (H z)‖ ^ 2 - 1) (u, w) (u, 0)` is **strictly negative**
   everywhere on `S¹ × D²`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1: Openness of Bijectivity & Global Smooth Embedding Inverse -/

section OpenEmbeddingInvS2B

/-- Any linear operator on `Euc n` sufficiently close to a bijective operator `L₀` is bijective. -/
lemma s2b_bijective_of_near_bij {n : ℕ} {L₀ L : Euc n →L[ℝ] Euc n}
    (hL₀ : Function.Bijective L₀)
    (hnear : ‖(ContinuousLinearEquiv.ofBijective L₀ (LinearMap.ker_eq_bot.mpr hL₀.1)
      (LinearMap.range_eq_top.mpr hL₀.2)).symm.toContinuousLinearMap.comp L -
      ContinuousLinearMap.id ℝ (Euc n)‖ < 1) :
    Function.Bijective L := by
  let eL := ContinuousLinearEquiv.ofBijective L₀ (LinearMap.ker_eq_bot.mpr hL₀.1)
    (LinearMap.range_eq_top.mpr hL₀.2)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hsub : (eL.symm.toContinuousLinearMap.comp L - ContinuousLinearMap.id ℝ (Euc n)) v = -v := by
      simp [hv]
    have h1 : ‖v‖ ≤ ‖eL.symm.toContinuousLinearMap.comp L - ContinuousLinearMap.id ℝ (Euc n)‖ * ‖v‖ := by
      simpa [hsub] using (eL.symm.toContinuousLinearMap.comp L - ContinuousLinearMap.id ℝ (Euc n)).le_opNorm v
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Bijectivity of `fderiv ℝ f` is an open condition for any `ContDiffOn ℝ ∞` map `f : Euc n → Euc n`. -/
lemma s2b_isOpen_bijective_fderiv {n : ℕ} {f : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    IsOpen {z : Euc n | z ∈ U ∧ Function.Bijective (fderiv ℝ f z)} := by
  rw [isOpen_iff_mem_nhds]; rintro z ⟨hzU, hbij⟩
  let eL := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hcont : ContinuousAt (fun w => eL.symm.toContinuousLinearMap.comp (fderiv ℝ f w) -
      ContinuousLinearMap.id ℝ (Euc n)) z := by
    have hfd : ContinuousAt (fderiv ℝ f) z :=
      (hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hzU)
    exact ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) eL.symm.toContinuousLinearMap).continuous.continuousAt.comp
      hfd).sub continuousAt_const
  have h0 : eL.symm.toContinuousLinearMap.comp (fderiv ℝ f z) - ContinuousLinearMap.id ℝ (Euc n) = 0 := by
    ext v; simp [eL]
  have hlt0 : ‖eL.symm.toContinuousLinearMap.comp (fderiv ℝ f z) - ContinuousLinearMap.id ℝ (Euc n)‖ < 1 := by
    rw [h0, norm_zero]; norm_num
  have hlt : ∀ᶠ w in 𝓝 z, ‖eL.symm.toContinuousLinearMap.comp (fderiv ℝ f w) -
      ContinuousLinearMap.id ℝ (Euc n)‖ < 1 :=
    hcont.norm.eventually (Iio_mem_nhds hlt0)
  filter_upwards [hU.mem_nhds hzU, hlt] with w hwU hwlt
  exact ⟨hwU, s2b_bijective_of_near_bij hbij hwlt⟩

omit [SecondCountableTopology M] in
/-- Any `C^∞` regular injective map `F : Euc4 → M` on open `U_F` has open image `F '' U_F` and a
global `ContMDiffOn ∞` inverse `F_inv : M → Euc4` on `F '' U_F`. -/
theorem s2b_open_embedding_inv
    {F : Euc4 → M} {U_F : Set Euc4}
    (hUF_open : IsOpen U_F)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_F)
    (hF_bij : ∀ z ∈ U_F, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F U_F) :
    IsOpen (F '' U_F) ∧
    ∃ F_inv : M → Euc4,
      (∀ z ∈ U_F, F_inv (F z) = z) ∧
      (∀ x ∈ F '' U_F, F_inv x ∈ U_F ∧ F (F_inv x) = x) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F '' U_F) := by
  classical
  let F_inv : M → Euc4 := fun x => if h : ∃ z ∈ U_F, F z = x then Classical.choose h else 0
  have hleft : ∀ z ∈ U_F, F_inv (F z) = z := fun z hz => by
    have hex : ∃ z' ∈ U_F, F z' = F z := ⟨z, hz, rfl⟩
    simp only [F_inv, hex, ↓reduceDIte]
    exact hF_inj (Classical.choose_spec hex).1 hz (Classical.choose_spec hex).2
  have hright : ∀ x ∈ F '' U_F, F_inv x ∈ U_F ∧ F (F_inv x) = x := fun x hx => by
    have hex : ∃ z ∈ U_F, F z = x := hx
    simp only [F_inv, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hloc : ∀ z ∈ U_F, ∃ W : Set M, IsOpen W ∧ F z ∈ W ∧ W ⊆ F '' U_F ∧
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F z) := fun z hz => by
    let e := chartAt Euc4 (F z)
    let g : Euc4 → Euc4 := e ∘ F
    have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F z) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 (F z)))
    have hg_cd : ContDiffAt ℝ ∞ g z :=
      contMDiffAt_iff_contDiffAt.mp (he_cd.comp z (hF_cd.contMDiffAt (hUF_open.mem_nhds hz)))
    let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ g z)
      (LinearMap.ker_eq_bot.mpr (hF_bij z hz).1) (LinearMap.range_eq_top.mpr (hF_bij z hz).2)
    have hsf : HasStrictFDerivAt g (eL : Euc4 →L[ℝ] Euc4) z := hg_cd.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph g
    have hz_loc : z ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
    have hF_src : IsOpen (U_F ∩ F ⁻¹' e.source) :=
      hF_cd.continuousOn.isOpen_inter_preimage hUF_open e.open_source
    let B_z : Set Euc4 := (U_F ∩ F ⁻¹' e.source) ∩ loc.source
    have hBz_open : IsOpen B_z := hF_src.inter loc.open_source
    have hz_Bz : z ∈ B_z := ⟨⟨hz, mem_chart_source Euc4 (F z)⟩, hz_loc⟩
    let V_z : Set Euc4 := loc.target ∩ loc.symm ⁻¹' B_z
    have hVz_open : IsOpen V_z := loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hBz_open
    have hgz_Vz : g z ∈ V_z := ⟨loc.map_source hz_loc, by
      show loc.symm (g z) ∈ B_z; rw [show g z = loc z from rfl, loc.left_inv hz_loc]; exact hz_Bz⟩
    let W : Set M := e.source ∩ e ⁻¹' V_z
    have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source hVz_open
    have hFz_W : F z ∈ W := ⟨mem_chart_source Euc4 (F z), hgz_Vz⟩
    have hW_sub : W ⊆ F '' U_F := fun x hx => by
      let y := loc.symm (e x)
      have hy_Bz : y ∈ B_z := hx.2.2
      have hFy : F y = x := e.injOn hy_Bz.1.2 hx.1 (loc.right_inv hx.2.1)
      exact ⟨y, hy_Bz.1.1, hFy⟩
    have hev : F_inv =ᶠ[𝓝 (F z)] (loc.symm ∘ e) := by
      filter_upwards [hW_open.mem_nhds hFz_W] with x hx
      let y := loc.symm (e x)
      have hy_Bz : y ∈ B_z := hx.2.2
      have hFy : F y = x := e.injOn hy_Bz.1.2 hx.1 (loc.right_inv hx.2.1)
      change F_inv x = y
      rw [← hFy, hleft y hy_Bz.1.1]
    have hloc_inv_cd : ContDiffAt ℝ ∞ loc.symm (g z) :=
      hg_cd.to_localInverse hsf.hasFDerivAt (by simp)
    have hFinv_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F z) :=
      (hloc_inv_cd.contMDiffAt.comp (F z) he_cd).congr_of_eventuallyEq hev
    exact ⟨W, hW_open, hFz_W, hW_sub, hFinv_cd⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun x hx => ?_, F_inv, hleft, hright, fun x hx => ?_⟩
  · rcases hx with ⟨z, hz, rfl⟩
    obtain ⟨W, hW_open, hFz_W, hW_sub, _⟩ := hloc z hz
    exact Filter.mem_of_superset (hW_open.mem_nhds hFz_W) hW_sub
  · rcases hx with ⟨z, hz, rfl⟩
    obtain ⟨_, _, _, _, hcd⟩ := hloc z hz
    exact hcd.contMDiffWithinAt

end OpenEmbeddingInvS2B

/-! ## Section 2: Collar Transition & Outward Radial Derivative Sign -/

section CollarTransitionS2B

/-- Compact attaching-region model `S¹ × D²` embedded in `Euc4`. -/
def s2bAttachingCompact : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ ≤ 1}

lemma s2bAttachingCompact_eq_image :
    s2bAttachingCompact =
      euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
  ext z; constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(euc4FstCLM z, euc4SndCLM z), ⟨mem_sphere_zero_iff_norm.mpr h1, mem_closedBall_zero_iff.mpr h2⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).1‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp hu
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw

lemma s2bAttachingCompact_isCompact : IsCompact s2bAttachingCompact := by
  rw [s2bAttachingCompact_eq_image]
  exact ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image
    euc2ProdToEuc4CLM.continuous

lemma s2b_isConnected_unitSphere2D : IsConnected (Metric.sphere (0 : Euc 2) 1) := by
  have hEq : Metric.sphere (0 : Euc 2) 1 = (fun t : ℝ => rotAngle2D t torusBaseE0) '' Set.univ := by
    ext u; constructor
    · intro hu
      have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hn] at this
        simpa [Real.norm_eq_abs] using this.symm
      have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (0 : Fin 2)).trans_eq hn
      let c := Real.arccos (u 0)
      have hcos : Real.cos c = u 0 := Real.cos_arccos (abs_le.mp hu0).1 (abs_le.mp hu0).2
      have hsin_sq : Real.sin c ^ 2 = u 1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq c; rw [hcos] at this; linarith
      have hsin_nn : 0 ≤ Real.sin c :=
        Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      rcases le_total 0 (u 1) with h1 | h1
      · refine ⟨c, trivial, ?_⟩
        have hsin : Real.sin c = u 1 := by nlinarith
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, hcos, hsin]
      · refine ⟨-c, trivial, ?_⟩
        have hsin : Real.sin c = -u 1 := by nlinarith
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_neg, Real.sin_neg, hcos, hsin]
    · rintro ⟨t, _, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]
  have hcont : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hneg : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => -(rotAngle2D t torusAntiE0) := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
    rw [hneg]; exact s2b_contDiff_rotAngle2D_anti.continuous.neg
  rw [hEq]
  exact isConnected_univ.image _ hcont.continuousOn

lemma s2bAttachingCompact_isConnected : IsConnected s2bAttachingCompact := by
  rw [s2bAttachingCompact_eq_image]
  have hD2 : IsConnected (Metric.closedBall (0 : Euc 2) 1) :=
    (convex_closedBall (0 : Euc 2) 1).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)
  exact (s2b_isConnected_unitSphere2D.prod hD2).image _ euc2ProdToEuc4CLM.continuous.continuousOn

/-- Outward radial collar parameterization at radius `1 + δ_v` around `torusBasisA/BMap`. -/
def s2bCollarOutPt (isB : Bool) (θ w_in : Euc 2) (δ_v : ℝ) : Euc4 :=
  if isB then
    torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w_in 0) torusAntiE0) θ
      ((1 + δ_v) • rotAngle2D ((1 / 8 : ℝ) * w_in 1) torusAntiE0)
  else
    torusThickMap θ (rotAngle2D ((1 / 8 : ℝ) * w_in 0) torusAntiE0)
      ((1 + δ_v) • rotAngle2D ((1 / 8 : ℝ) * w_in 1) torusBaseE0)

lemma s2bCollarOutPt_zero (isB : Bool) (p : attachingRegion) :
    s2bCollarOutPt isB p.1.1.1 p.1.2.1 0 = if isB then torusBasisBMap p else torusBasisAMap p := by
  cases isB <;> simp [s2bCollarOutPt, torusBasisAMap, torusBasisBMap]

lemma s2bCollarOutPt_mem_model (isB : Bool) (p : attachingRegion) :
    (if isB then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
  have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans
    (mem_closedBall_zero_iff.mp p.1.2.2)
  have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hanti : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi],
        by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
    nlinarith
  cases isB
  · refine ⟨((⟨p.1.1.1, p.2⟩,
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩),
      ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2
    linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  · refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩,
      ⟨p.1.1.1, p.2⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩),
      ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 + ‖p.1.1.1 - torusBaseE0‖ ^ 2
    linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

lemma s2b_contDiff_collarOutPt (isB : Bool) :
    ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => s2bCollarOutPt isB q.1.1 q.1.2 q.2) := by
  have hθ : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => q.1.1) := contDiff_fst.comp contDiff_fst
  have hw : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have hδ : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => q.2) := contDiff_snd
  have hw0 : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => q.1.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hw
  have hw1 : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => q.1.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hw
  have hRotBase : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => -(rotAngle2D t torusAntiE0) := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
    rw [hEq]; exact s2b_contDiff_rotAngle2D_anti.neg
  have hA0 : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => rotAngle2D ((1 / 8 : ℝ) * q.1.2 0) torusAntiE0) :=
    s2b_contDiff_rotAngle2D_anti.comp (contDiff_const.mul hw0)
  have hV_A : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => (1 + q.2) • rotAngle2D ((1 / 8 : ℝ) * q.1.2 1) torusBaseE0) :=
    (contDiff_const.add hδ).smul (hRotBase.comp (contDiff_const.mul hw1))
  have hV_B : ContDiff ℝ ∞ (fun q : (Euc 2 × Euc 2) × ℝ => (1 + q.2) • rotAngle2D ((1 / 8 : ℝ) * q.1.2 1) torusAntiE0) :=
    (contDiff_const.add hδ).smul (s2b_contDiff_rotAngle2D_anti.comp (contDiff_const.mul hw1))
  have hthick {f₁ f₂ f₃ : (Euc 2 × Euc 2) × ℝ → Euc 2}
      (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (hf₃ : ContDiff ℝ ∞ f₃) :
      ContDiff ℝ ∞ (fun q => torusThickMap (f₁ q) (f₂ q) (f₃ q)) := by
    have hc1 : ContDiff ℝ ∞ (fun q => (1 : ℝ) + (1 / 4 : ℝ) * (f₃ q) 0) :=
      contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hf₃))
    have hc2 : ContDiff ℝ ∞ (fun q => (1 : ℝ) + (1 / 4 : ℝ) * (f₃ q) 1) :=
      contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hf₃))
    exact contDiff_euc2ProdToEuc4.comp ((hc1.smul hf₁).prodMk (hc2.smul hf₂))
  cases isB
  · simpa [s2bCollarOutPt] using hthick hθ hA0 hV_A
  · simpa [s2bCollarOutPt] using hthick hA0 hθ hV_B

lemma s2b_contDiff_norm_sq_euc2' : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
  have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
    funext v; exact (real_inner_self_eq_norm_sq v).symm
  rw [hEq]; exact contDiff_id.inner ℝ contDiff_id

/-- Mutual smooth collar transition data `(W_col, V_col, H, H_inv)` between a Stage-1 torus chart
`(G, V_inj)` and a `SmoothCap4D b` `C` attached along `G ∘ torusBasisA/BMap`, together with strict
negative radial derivative everywhere on `s2bAttachingCompact`. -/
structure S2BCollarTransition
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : Euc4 → M) (V_inj : Set Euc4) (C : SmoothCap4D b) (isB : Bool) where
  W_col : Set Euc4
  V_col : Set Euc4
  H : Euc4 → Euc4
  H_inv : Euc4 → Euc4
  hW_open : IsOpen W_col
  hV_open : IsOpen V_col
  hAtt_sub : s2bAttachingCompact ⊆ W_col
  hV_sub_inj : V_col ⊆ V_inj
  hV_sub_dom : V_col ⊆ torusThickOpenDom
  hH_mapsTo : Set.MapsTo H W_col V_col
  hHinv_mapsTo : Set.MapsTo H_inv V_col W_col
  hH_cd : ContDiffOn ℝ ∞ H W_col
  hHinv_cd : ContDiffOn ℝ ∞ H_inv V_col
  hH_bij : ∀ z ∈ W_col, Function.Bijective (fderiv ℝ H z)
  hHinv_bij : ∀ y ∈ V_col, Function.Bijective (fderiv ℝ H_inv y)
  hH_left : ∀ z ∈ W_col, H_inv (H z) = z
  hH_right : ∀ y ∈ V_col, H (H_inv y) = y
  hGH : ∀ z ∈ W_col, G (H z) = C.disc.extMap z
  hCHinv : ∀ y ∈ V_col, C.disc.extMap (H_inv y) = G y
  hH_att : ∀ p : attachingRegion,
    H (handleToEuc4 p.1) = if isB then torusBasisBMap p else torusBasisAMap p
  hBdy_sub : ∀ p : attachingRegion, (if isB then torusBasisBMap p else torusBasisAMap p) ∈ V_col
  hRad_neg : ∀ z ∈ s2bAttachingCompact,
    fderiv ℝ (fun x => ‖torusThickInvV (H x)‖ ^ 2 - 1) z (euc2ProdToEuc4 (euc4FstCLM z, 0)) < 0
  hKer_vanish : ∀ z ∈ s2bAttachingCompact, ∀ v : Euc4,
    ⟪euc4FstCLM z, euc4FstCLM v⟫ = 0 →
      fderiv ℝ (fun x => ‖torusThickInvV (H x)‖ ^ 2 - 1) z v = 0

omit [SecondCountableTopology M] in
/-- Constructs `S2BCollarTransition G V_inj C isB` from attaching-region agreement and open-core
disjointness from `G '' modelPuncturedTorus4D`. -/
theorem s2b_exists_collar_transition
    {G : Euc4 → M} {UG V_inj : Set Euc4}
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hV_open : IsOpen V_inj) (hMod_V : modelPuncturedTorus4D ⊆ V_inj)
    (hV_UG : V_inj ⊆ UG) (hG_inj : Set.InjOn G V_inj)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (isB : Bool)
    (hAtt : ∀ p : attachingRegion,
      C.disc.framing p.1 = G (if isB then torusBasisBMap p else torusBasisAMap p))
    (hOpen_disj : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (G '' modelPuncturedTorus4D)) :
    Nonempty (S2BCollarTransition G V_inj C isB) := by
  classical
  -- Step 1: Open regularity locus of `C.disc.extMap` around `s2bAttachingCompact`.
  let U_reg : Set Euc4 := {z : Euc4 | Function.Bijective
    (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z)}
  have hUreg_open : IsOpen U_reg := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    let e := chartAt Euc4 (C.disc.extMap z)
    let U_e := C.disc.extMap ⁻¹' e.source
    have hUe_open : IsOpen U_e := e.open_source.preimage C.disc.contMDiff_extMap.continuous
    have hg_cd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) U_e :=
      contMDiffOn_iff_contDiffOn.mp <|
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          C.disc.contMDiff_extMap.contMDiffOn fun _ hw => hw
    have hbij_open := s2b_isOpen_bijective_fderiv hUe_open hg_cd
    filter_upwards [hbij_open.mem_nhds ⟨mem_chart_source Euc4 _, hz⟩] with w ⟨hw_e, hw_bij⟩
    have htr := tube4d_chart_transition_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      hw_e (mem_chart_source Euc4 (C.disc.extMap w))
    have hev : (chartAt Euc4 (C.disc.extMap w) ∘ C.disc.extMap) =ᶠ[𝓝 w]
        (chartAt Euc4 (C.disc.extMap w) ∘ e.symm) ∘ (e ∘ C.disc.extMap) := by
      filter_upwards [hUe_open.mem_nhds hw_e] with x hx
      simp [Function.comp_apply, e.left_inv hx]
    have hg_diff : DifferentiableAt ℝ (e ∘ C.disc.extMap) w :=
      (hg_cd.contDiffAt (hUe_open.mem_nhds hw_e)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap w) ∘ C.disc.extMap) w)
    rw [hev.fderiv_eq, fderiv_comp w (htr.1.differentiableAt (by simp)) hg_diff]
    exact htr.2.comp hw_bij
  have hAtt_Ureg : s2bAttachingCompact ⊆ U_reg := fun z ⟨h1, h2⟩ => by
    let p : StandardHandle := (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr h2⟩)
    have hp : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    simpa [U_reg, hp] using C.bij_fderiv p
  have hC_inj_att : Set.InjOn C.disc.extMap s2bAttachingCompact := fun z₁ hz₁ z₂ hz₂ hEq => by
    let p₁ : attachingRegion := ⟨(⟨euc4FstCLM z₁, mem_closedBall_zero_iff.mpr hz₁.1.le⟩,
      ⟨euc4SndCLM z₁, mem_closedBall_zero_iff.mpr hz₁.2⟩), mem_sphere_zero_iff_norm.mpr hz₁.1⟩
    let p₂ : attachingRegion := ⟨(⟨euc4FstCLM z₂, mem_closedBall_zero_iff.mpr hz₂.1.le⟩,
      ⟨euc4SndCLM z₂, mem_closedBall_zero_iff.mpr hz₂.2⟩), mem_sphere_zero_iff_norm.mpr hz₂.1⟩
    have h1 : C.disc.extMap z₁ = b.map p₁ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁]; exact (C.disc.extMap_eq p₁.1).trans (C.disc.agrees_boundary p₁)
    have h2 : C.disc.extMap z₂ = b.map p₂ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₂]; exact (C.disc.extMap_eq p₂.1).trans (C.disc.agrees_boundary p₂)
    have hp := b.isEmbedding.injective (h1.symm.trans (hEq.trans h2))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg (fun q : attachingRegion => handleToEuc4 q.1) hp
  obtain ⟨r_W, hrW0, hrW_sub, hC_inj_W⟩ := r2b_injOn_open_nhds_of_compact hUreg_open
    s2bAttachingCompact_isCompact hAtt_Ureg C.disc.contMDiff_extMap.contMDiffOn (fun _ hz => hz) hC_inj_att
  let W_inj := Metric.thickening r_W s2bAttachingCompact
  have hWinj_open : IsOpen W_inj := Metric.isOpen_thickening
  have hAtt_Winj : s2bAttachingCompact ⊆ W_inj := Metric.self_subset_thickening hrW0 _
  let V_td := V_inj ∩ torusThickOpenDom
  have hVtd_open : IsOpen V_td := hV_open.inter isOpen_torusThickOpenDom
  obtain ⟨hGV_open, G_inv, hGinv_l, hGinv_r, hGinv_cd⟩ := s2b_open_embedding_inv hVtd_open
    (hG_cd.mono (inter_subset_left.trans hV_UG)) (fun z hz => hG_bij z (hV_UG hz.1))
    (hG_inj.mono inter_subset_left)
  obtain ⟨hCW_open, C_inv, hCinv_l, hCinv_r, hCinv_cd⟩ := s2b_open_embedding_inv hWinj_open
    C.disc.contMDiff_extMap.contMDiffOn (fun z hz => hrW_sub hz) hC_inj_W
  let W_col : Set Euc4 := W_inj ∩ C.disc.extMap ⁻¹' (G '' V_td)
  let V_col : Set Euc4 := V_td ∩ G ⁻¹' (C.disc.extMap '' W_inj)
  have hWcol_open : IsOpen W_col := hWinj_open.inter (hGV_open.preimage C.disc.contMDiff_extMap.continuous)
  have hVcol_open : IsOpen V_col :=
    (hG_cd.continuousOn.mono (inter_subset_left.trans hV_UG)).isOpen_inter_preimage hVtd_open hCW_open
  have hMod_td : modelPuncturedTorus4D ⊆ V_td := fun _ hz => by
    refine ⟨hMod_V hz, ?_⟩
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
    have hv := mem_closedBall_zero_iff.mp v.2
    exact (torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv).trans_lt (by norm_num))).2.2.2
  have hAtt_Wcol : s2bAttachingCompact ⊆ W_col := fun z hz => by
    let p : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    refine ⟨hAtt_Winj hz, if isB then torusBasisBMap p else torusBasisAMap p,
      hMod_td (s2bCollarOutPt_mem_model isB p), ?_⟩
    rw [← hAtt p, ← C.disc.extMap_eq p.1]; exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)
  let H : Euc4 → Euc4 := G_inv ∘ C.disc.extMap
  let H_inv : Euc4 → Euc4 := C_inv ∘ G
  have hH_maps : Set.MapsTo H W_col V_col := fun z hz => by
    obtain ⟨hmem, hEq⟩ := hGinv_r _ hz.2
    exact ⟨hmem, z, hz.1, hEq.symm⟩
  have hHinv_maps : Set.MapsTo H_inv V_col W_col := fun y hy => by
    obtain ⟨hmem, hEq⟩ := hCinv_r _ hy.2
    exact ⟨hmem, y, hy.1, hEq.symm⟩
  have hGH : ∀ z ∈ W_col, G (H z) = C.disc.extMap z := fun _ hz => (hGinv_r _ hz.2).2
  have hCHinv : ∀ y ∈ V_col, C.disc.extMap (H_inv y) = G y := fun _ hy => (hCinv_r _ hy.2).2
  have hH_left : ∀ z ∈ W_col, H_inv (H z) = z := fun z hz => by
    change C_inv (G (H z)) = z; rw [hGH z hz, hCinv_l z hz.1]
  have hH_right : ∀ y ∈ V_col, H (H_inv y) = y := fun y hy => by
    change G_inv (C.disc.extMap (H_inv y)) = y; rw [hCHinv y hy, hGinv_l y hy.1]
  have hH_cd : ContDiffOn ℝ ∞ H W_col :=
    contMDiffOn_iff_contDiffOn.mp (hGinv_cd.comp C.disc.contMDiff_extMap.contMDiffOn fun _ hz => hz.2)
  have hHinv_cd : ContDiffOn ℝ ∞ H_inv V_col :=
    contMDiffOn_iff_contDiffOn.mp (hCinv_cd.comp
      (hG_cd.mono (inter_subset_left.trans (inter_subset_left.trans hV_UG))) fun _ hy => hy.2)
  have hH_bij : ∀ z ∈ W_col, Function.Bijective (fderiv ℝ H z) := fun z hz => by
    have hev : (H_inv ∘ H) =ᶠ[𝓝 z] id := by
      filter_upwards [hWcol_open.mem_nhds hz] with x hx; exact hH_left x hx
    have hcomp : (fderiv ℝ H_inv (H z)).comp (fderiv ℝ H z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z ((hHinv_cd.contDiffAt (hVcol_open.mem_nhds (hH_maps hz))).differentiableAt (by simp))
        ((hH_cd.contDiffAt (hWcol_open.mem_nhds hz)).differentiableAt (by simp)), hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ H z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hHinv_bij : ∀ y ∈ V_col, Function.Bijective (fderiv ℝ H_inv y) := fun y hy => by
    have hev : (H ∘ H_inv) =ᶠ[𝓝 y] id := by
      filter_upwards [hVcol_open.mem_nhds hy] with x hx; exact hH_right x hx
    have hcomp : (fderiv ℝ H (H_inv y)).comp (fderiv ℝ H_inv y) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp y ((hH_cd.contDiffAt (hWcol_open.mem_nhds (hHinv_maps hy))).differentiableAt (by simp))
        ((hHinv_cd.contDiffAt (hVcol_open.mem_nhds hy)).differentiableAt (by simp)), hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ H_inv y) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hH_att : ∀ p : attachingRegion, H (handleToEuc4 p.1) = if isB then torusBasisBMap p else torusBasisAMap p := fun p => by
    change G_inv (C.disc.extMap (handleToEuc4 p.1)) = _
    rw [C.disc.extMap_eq p.1, hAtt p, hGinv_l _ (hMod_td (s2bCollarOutPt_mem_model isB p))]
  have hBdy_sub : ∀ p : attachingRegion, (if isB then torusBasisBMap p else torusBasisAMap p) ∈ V_col := fun p => by
    rw [← hH_att p]; refine hH_maps (hAtt_Wcol ⟨?_, ?_⟩)
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1.1, p.1.2.1))).1‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1.1, p.1.2.1))).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
  -- Step 2: Smoothness of `φ(x) := ‖torusThickInvV (H x)‖² - 1` on `W_col` and tangent vanishing.
  let φ : Euc4 → ℝ := fun x => ‖torusThickInvV (H x)‖ ^ 2 - 1
  have hφ_cd : ContDiffOn ℝ ∞ φ W_col :=
    ((s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
        hH_cd fun _ hz => (hH_maps hz).1.2)).sub contDiffOn_const)
  have hφ_att_zero : ∀ z ∈ s2bAttachingCompact, φ z = 0 := fun z hz => by
    let p : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hzEq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hHz : H z = if isB then torusBasisBMap p else torusBasisAMap p := hzEq ▸ hH_att p
    dsimp only [φ]; rw [hHz]
    have hnv : ‖torusThickInvV (if isB then torusBasisBMap p else torusBasisAMap p)‖ = 1 := by
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold torusBasisAMap
        set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
        have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
          (θ := p.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) (v := v_in)
          (mem_sphere_zero_iff_norm.mp p.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
        rw [k3, hv]
      · simp only [↓reduceIte]; unfold torusBasisBMap
        set v_in : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
        have hv : ‖v_in‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
          (θ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) (φ := p.1.1.1) (v := v_in)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p.2)
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
        rw [k3, hv]
    rw [hnv]; norm_num
  have hKer_int : ∀ z ∈ s2bAttachingCompact, ‖euc4SndCLM z‖ < 1 → ∀ v : Euc4,
      ⟪euc4FstCLM z, euc4FstCLM v⟫ = 0 → fderiv ℝ φ z v = 0 := fun z hz hlt v hv => by
    let u := euc4FstCLM z; let w := euc4SndCLM z; let v₁ := euc4FstCLM v; let v₂ := euc4SndCLM v
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (‖u + t • v₁‖⁻¹ • (u + t • v₁), w + t • v₂)
    have hu1 : ‖u‖ = 1 := hz.1
    have hγ0 : γ 0 = z := by
      dsimp only [γ]; simp only [zero_smul, add_zero, hu1, inv_one, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hnorm_d : HasDerivAt (fun t : ℝ => ‖u + t • v₁‖) 0 0 := by
      have hsq : HasDerivAt (fun t : ℝ => ‖u + t • v₁‖ ^ 2) 0 0 := by
        have hEq : (fun t : ℝ => ‖u + t • v₁‖ ^ 2) = fun t => 1 + t ^ 2 * ‖v₁‖ ^ 2 := by
          funext t; rw [norm_add_sq_real, hu1, one_pow, real_inner_smul_right, hv, mul_zero,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        rw [hEq]
        have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v₁‖ ^ 2))
        convert h0 using 1; simp
      have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (‖u + t • v₁‖ ^ 2))
          (0 / (2 * Real.sqrt (‖u + (0 : ℝ) • v₁‖ ^ 2))) 0 := hsq.sqrt (by simp [hu1])
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hfst_d : HasDerivAt (fun t : ℝ => ‖u + t • v₁‖⁻¹ • (u + t • v₁)) v₁ 0 := by
      have hinv : HasDerivAt (fun t : ℝ => ‖u + t • v₁‖⁻¹) 0 0 := by
        have h := hnorm_d.inv (by simp [hu1])
        convert h using 1; simp [hu1]
      have hlin : HasDerivAt (fun t : ℝ => u + t • v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add u
      have hsm := hinv.smul hlin
      convert hsm using 1; simp [hu1]
    have hsnd_d : HasDerivAt (fun t : ℝ => w + t • v₂) v₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₂).const_add w
    have hγd : HasDerivAt γ v 0 := by
      have h := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (hfst_d.prodMk hsnd_d)
      have hv_eq : euc2ProdToEuc4CLM (v₁, v₂) = v := euc2ProdToEuc4_euc4ToEuc2Prod v
      rw [hv_eq] at h
      exact h
    have hφγ : (φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      have hc1 : ContinuousAt (fun t : ℝ => ‖u + t • v₁‖) 0 := (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => ‖w + t • v₂‖) 0 := (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
      filter_upwards [hc1.eventually (Ioi_mem_nhds (by simp [hu1] : (0 : ℝ) < ‖u + (0 : ℝ) • v₁‖)),
        hc2.eventually (Iio_mem_nhds (by simpa using hlt : ‖w + (0 : ℝ) • v₂‖ < 1))] with t ht1 ht2
      refine hφ_att_zero (γ t) ⟨?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht1.le), inv_mul_cancel₀ ht1.ne']
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ht2.le
    have hcomp_at : HasFDerivAt φ (fderiv ℝ φ z) (γ 0) := by
      rw [hγ0]; exact ((hφ_cd.contDiffAt (hWcol_open.mem_nhds (hAtt_Wcol hz))).differentiableAt (by simp)).hasFDerivAt
    exact (hcomp_at.comp_hasDerivAt 0 hγd).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hφγ)
  have hKer_vanish : ∀ z ∈ s2bAttachingCompact, ∀ v : Euc4,
      ⟪euc4FstCLM z, euc4FstCLM v⟫ = 0 → fderiv ℝ φ z v = 0 := fun z hz v hv => by
    let seq : ℕ → Euc4 := fun n => euc2ProdToEuc4 (euc4FstCLM z, ((n : ℝ) / ((n : ℝ) + 1)) • euc4SndCLM z)
    have hlim : Tendsto seq atTop (𝓝 z) := by
      have hrat : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        have hEq : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ => (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 1) := by
          funext n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hEq]
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      have h1 : Tendsto (fun n : ℕ => euc2ProdToEuc4CLM (euc4FstCLM z, ((n : ℝ) / ((n : ℝ) + 1)) • euc4SndCLM z))
          atTop (𝓝 (euc2ProdToEuc4CLM (euc4FstCLM z, (1 : ℝ) • euc4SndCLM z))) :=
        euc2ProdToEuc4CLM.continuous.continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds (hrat.smul_const (euc4SndCLM z)))
      rw [one_smul, show euc2ProdToEuc4CLM (euc4FstCLM z, euc4SndCLM z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z] at h1
      exact h1
    have hcont : ContinuousAt (fun x => fderiv ℝ φ x v) z :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
        ((hφ_cd.continuousOn_fderiv_of_isOpen hWcol_open (by simp)).continuousAt (hWcol_open.mem_nhds (hAtt_Wcol hz)))
    have hzero_seq : ∀ n : ℕ, fderiv ℝ φ (seq n) v = 0 := fun n => by
      have h01 : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) ∧ (n : ℝ) / ((n : ℝ) + 1) < 1 :=
        ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
      have hmem : seq n ∈ s2bAttachingCompact := by
        refine ⟨?_, ?_⟩
        · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.1
        · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg h01.1]
          nlinarith [hz.2, norm_nonneg (euc4SndCLM z)]
      have hlt : ‖euc4SndCLM (seq n)‖ < 1 := by
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ < 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg h01.1]
        nlinarith [hz.2, norm_nonneg (euc4SndCLM z)]
      have hv' : ⟪euc4FstCLM (seq n), euc4FstCLM v⟫ = 0 := by
        change ⟪(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1, euc4FstCLM v⟫ = 0
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
      exact hKer_int (seq n) hmem hlt v hv'
    have hconst : ((fun x => fderiv ℝ φ x v) ∘ seq) = fun _ => (0 : ℝ) := funext hzero_seq
    exact tendsto_nhds_unique (hcont.tendsto.comp hlim) (by rw [hconst]; exact tendsto_const_nhds)
  -- Step 3: Nonvanishing radial derivative on `s2bAttachingCompact` and negative sign via connectedness!
  let gRad : Euc4 → ℝ := fun z => fderiv ℝ φ z (euc2ProdToEuc4 (euc4FstCLM z, 0))
  have hgRad_ne : ∀ z ∈ s2bAttachingCompact, gRad z ≠ 0 := fun z hz h0 => by
    have hψ_ne : fderiv ℝ (fun y : Euc4 => ‖torusThickInvV y‖ ^ 2 - 1) (H z) ≠ 0 := by
      intro hzero
      have hHz_dom : H z ∈ torusThickOpenDom := (hH_maps (hAtt_Wcol hz)).1.2
      obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hHz_dom
      have hvn1 : ‖torusThickInvV (H z)‖ = 1 := by
        have := hφ_att_zero z hz; dsimp [φ] at this; nlinarith [norm_nonneg (torusThickInvV (H z))]
      let σ : ℝ → Euc4 := fun t => torusThickMap (torusThickInvTheta (H z)) (torusThickInvPhi (H z)) ((1 + t) • torusThickInvV (H z))
      have hσ0 : σ 0 = H z := by dsimp [σ]; rw [add_zero, one_smul]; exact torusThickMap_torusThickInv hHz_dom
      have hσ_cd : ContDiff ℝ ∞ σ := by
        have hv_cd : ContDiff ℝ ∞ (fun t : ℝ => (1 + t) • torusThickInvV (H z)) := (contDiff_const.add contDiff_id).smul contDiff_const
        have hc1 : ContDiff ℝ ∞ (fun t : ℝ => (1 : ℝ) + (1 / 4 : ℝ) * ((1 + t) • torusThickInvV (H z)) 0) :=
          contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv_cd))
        have hc2 : ContDiff ℝ ∞ (fun t : ℝ => (1 : ℝ) + (1 / 4 : ℝ) * ((1 + t) • torusThickInvV (H z)) 1) :=
          contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv_cd))
        exact contDiff_euc2ProdToEuc4.comp ((hc1.smul contDiff_const).prodMk (hc2.smul contDiff_const))
      have hψ_diff : DifferentiableAt ℝ (fun y : Euc4 => ‖torusThickInvV y‖ ^ 2 - 1) (H z) :=
        (((s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
          ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv)).sub contDiffOn_const).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hHz_dom)).differentiableAt (by simp)
      have hev : (fun t => ‖torusThickInvV (σ t)‖ ^ 2 - 1) =ᶠ[𝓝 (0 : ℝ)] fun t => (1 + t) ^ 2 - 1 := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) by norm_num)] with t ht
        have hv0 : |((1 + t) • torusThickInvV (H z)) 0| < 2 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + t) • torusThickInvV (H z)) (0 : Fin 2))
          rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hvn1, mul_one] at this; linarith [ht.2]
        have hv1 : |((1 + t) • torusThickInvV (H z)) 1| < 2 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + t) • torusThickInvV (H z)) (1 : Fin 2))
          rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hvn1, mul_one] at this; linarith [ht.2]
        obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open hθ1 hφ1 hv0 hv1
        dsimp only [σ]; rw [k3, norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), hvn1, mul_one]
      have hψ_at : HasFDerivAt (fun y : Euc4 => ‖torusThickInvV y‖ ^ 2 - 1)
          (fderiv ℝ (fun y : Euc4 => ‖torusThickInvV y‖ ^ 2 - 1) (H z)) (σ 0) := by
        rw [hσ0]; exact hψ_diff.hasFDerivAt
      have h1 := hψ_at.comp_hasDerivAt 0 (hσ_cd.differentiable (by simp) 0).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 - 1) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2 |>.sub_const (1 : ℝ)
      have heq := h1.unique (h2.congr_of_eventuallyEq hev)
      rw [hzero] at heq; norm_num at heq
    have hφ_ne : fderiv ℝ φ z ≠ 0 := fun hφ0 => hψ_ne <| by
      ext w; obtain ⟨v, rfl⟩ := (hH_bij z (hAtt_Wcol hz)).2 w
      have hψ_diff : DifferentiableAt ℝ (fun y : Euc4 => ‖torusThickInvV y‖ ^ 2 - 1) (H z) :=
        (((s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
          ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv)).sub contDiffOn_const).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds (hH_maps (hAtt_Wcol hz)).1.2)).differentiableAt (by simp)
      have hH_diff : DifferentiableAt ℝ H z := (hH_cd.contDiffAt (hWcol_open.mem_nhds (hAtt_Wcol hz))).differentiableAt (by simp)
      have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hφ0
      change fderiv ℝ ((fun y => ‖torusThickInvV y‖ ^ 2 - 1) ∘ H) z v = 0 at this
      rw [fderiv_comp z hψ_diff hH_diff] at this; simpa using this
    apply hφ_ne; ext v
    let c := ⟪euc4FstCLM z, euc4FstCLM v⟫
    have hker : ⟪euc4FstCLM z, euc4FstCLM (v - c • euc2ProdToEuc4 (euc4FstCLM z, 0))⟫ = 0 := by
      have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, 0)) = euc4FstCLM z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [map_sub, map_smul, hf, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hz.1]; ring
    have hv0 := hKer_vanish z hz _ hker
    rw [map_sub, map_smul, smul_eq_mul] at hv0
    change fderiv ℝ φ z v - c * gRad z = 0 at hv0
    rw [h0, mul_zero, sub_zero] at hv0; exact hv0
  have hgRad_cont : ContinuousOn gRad s2bAttachingCompact := by
    have hfd_cont : ContinuousOn (fderiv ℝ φ) s2bAttachingCompact :=
      (hφ_cd.continuousOn_fderiv_of_isOpen hWcol_open (by simp)).mono hAtt_Wcol
    have hvec_cont : Continuous (fun z : Euc4 => euc2ProdToEuc4 (euc4FstCLM z, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)
    exact ContinuousOn.clm_apply hfd_cont hvec_cont.continuousOn
  -- Sign check at `z₀ = (torusAntiE0, 0)`.
  let z₀ : Euc4 := euc2ProdToEuc4 (torusAntiE0, 0)
  have hz₀_att : z₀ ∈ s2bAttachingCompact := by
    refine ⟨?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusAntiE0]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num
  have hgRad_z₀_neg : gRad z₀ < 0 := by
    refine lt_of_le_of_ne ?_ (hgRad_ne z₀ hz₀_att)
    by_contra hpos; push Not at hpos
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 ((1 - t) • torusAntiE0, 0)
    have hγ0 : γ 0 = z₀ := by simp [γ, z₀]
    have hγd : HasDerivAt γ (-euc2ProdToEuc4 (euc4FstCLM z₀, 0)) 0 := by
      have hf : euc4FstCLM z₀ = torusAntiE0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf]
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) • torusAntiE0) (-torusAntiE0) 0 := by
        have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const torusAntiE0
        rw [zero_sub, neg_one_smul] at h
        exact h
      have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : Euc 2)))
      have heq : euc2ProdToEuc4CLM (-torusAntiE0, (0 : Euc 2)) = -euc2ProdToEuc4 (torusAntiE0, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4CLM, euc2ProdToEuc4]
      rw [heq] at h2
      exact h2
    have hcomp_d : HasDerivAt (φ ∘ γ) (-gRad z₀) 0 := by
      have h_at : HasFDerivAt φ (fderiv ℝ φ z₀) (γ 0) := by
        rw [hγ0]; exact ((hφ_cd.contDiffAt (hWcol_open.mem_nhds (hAtt_Wcol hz₀_att))).differentiableAt (by simp)).hasFDerivAt
      simpa [gRad, map_neg] using h_at.comp_hasDerivAt 0 hγd
    have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (γ t) < 0 := by
      have hlim := hcomp_d.tendsto_slope_zero_right.eventually (Iio_mem_nhds (neg_lt_zero.mpr hpos))
      filter_upwards [hlim, self_mem_nhdsWithin] with t ht ht0
      simp only [Function.comp_apply, zero_add, hγ0, hφ_att_zero z₀ hz₀_att, sub_zero, smul_eq_mul] at ht
      have ht_pos : 0 < t := ht0
      nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
    have hW_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ W_col :=
      ((hγd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (hWcol_open.mem_nhds (hγ0 ▸ hAtt_Wcol hz₀_att)))
    have hpunc_open : IsOpen {y : Euc4 | y ∈ torusThickOpenDom ∧
        (1 / 16 : ℝ) < ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2} := by
      have hc1 : ContinuousOn (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) torusThickOpenDom :=
        ((s2b_contDiff_norm_sq_euc2'.comp_contDiffOn ((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).sub contDiffOn_const)).add
         (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).sub contDiffOn_const))).continuousOn
      exact hc1.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
    have hHz₀_punc : H z₀ ∈ {y : Euc4 | y ∈ torusThickOpenDom ∧
        (1 / 16 : ℝ) < ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2} := by
      refine ⟨(hH_maps (hAtt_Wcol hz₀_att)).1.2, ?_⟩
      let p₀ : attachingRegion := ⟨(⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
      have hHz₀ : H z₀ = if isB then torusBasisBMap p₀ else torusBasisAMap p₀ := hH_att p₀
      have hdiff : ‖torusAntiE0 - torusBaseE0‖ = 2 := by
        have : torusAntiE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 := by
          ext i; fin_cases i <;> (simp [torusAntiE0, torusBaseE0]; try ring)
        rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_torusBaseE0, mul_one]
      cases isB
      · rw [hHz₀]; simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap, p₀, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
        obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open (v := torusBaseE0) norm_torusAntiE0 norm_torusAntiE0
          (by simp [torusBaseE0]) (by simp [torusBaseE0])
        rw [k1, k2, hdiff]; norm_num
      · rw [hHz₀]; simp only [↓reduceIte, torusBasisBMap, p₀, PiLp.zero_apply, mul_zero, rotAngle2D_zero]
        obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open (v := torusAntiE0) norm_torusAntiE0 norm_torusAntiE0
          (by simp [torusAntiE0]) (by simp [torusAntiE0])
        rw [k1, k2, hdiff]; norm_num
    have hPunc_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), H (γ t) ∈ {y : Euc4 | y ∈ torusThickOpenDom ∧
        (1 / 16 : ℝ) < ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2} := by
      have hHγ : ContinuousAt (H ∘ γ) 0 :=
        ((hH_cd.continuousOn.continuousAt (hWcol_open.mem_nhds (hγ0 ▸ hAtt_Wcol hz₀_att))).comp hγd.continuousAt)
      have h0 : (H ∘ γ) 0 ∈ {y : Euc4 | y ∈ torusThickOpenDom ∧
          (1 / 16 : ℝ) < ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2} := by
        change H (γ 0) ∈ _; rw [hγ0]; exact hHz₀_punc
      exact (hHγ.tendsto.mono_left nhdsWithin_le_nhds).eventually (hpunc_open.mem_nhds h0)
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hsmall_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨t, ht0, ht1, htW, htφ, htp⟩ := (hpos_ev.and (hsmall_ev.and (hW_ev.and (hneg_ev.and hPunc_ev)))).exists
    have hvn_le : ‖torusThickInvV (H (γ t))‖ ≤ 1 := by
      dsimp only [φ] at htφ; nlinarith [norm_nonneg (torusThickInvV (H (γ t)))]
    obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit htp.1
    have hH_mod : H (γ t) ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨torusThickInvTheta (H (γ t)), mem_sphere_zero_iff_norm.mpr hθ1⟩,
        ⟨torusThickInvPhi (H (γ t)), mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨torusThickInvV (H (γ t)), mem_closedBall_zero_iff.mpr hvn_le⟩), ⟨htp.2.le, trivial⟩,
        torusThickMap_torusThickInv htp.1⟩
    have hu_open : (1 - t) • torusAntiE0 ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith), norm_torusAntiE0, mul_one]; linarith
    let u_pt : ClosedD2 := ⟨(1 - t) • torusAntiE0, Metric.ball_subset_closedBall hu_open⟩
    have hcore_eq : C.disc.core u_pt = G (H (γ t)) := by
      rw [hGH (γ t) htW]; exact (C.disc.extMap_eq (u_pt, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    exact Set.disjoint_left.mp hOpen_disj ⟨u_pt, hu_open, rfl⟩ ⟨H (γ t), hH_mod, hcore_eq.symm⟩
  have hRad_neg : ∀ z ∈ s2bAttachingCompact, gRad z < 0 := fun z hz => by
    by_contra hge; push Not at hge
    have hpos : 0 < gRad z := lt_of_le_of_ne hge (hgRad_ne z hz).symm
    obtain ⟨w, hw, hw0⟩ := s2bAttachingCompact_isConnected.isPreconnected.intermediate_value
      hz₀_att hz hgRad_cont ⟨hgRad_z₀_neg.le, hpos.le⟩
    exact hgRad_ne w hw hw0
  exact ⟨⟨W_col, V_col, H, H_inv, hWcol_open, hVcol_open, hAtt_Wcol,
    inter_subset_left.trans inter_subset_left, inter_subset_left.trans inter_subset_right,
    hH_maps, hHinv_maps, hH_cd, hHinv_cd, hH_bij, hHinv_bij, hH_left, hH_right,
    hGH, hCHinv, hH_att, hBdy_sub, hRad_neg, hKer_vanish⟩⟩

end CollarTransitionS2B

#print axioms Poincare4DModern.Core.s2b_open_embedding_inv
#print axioms Poincare4DModern.Core.s2b_exists_collar_transition

end Poincare4DModern.Core
