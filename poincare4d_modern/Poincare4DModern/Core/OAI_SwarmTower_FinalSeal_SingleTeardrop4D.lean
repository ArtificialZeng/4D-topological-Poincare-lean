import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropDisk4D
import OAI.DifferentialTopology.Handles.ResolvedStage

/-!
# Frontier #5 Final Seal — Wedge Germ Prescription, Stage-with-Outlets & Collar Blending (`SingleTeardrop4D`)

Self-contained geometric bridge atop `OAI_SwarmTower_FinalSeal_TeardropDisk4D.olean`:
1. **`fs_prescribe_wedge_germs`**: Simultaneously prescribes a joint normal thickening `s` (up to
   constant `M ∈ {1, conj}`, which fixes `ℝ ⊂ ℂ` pointwise) along BOTH generating circles
   `C.generatingCircle p .first` AND `C.generatingCircle p .second` of a handle site `p ∈ C.sites`,
   keeping a compact set `R` (disjoint from `C.torusInclusion p '' torusChartSource`) fixed!
   Uses the left-normalized loop homotopy `H̃(t, v) := H(t, 1)⁻¹ ∘L H(t, v)` fixing `v = 1` to paste
   continuously with the constant homotopy `1` on `range (C.generatingCircle p .first)`.
2. **`fs_exists_towerStage_with_secondDisks`**: Upgrades `EmbeddedCaps.exists_towerStage` for
   `m = .partiallyCapped` to simultaneously export embedded framed `.second` outlet disks
   `D_o : ScaledDisk → ambientSelfMap` with:
   - `freeFactorUntwisted` (`outletRotation (p, .second) = 1`),
   - `DiffeoOn (D_o p) (zeroSlice closedUnitDisk)`,
   - `SameBoundaryGerm (D_o p) (st.surface.outgoingBoundary (⟨p, hp⟩, .second)).chart`,
   - `D_o p '' zeroSlice closedUnitDisk = d₂ p '' closedUnitDisk`,
   - `D_o p '' zeroSlice (ball 0 1) = d₂ p '' ball 0 1` (disjoint from `st.support` and pairwise disjoint).
3. **`fs_exists_collarBlended_starDisk`**: Smooth two-sided boundary collar blending of a star-shaped
   planar disk `d_star` (from `fsStarDisk_exists`) to match a prescribed local smooth neck collar
   `h_cyl : ℝ × ℝ → ℂ` near `(s, ρ) ∈ [-s_in, s_in] × {1}` via explicit polar blending `(S_b, R_b)`,
   with global injectivity proved by 1D MVT and zero second derivatives!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open scoped ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-! ## Section 1 — Smooth `GL(2, ℝ)` Inverse & Wedge Germ Prescription -/

section WedgePrescription

/-- Explicit continuous inverse formula for `M : X → ℂ →L[ℝ] ℂ` landing in `isomorphismLocus ℂ ℂ`. -/
lemma fs_continuousOn_clm_inverse {X : Type*} [TopologicalSpace X] {S : Set X}
    {M : X → ℂ →L[ℝ] ℂ} (hM : ContinuousOn M S)
    (hinv : MapsTo M S (isomorphismLocus ℂ ℂ)) :
    ContinuousOn (fun x => (M x).inverse) S := by
  let a : X → ℝ := fun x => (M x 1).re
  let b : X → ℝ := fun x => (M x Complex.I).re
  let c : X → ℝ := fun x => (M x 1).im
  let d : X → ℝ := fun x => (M x Complex.I).im
  let Δ : X → ℝ := fun x => a x * d x - b x * c x
  have ha : ContinuousOn a S :=
    Complex.continuous_re.comp_continuousOn ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp_continuousOn hM)
  have hb : ContinuousOn b S :=
    Complex.continuous_re.comp_continuousOn ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn hM)
  have hc : ContinuousOn c S :=
    Complex.continuous_im.comp_continuousOn ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp_continuousOn hM)
  have hd : ContinuousOn d S :=
    Complex.continuous_im.comp_continuousOn ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn hM)
  have hΔ_cont : ContinuousOn Δ S := (ha.mul hd).sub (hb.mul hc)
  have hM_mat : ∀ x, M x = fsMat2CLM (a x) (b x) (c x) (d x) := fun x => by
    apply ContinuousLinearMap.ext; intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
    apply Complex.ext <;> simp [fsMat2CLM_apply, a, b, c, d, Complex.real_smul] <;> ring
  have hΔ_ne : ∀ x ∈ S, Δ x ≠ 0 := fun x hx h0 => by
    have hinj := (hinv hx).injective
    by_cases h1 : a x = 0 ∧ c x = 0
    · have : M x 1 = 0 := by apply Complex.ext <;> simp [a, c] at h1 ⊢ <;> tauto
      exact one_ne_zero (hinj (this.trans (map_zero _).symm))
    · let z : ℂ := toComplex (-(b x)) (a x)
      by_cases hz : z = 0
      · have hb0 : b x = 0 := by have := congrArg Complex.re hz; simp [z] at this; exact this
        have ha0 : a x = 0 := by have := congrArg Complex.im hz; simp [z] at this; exact this
        have hc0 : c x ≠ 0 := fun hc' => h1 ⟨ha0, hc'⟩
        let w : ℂ := toComplex (-(d x)) (c x)
        have hw : w ≠ 0 := fun hw0 => hc0 (by have := congrArg Complex.im hw0; simpa [w] using this)
        have hMw : M x w = 0 := by
          rw [hM_mat x]; apply Complex.ext <;> simp [fsMat2CLM_apply, w, ha0, hb0]; ring
        exact hw (hinj (hMw.trans (map_zero _).symm))
      · have hMz : M x z = 0 := by
          rw [hM_mat x]; apply Complex.ext <;> simp [fsMat2CLM_apply, z]
          · ring
          · dsimp only [Δ] at h0; linarith
        exact hz (hinj (hMz.trans (map_zero _).symm))
  let F : X → ℂ →L[ℝ] ℂ := fun x => fsMat2CLM (d x / Δ x) (-(b x) / Δ x) (-(c x) / Δ x) (a x / Δ x)
  have hF_eq : EqOn (fun x => (M x).inverse) F S := fun x hx => by
    have hi := hinv hx
    apply ContinuousLinearMap.ext; intro z
    apply hi.injective
    rw [hi.self_apply_inverse, hM_mat x]
    symm
    apply Complex.ext <;> simp only [F, fsMat2CLM_apply, toComplex_re, toComplex_im]
    · calc a x * (d x / Δ x * z.re + -(b x) / Δ x * z.im) +
            b x * (-(c x) / Δ x * z.re + a x / Δ x * z.im)
          = (Δ x / Δ x) * z.re := by dsimp only [Δ]; ring
        _ = z.re := by rw [div_self (hΔ_ne x hx), one_mul]
    · calc c x * (d x / Δ x * z.re + -(b x) / Δ x * z.im) +
            d x * (-(c x) / Δ x * z.re + a x / Δ x * z.im)
          = (Δ x / Δ x) * z.im := by dsimp only [Δ]; ring
        _ = z.im := by rw [div_self (hΔ_ne x hx), one_mul]
  have hF_cont : ContinuousOn F S := by
    have h1 : ContinuousOn (fun x => (d x / Δ x) • Complex.reCLM + (-(b x) / Δ x) • Complex.imCLM) S :=
      ((hd.div hΔ_cont hΔ_ne).smul continuousOn_const).add
        ((hb.neg.div hΔ_cont hΔ_ne).smul continuousOn_const)
    have h2 : ContinuousOn (fun x => (-(c x) / Δ x) • Complex.reCLM + (a x / Δ x) • Complex.imCLM) S :=
      ((hc.neg.div hΔ_cont hΔ_ne).smul continuousOn_const).add
        ((ha.div hΔ_cont hΔ_ne).smul continuousOn_const)
    have hcomp : (fun x => ((d x / Δ x) • Complex.reCLM + (-(b x) / Δ x) • Complex.imCLM).prod
        ((-(c x) / Δ x) • Complex.reCLM + (a x / Δ x) • Complex.imCLM)) =
        fun x => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
            ((d x / Δ x) • Complex.reCLM + (-(b x) / Δ x) • Complex.imCLM) +
          (ContinuousLinearMap.inr ℝ ℝ ℝ).comp
            ((-(c x) / Δ x) • Complex.reCLM + (a x / Δ x) • Complex.imCLM) := by
      funext x; ext z <;> simp
    exact continuousOn_const.clm_comp
      (hcomp ▸ (continuousOn_const.clm_comp h1).add (continuousOn_const.clm_comp h2))
  exact hF_cont.congr hF_eq

lemma fs_generatingCircle_inter {C : HandleSites} {p : ScaledDisk} (hp : p ∈ C.sites)
    {u v : unitCircle} (h : C.generatingCircle p .first u = C.generatingCircle p .second v) :
    u = 1 ∧ v = 1 := by
  have hmem1 : TorusFactor.first.coordinateCircle u ∈ torusChartSource :=
    puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u))
  have hmem2 : TorusFactor.second.coordinateCircle v ∈ torusChartSource :=
    puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v))
  have hteq : TorusFactor.first.coordinateCircle u = TorusFactor.second.coordinateCircle v :=
    (C.torusInclusion_eq hp hp hmem1 hmem2 h).2
  change (u, (1 : unitCircle)) = ((1 : unitCircle), v) at hteq
  exact ⟨congrArg Prod.fst hteq, (congrArg Prod.snd hteq).symm⟩

/-- Simultaneously prescribe a joint thickening `s` (up to constant `M ∈ {1, conj}`) on BOTH
generating circles `C.generatingCircle p .first` and `C.generatingCircle p .second`, fixing `a`
near any compact `R ⊆ C.sphereInclusion '' C.sphereChartSource ∪ C.axisCircles` disjoint from
`C.torusInclusion p '' torusChartSource`! -/
theorem fs_prescribe_wedge_germs (C : HandleSites) {p : ScaledDisk}
    {a s : C.ambientSurface × ℂ → complexTwoSpace} {f : C.ambientSurface → complexTwoSpace}
    {R : Set C.ambientSurface}
    (ha : ∀ v, ThickeningAt a f v)
    (hp : p ∈ C.sites)
    (hs₁ : ∀ u, ThickeningAt s f (C.generatingCircle p .first u))
    (hs₂ : ∀ v, ThickeningAt s f (C.generatingCircle p .second v))
    (hRk : IsCompact R)
    (hRsub : R ⊆ C.sphereInclusion '' C.sphereChartSource ∪ C.axisCircles)
    (hRdisj : Disjoint R (C.torusInclusion p '' torusChartSource)) :
    ∃ M ∈ ({1, Complex.conjCLE.toContinuousLinearMap} : Set (ℂ →L[ℝ] ℂ)),
      ∃ w : C.ambientSurface × ℂ → complexTwoSpace,
        (∀ v, ThickeningAt w f v) ∧
        (∀ v ∈ R, w =ᶠ[𝓝 (v, 0)] a) ∧
        (∀ u, w =ᶠ[𝓝 (C.generatingCircle p .first u, 0)] changeNormalFrame s (fun _ => M)) ∧
        (∀ v, w =ᶠ[𝓝 (C.generatingCircle p .second v, 0)] changeNormalFrame s (fun _ => M)) := by
  classical
  -- Step 1: Prescribe on `(p, .first)` up to constant `M ∈ {1, conj}`:
  obtain ⟨M, hM, w₁, hw₁, hw₁_R, hw₁_g1⟩ :=
    C.prescribe_up_to_frame_change ha hp .first hs₁ hRk hRsub hRdisj
  have hM_inv : M.IsInvertible := by
    rcases hM with rfl | hMc
    · exact iso_one ℂ
    · rw [mem_singleton_iff.mp hMc]; exact ContinuousLinearMap.isInvertible_equiv
  let s' : C.ambientSurface × ℂ → complexTwoSpace := changeNormalFrame s (fun _ => M)
  have hs'₂ : ∀ v, ThickeningAt s' f (C.generatingCircle p .second v) := fun v =>
    (hs₂ v).tilt (SmoothAt.const _ _) hM_inv
  have hbase_pt : C.generatingCircle p .second 1 = C.generatingCircle p .first 1 := rfl
  have hmatch_1 : s' =ᶠ[𝓝 (C.generatingCircle p .second 1, 0)] w₁ :=
    hbase_pt ▸ (hw₁_g1 1).symm
  have hft_1 : frameTransition s' w₁ (C.generatingCircle p .second 1) = 1 :=
    (frameTransition_congr_left hmatch_1 w₁).trans (hw₁ _).frameTransition_self
  have hdet_1 : detSign (frameTransition s' w₁ (C.generatingCircle p .second 1)) = 1 := by
    rw [hft_1, detSign_one]
  -- Step 2: Loop homotopy on `(p, .second)` normalized to fix `v = 1` identically:
  let g₁ := C.generatingCircle p .first
  let g₂ := C.generatingCircle p .second
  have hft_cont : Continuous (frameTransition s' w₁ ∘ g₂) :=
    continuous_iff_continuousAt.mpr fun v =>
      ((hs'₂ v).frameTransition_smoothAt (hw₁ _)).continuousAt.comp
        ((C.generatingCircle_embeddingOn hp .second).immersionAt _ trivial).smoothAt.continuousAt
  obtain ⟨j, hj_sm, hj_loc, hH2⟩ := planeRotation_loop hft_cont (fun v => (hs'₂ v).invert (hw₁ _))
    hdet_1 isOpen_quarterTurnArc quarterTurnArc_nonempty
  obtain ⟨u, hu_sm, hu_g2, hu_sph, hu_ax⟩ :=
    C.extend_circle_map_from_generator hp .second hj_sm hj_loc
  let U : C.ambientSurface → ℂ →L[ℝ] ℂ := planeRotation ∘ u
  have hR1_k : IsCompact (R ∪ range g₁) :=
    hRk.union (isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn hp .first).cont))
  have hW2_k : IsCompact (range g₂) :=
    isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn hp .second).cont)
  have hU_on_R1 : ∀ x ∈ R ∪ range g₁, U x = 1 := by
    rintro x (hxR | ⟨v, rfl⟩)
    · refine Eq.trans (congrArg planeRotation ?_) planeRotation_one
      rcases hRsub hxR with ⟨_, hs, rfl⟩ | hax
      · exact (hu_sph _ hs).eq_of_nhds
      · obtain ⟨q, hq, r, v, rfl⟩ := C.axisCircles_iff.mp hax
        have hpq : p ≠ q := fun heq => disjoint_left.mp hRdisj hxR
          (heq ▸ ⟨_, puncturedTorus_subset_chart (axes_subset_puncturedTorus
            (coordinateCircle_axes r v)), rfl⟩)
        exact (hu_ax q hq r (Or.inl hpq) v).eq_of_nhds
    · refine Eq.trans (congrArg planeRotation ?_) planeRotation_one
      exact (hu_ax p hp .first (Or.inr (by decide)) v).eq_of_nhds
  have hinter_eq : ∀ x ∈ (R ∪ range g₁) ∩ range g₂, x = g₂ 1 := by
    rintro x ⟨hx1, v, rfl⟩
    rcases hx1 with hxR | ⟨u₀, hu₀⟩
    · exact (disjoint_left.mp hRdisj hxR ⟨_, puncturedTorus_subset_chart
        (axes_subset_puncturedTorus (coordinateCircle_axes .second v)), rfl⟩).elim
    · have ⟨_, hv1⟩ := fs_generatingCircle_inter hp hu₀
      rw [hv1]
  -- Glue `w₁` on `(R ∪ range g₁) × {0}` and `s'` on `range g₂ × {0}`:
  obtain ⟨D, hD_R1, hD_W2⟩ := glue_germs (f := w₁) (g := s')
    (hR1_k.prod (isCompact_singleton (x := (0 : ℂ))))
    (hW2_k.prod (isCompact_singleton (x := (0 : ℂ))))
    (by
      rintro ⟨x, z⟩ ⟨⟨hx1, hz1⟩, ⟨hx2, _⟩⟩
      have hz0 : z = 0 := mem_singleton_iff.mp hz1
      subst hz0
      rw [hinter_eq x ⟨hx1, hx2⟩]
      exact hmatch_1.symm)
  have hA : ∀ x ∈ R ∪ range g₁, D =ᶠ[𝓝 (x, 0)] w₁ := fun x hx =>
    hD_R1.filter_mono (nhds_le_nhdsSet ⟨hx, rfl⟩)
  have hB : ∀ v, D =ᶠ[𝓝 (g₂ v, 0)] s' := fun v =>
    hD_W2.filter_mono (nhds_le_nhdsSet ⟨mem_range_self _, rfl⟩)
  have hD_thick : ∀ x ∈ (R ∪ range g₁) ∪ range g₂, ThickeningAt D f x := by
    rintro x (hx1 | ⟨v, rfl⟩)
    · exact (hw₁ x).congrNear (hA x hx1)
    · exact (hs'₂ v).congrNear (hB v)
  -- Normalize `hH2` on the left by `H₂(t, 1)⁻¹` so `H̃₂(t, 1) = 1` for all `t ∈ [0, 1]`:
  obtain ⟨H₂, hH2_cont, hH2_maps, hH2_0, hH2_1, _⟩ := hH2
  have hH2_inv_1 : ∀ t ∈ Icc (0 : ℝ) 1, (H₂ (t, 1)).IsInvertible := fun t ht =>
    hH2_maps ⟨ht, trivial⟩
  have hH2_1_at0 : H₂ (0, 1) = 1 := (hH2_0 (x := 1) trivial).trans hft_1
  have hH2_1_at1 : H₂ (1, 1) = 1 := by
    have h1 : H₂ (1, 1) = planeRotation (j 1) := hH2_1 (x := 1) trivial
    rw [h1, hj_loc.self_of_nhdsSet one_not_mem_quarterTurnArc, planeRotation_one]
  let H2n : ℝ × unitCircle → ℂ →L[ℝ] ℂ := fun q => (H₂ (q.1, 1)).inverse.comp (H₂ q)
  have hH2n_cont : ContinuousOn H2n (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hc1 : ContinuousOn (fun q : ℝ × unitCircle => H₂ (q.1, 1)) (Icc 0 1 ×ˢ univ) :=
      hH2_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun q hq => ⟨hq.1, trivial⟩)
    have hci : ContinuousOn (fun q : ℝ × unitCircle => (H₂ (q.1, 1)).inverse) (Icc 0 1 ×ˢ univ) :=
      fs_continuousOn_clm_inverse hc1 (fun q hq => hH2_inv_1 q.1 hq.1)
    exact ContinuousOn.clm_comp hci hH2_cont
  have hinv_one : (1 : ℂ →L[ℝ] ℂ).inverse = 1 :=
    ContinuousLinearMap.ext fun z => (iso_one ℂ).injective ((iso_one ℂ).self_apply_inverse z)
  have hinv_iso : ∀ {L : ℂ →L[ℝ] ℂ}, L.IsInvertible → L.inverse.IsInvertible := fun {L} hL => by
    obtain ⟨e, he⟩ := hL
    have hL' : L.IsInvertible := ⟨e, he⟩
    exact ⟨e.symm, ContinuousLinearMap.ext fun z => e.injective (by
      change e (e.symm z) = (e : ℂ →L[ℝ] ℂ) (L.inverse z)
      rw [e.apply_symm_apply, he, hL'.self_apply_inverse])⟩
  have pg₂ := C.generatingCircle_embeddingOn hp .second
  let inv₂ : C.ambientSurface → unitCircle := invFunOn g₂ univ
  have hinv₂_cont : ContinuousOn inv₂ (g₂ '' univ) :=
    (invFunOn_spec isCompact_univ pg₂.cont pg₂.injOn).1
  have hinv₂_eq : ∀ v, inv₂ (g₂ v) = v := fun v => pg₂.injOn.leftInvOn_invFunOn (mem_univ v)
  let H : ℝ × C.ambientSurface → ℂ →L[ℝ] ℂ := fun q =>
    if q.2 ∈ R ∪ range g₁ then 1 else H2n (q.1, inv₂ q.2)
  have hH_on_R1 : EqOn H (fun _ => 1) (Icc (0 : ℝ) 1 ×ˢ (R ∪ range g₁)) := fun q hq =>
    ite_eq_left hq.2
  have hH_on_W2 : EqOn H (fun q => H2n (q.1, inv₂ q.2)) (Icc (0 : ℝ) 1 ×ˢ range g₂) := by
    rintro ⟨t, x⟩ ⟨ht, hx2⟩
    by_cases hx1 : x ∈ R ∪ range g₁
    · rw [show H (t, x) = 1 from ite_eq_left hx1]
      have hx_eq : x = g₂ 1 := hinter_eq x ⟨hx1, hx2⟩
      dsimp only
      rw [hx_eq, hinv₂_eq 1]
      symm
      dsimp only [H2n]
      exact ContinuousLinearMap.ext fun z => (hH2_inv_1 t ht).inverse_apply_self z
    · exact ite_eq_right hx1
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ ((R ∪ range g₁) ∪ range g₂)) := by
    rw [prod_union]
    let S₁ := Icc (0 : ℝ) 1 ×ˢ (R ∪ range g₁)
    let S₂ := Icc (0 : ℝ) 1 ×ˢ range g₂
    have hcl1 : IsClosed S₁ := isClosed_Icc.prod hR1_k.isClosed
    have hcl2 : IsClosed S₂ := isClosed_Icc.prod hW2_k.isClosed
    have hc1 : ContinuousOn H S₁ := continuousOn_const.congr hH_on_R1
    have hc2 : ContinuousOn H S₂ :=
      (hH2n_cont.comp (continuousOn_fst.prodMk (hinv₂_cont.comp continuousOn_snd
        (fun q hq => by simpa only [image_univ] using hq.2)))
        (fun q hq => ⟨hq.1, trivial⟩)).congr hH_on_W2
    intro q _
    rw [ContinuousWithinAt, nhdsWithin_union, Filter.tendsto_sup]
    constructor
    · by_cases h1 : q ∈ S₁
      · exact hc1 q h1
      · have hbot : 𝓝[S₁] q = ⊥ :=
          Filter.inf_principal_eq_bot.mpr (hcl1.isOpen_compl.eventually_mem h1)
        rw [hbot]; exact tendsto_bot
    · by_cases h2 : q ∈ S₂
      · exact hc2 q h2
      · have hbot : 𝓝[S₂] q = ⊥ :=
          Filter.inf_principal_eq_bot.mpr (hcl2.isOpen_compl.eventually_mem h2)
        rw [hbot]; exact tendsto_bot
  have hhom : HomotopicOn U (frameTransition D w₁) ((R ∪ range g₁) ∪ range g₂)
      (isomorphismLocus ℂ ℂ) := by
    have hone_comp : ∀ A : ℂ →L[ℝ] ℂ, (1 : ℂ →L[ℝ] ℂ).comp A = A :=
      fun _ => ContinuousLinearMap.ext fun _ => rfl
    refine HomotopicOn.swap ⟨H, hH_cont, ?_, ?_, ?_, fun _ _ _ _ h => h.elim⟩
    · rintro ⟨t, x⟩ ⟨ht, hx1 | hx2⟩
      · rw [hH_on_R1 (x := (t, x)) ⟨ht, hx1⟩]; exact iso_one ℂ
      · rw [hH_on_W2 (x := (t, x)) ⟨ht, hx2⟩]
        exact (hinv_iso (hH2_inv_1 t ht)).comp (hH2_maps ⟨ht, trivial⟩)
    · rintro x (hx1 | ⟨v, rfl⟩)
      · change H (0, x) = _
        rw [hH_on_R1 (x := (0, x)) ⟨left_mem_Icc.mpr zero_le_one, hx1⟩]
        exact ((frameTransition_congr_left (hA x hx1) w₁).trans (hw₁ x).frameTransition_self).symm
      · change H (0, g₂ v) = _
        rw [hH_on_W2 (x := (0, g₂ v)) ⟨left_mem_Icc.mpr zero_le_one, mem_range_self v⟩]
        dsimp only [H2n]
        have hv0 : H₂ (0, v) = frameTransition s' w₁ (g₂ v) := hH2_0 (x := v) trivial
        rw [hinv₂_eq v, hH2_1_at0, hinv_one, hone_comp, hv0]
        exact (frameTransition_congr_left (hB v) w₁).symm
    · rintro x (hx1 | ⟨v, rfl⟩)
      · change H (1, x) = _
        rw [hH_on_R1 (x := (1, x)) ⟨right_mem_Icc.mpr zero_le_one, hx1⟩, hU_on_R1 x hx1]
      · change H (1, g₂ v) = _
        rw [hH_on_W2 (x := (1, g₂ v)) ⟨right_mem_Icc.mpr zero_le_one, mem_range_self v⟩]
        dsimp only [H2n]
        have hv1 : H₂ (1, v) = planeRotation (j v) := hH2_1 (x := v) trivial
        rw [hinv₂_eq v, hH2_1_at1, hinv_one, hone_comp, hv1]
        change planeRotation (j v) = planeRotation (u (g₂ v))
        rw [← congrFun hu_g2 v]; rfl
  obtain ⟨_, T, hQ⟩ := HomotopicOn.extend isCompact_univ (hR1_k.union hW2_k)
    (show ContinuousOn U univ from fun _ _ =>
      ((hu_sm _).thenComp (planeRotation_smoothAt _)).continuousAt.continuousWithinAt)
    isomorphismLocus_open (v := fun _ _ => planeRotation_invertible _) (fun _ _ => rfl) hhom
  obtain ⟨w, hw, hw_eq, _⟩ := thickeningAt_extend isCompact_univ (hR1_k.union hW2_k)
    (fun x _ => hw₁ x) hD_thick T.swap.cont T.swap.maps (hQ.mono inter_subset_right)
  refine ⟨M, hM, w, fun x => hw x trivial, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hw_eq x (Or.inl (Or.inl hx))).trans (hA x (Or.inl hx))).trans (hw₁_R x hx)
  · intro v
    exact ((hw_eq _ (Or.inl (Or.inr (mem_range_self v)))).trans
      (hA _ (Or.inr (mem_range_self v)))).trans (hw₁_g1 v)
  · intro v
    exact (hw_eq _ (Or.inr (mem_range_self v))).trans (hB v)

/-- Build a `.partiallyCapped` `TowerStage` simultaneously equipped with embedded framed `.second`
outlet disks `D_o` matching `st.surface.outgoingBoundary (⟨p, hp⟩, .second)` with untwisted
`outletRotation = 1`! -/
theorem fs_exists_towerStage_with_secondDisks
    {f : modelSphere → complexTwoSpace} {U : Set complexTwoSpace}
    {C : HandleSites} {g : C.ambientSurface → complexTwoSpace}
    {d₁ d₂ : ScaledDisk → ℂ → complexTwoSpace}
    (b : EmbeddedCaps f U g d₁)
    (hd₂_emb : ∀ p ∈ C.sites, EmbeddingOn (d₂ p) closedUnitDisk)
    (hd₂_disj : C.sites.PairwiseDisjoint (fun p => d₂ p '' closedUnitDisk))
    (hd₂_disj_d1 : ∀ p ∈ C.sites, ∀ q ∈ C.sites,
      Disjoint (d₂ p '' ball (0 : ℂ) 1) (d₁ q '' closedUnitDisk))
    (hd₂_inter_g : ∀ p ∈ C.sites, ∀ x, ∀ z ∈ ball (0 : ℂ) 1, g x ≠ d₂ p z)
    (hwedge : ∀ p ∈ C.sites, ∃ s : C.ambientSurface × ℂ → complexTwoSpace,
      (∀ u, ThickeningAt s g (C.generatingCircle p .first u)) ∧
      (∀ v, ThickeningAt s g (C.generatingCircle p .second v)) ∧
      (∀ᶠ z : ℂ in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .first (radialDirection z), ↑(1 - ‖z‖)) = d₁ p z) ∧
      (∀ᶠ z : ℂ in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .second (radialDirection z), ↑(-(1 - ‖z‖))) = d₂ p z) ∧
      (∀ M ∈ ({1, Complex.conjCLE.toContinuousLinearMap} : Set (ℂ →L[ℝ] ℂ)),
        ∃ w₂ : ambientSelfMap,
          (∀ z ∈ closedUnitDisk, ThickeningAt w₂ (d₂ p) z) ∧
          NullhomotopicIn (isomorphismLocus ℂ ℂ)
            (fun v : unitCircle =>
              frameTransition (changeNormalFrame s (fun _ => M) ∘ C.outletChart p .second 1) w₂ v.val)))
    {j : modelSphere × ℂ → complexTwoSpace}
    (hj : ∀ x ∈ complementaryDisk, ThickeningAt j f x)
    (hnull : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id)) :
    ∃ (st : TowerStage .partiallyCapped) (hC : st.surface.sites = C)
      (D_o : ScaledDisk → ambientSelfMap),
      SameBoundaryGerm st.surface.attachingBoundary.chart (j ∘ Prod.map splitSphere.stereographic id) ∧
      st.interiorSupport ⊆ U ∧
      (∀ p (hp : p ∈ C.sites),
        DiffeoOn (D_o p) (zeroSlice closedUnitDisk) ∧
        SameBoundaryGerm (D_o p)
          (st.surface.outgoingBoundary (⟨p, hC.symm ▸ hp⟩, .second)).chart ∧
        D_o p '' zeroSlice closedUnitDisk = d₂ p '' closedUnitDisk ∧
        D_o p '' zeroSlice (ball 0 1) = d₂ p '' ball 0 1 ∧
        Disjoint (D_o p '' zeroSlice (ball 0 1)) st.support) ∧
      C.sites.PairwiseDisjoint (fun p => D_o p '' zeroSlice closedUnitDisk) := by
  classical
  -- Step 1: Exterior thickening `k` matching `j` near `complementaryDisk`:
  obtain ⟨k, hk_thick, hk_ext⟩ := HandleSites.exterior_thickening b.surfaceEmbedding b.exterior_eq hj
  -- Step 2: Inductively prescribe wedge germs `(p, .first) ∪ (p, .second)` for all `p ∈ C.sites`:
  have hpres_sub : ∀ (A : Set ScaledDisk), A ⊆ C.sites → A.Finite →
      ∃ w : C.ambientSurface × ℂ → complexTwoSpace,
        (∀ x, ThickeningAt w g x) ∧
        SameBoundaryGerm (k ∘ C.thickenedBase) (w ∘ C.thickenedBase) ∧
        (∀ p ∈ A, HasFramedRim C p w (d₁ p)) ∧
        (∀ p ∈ A, ∃ D : ambientSelfMap,
          DiffeoOn D (zeroSlice closedUnitDisk) ∧
          SameBoundaryGerm D (w ∘ C.outletChart p .second 1) ∧
          (∀ z ∈ closedUnitDisk, D (z, 0) = d₂ p z)) := by
    intro A hA hAfin
    induction A, hAfin using Set.Finite.induction_on with
    | empty => exact ⟨k, hk_thick, SameBoundaryGerm.refl, by simp, by simp⟩
    | @insert p A hpA hAfin rec =>
      have hA' : A ⊆ C.sites := (subset_insert _ _).trans hA
      obtain ⟨w₀, hw₀, hgerm₀, hrim₁, hdisk₂⟩ := rec hA'
      have hp : p ∈ C.sites := hA (mem_insert _ _)
      let R : Set C.ambientSurface := C.boundary ∪
        ⋃ q ∈ A, (range (C.generatingCircle q .first) ∪ range (C.generatingCircle q .second))
      have hRk : IsCompact R :=
        C.isCompact_boundary.union (hAfin.isCompact_biUnion fun q hq =>
          (isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn (hA' hq) .first).cont)).union
          (isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn (hA' hq) .second).cont)))
      have hRsub : R ⊆ C.sphereInclusion '' C.sphereChartSource ∪ C.axisCircles :=
        union_subset
          (by rintro x ⟨z, hz, rfl⟩
              exact Or.inl (mem_image_of_mem _ (C.sphereChartSource_stereographic.mpr
                (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk hz)))))
          (iUnion₂_subset fun q hq => union_subset
            (by rintro _ ⟨u, rfl⟩; exact Or.inr (C.generatingCircle_axisCircles (hA' hq) .first u))
            (by rintro _ ⟨v, rfl⟩; exact Or.inr (C.generatingCircle_axisCircles (hA' hq) .second v)))
      have hRdisj : Disjoint R (C.torusInclusion p '' torusChartSource) := by
        refine disjoint_left.mpr ?_
        rintro x hxR ⟨z, hz, rfl⟩
        rcases hxR with hbnd | hax
        · exact C.torusInclusion_boundary hp hz hbnd
        · obtain ⟨q, hq, hmem⟩ := mem_iUnion₂.mp hax
          rcases hmem with ⟨u, he⟩ | ⟨v, he⟩
          · exact hpA ((C.torusInclusion_eq (hA' hq) hp
              (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u)))
              hz he).1 ▸ hq)
          · exact hpA ((C.torusInclusion_eq (hA' hq) hp
              (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v)))
              hz he).1 ▸ hq)
      obtain ⟨s, hs₁, hs₂, hsd₁, hsd₂, hnull₂⟩ := hwedge p hp
      obtain ⟨M, hM, w, hw, hw_R, hw_g1, hw_g2⟩ :=
        fs_prescribe_wedge_germs C hw₀ hp hs₁ hs₂ hRk hRsub hRdisj
      have hM_real : ∀ r : ℝ, M (r : ℂ) = (r : ℂ) := fun r => by
        rcases hM with rfl | hMc
        · rfl
        · rw [mem_singleton_iff.mp hMc]; exact Complex.conj_ofReal r
      refine ⟨w, hw, hgerm₀.trans ?_, ?_, ?_⟩
      · apply eventually_nhdsSet_iff_forall.mpr
        rintro _ ⟨v, rfl⟩
        have hn := C.thickenedBase_diffeoOn.smoothAt _
          (show circleInPlane v ∈ _ from ⟨C.unitCircle_subset_puncturedDisk v.property, rfl⟩)
        exact (hw_R _ (Or.inl (mem_image_of_mem _ v.property))).symm.comp_tendsto hn.continuousAt
      · rintro q (rfl | hqA)
        · intro x hx
          let E := C.outletChart q .first 1
          have hn := (C.outletChart_diffeoOn .first hp (a := (1 : unitCircle → unitCircle))
            (fun _ => SmoothAt.const _ _)).localDiffeoAt (x, 0)
            (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp hx, rfl⟩)
          have hr : E (x, 0) = (C.generatingCircle q .first (radialDirection x), 0) := by
            simp [E, HandleSites.outletChart_base, mem_unitCircleSet.mp hx]
          refine ⟨hn.join (show LocalDiffeoAt w (E (x, 0)) from hr.symm ▸ (hw _).localDiffeoAt), ?_⟩
          filter_upwards [((SmoothAt.id x |>.mk (SmoothAt.const _ (0 : ℂ))).thenComp
              hn.smoothAt).continuousAt.eventually (hr.symm ▸ hw_g1 (radialDirection x)),
            hsd₁.filter_mono (nhds_le_nhdsSet hx)] with z hz hdz
          refine hz.trans ?_
          change s ((E (z, 0)).1, M (E (z, 0)).2) = d₁ q z
          dsimp only [E]; rw [HandleSites.outletChart_base, TorusFactor.signedDistance, id_eq, hM_real]
          exact hdz
        · exact (hrim₁ q hqA).congrNear (hA' hqA) fun u =>
            (hw_R _ (Or.inr (mem_iUnion₂.mpr ⟨q, hqA, Or.inl (mem_range_self u)⟩))).symm
      · rintro q (rfl | hqA)
        · -- Build embedded framed `.second` outlet disk `D` with ZERO twist (`a = 1`) via `thickeningAt_handle`!
          obtain ⟨w₂, hw₂, A, hA_iso, hH_loop⟩ := hnull₂ M hM
          let g_out := w ∘ C.outletChart q .second 1
          have hg_thick : ∀ x ∈ unitCircleSet, ThickeningAt g_out (d₂ q) x := fun x hx => by
            let E := C.outletChart q .second 1
            have hn := (C.outletChart_diffeoOn .second hp (a := (1 : unitCircle → unitCircle))
              (fun _ => SmoothAt.const _ _)).localDiffeoAt (x, 0)
              (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp hx, rfl⟩)
            have hr : E (x, 0) = (C.generatingCircle q .second (radialDirection x), 0) := by
              simp [E, HandleSites.outletChart_base, mem_unitCircleSet.mp hx]
            refine ⟨hn.join (show LocalDiffeoAt w (E (x, 0)) from hr.symm ▸ (hw _).localDiffeoAt), ?_⟩
            filter_upwards [((SmoothAt.id x |>.mk (SmoothAt.const _ (0 : ℂ))).thenComp
                hn.smoothAt).continuousAt.eventually (hr.symm ▸ hw_g2 (radialDirection x)),
              hsd₂.filter_mono (nhds_le_nhdsSet hx)] with z hz hdz
            refine hz.trans ?_
            change s ((E (z, 0)).1, M (E (z, 0)).2) = d₂ q z
            dsimp only [E]; rw [HandleSites.outletChart_base, TorusFactor.signedDistance, hM_real]
            exact hdz
          have hg_germ_s : SameBoundaryGerm g_out
              (changeNormalFrame s (fun _ => M) ∘ C.outletChart q .second 1) :=
            C.relative_outlet_framing (⟨q, hp⟩, .second) (a := 1) (fun _ => SmoothAt.const _ _) hw_g2
          let arg : ContinuousOn (radialDirection : ℂ → unitCircle) (unitCircleSet ∩ closedUnitDisk) :=
            fun x hx => (SmoothAt.radialDirection_smoothAt
              (unitSphere.ne (⟨x, hx.1⟩ : unitCircle))).continuousAt.continuousWithinAt
          have hhom_u : HomotopicOn (fun _ => A) (frameTransition g_out w₂)
              (unitCircleSet ∩ closedUnitDisk) (isomorphismLocus ℂ ℂ) := by
            refine (hH_loop.swap.front arg (mapsTo_univ _ _)).congrNear (fun _ _ => rfl) ?_
            intro x hx
            have hrv : (radialDirection x).val = x := by
              have h := scale_radialDirection x
              rwa [mem_unitCircleSet.mp hx.1, one_smul] at h
            dsimp only [Function.comp_apply]
            rw [hrv]
            exact frameTransition_congr_left
              (hg_germ_s.filter_mono (nhds_le_nhdsSet (attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp hx.1, rfl⟩)))
              w₂
          obtain ⟨D, hD_thick, hD_eq, _⟩ :=
            thickeningAt_handle isCompact_closedUnitDisk hw₂ isCompact_unitCircleSet hg_thick
              (mem_isomorphismLocus.mp hA_iso) hhom_u
          refine ⟨D, thickeningAt_diffeoOn hD_thick (hd₂_emb q hp).injOn,
            eventually_nhdsSet_iff_forall.mpr (by rintro _ ⟨v, rfl⟩; exact hD_eq v.val v.prop),
            fun z hz => (hD_thick z hz).apply_zero⟩
        · obtain ⟨D, hD_dif, hD_germ, hD_zero⟩ := hdisk₂ q hqA
          have hrel := C.relative_outlet_framing (⟨q, hA' hqA⟩, .second) (a := 1)
            (fun _ => SmoothAt.const _ _) fun v =>
              (hw_R _ (Or.inr (mem_iUnion₂.mpr ⟨q, hqA, Or.inr (mem_range_self v)⟩))).symm
          exact ⟨D, hD_dif, hD_germ.trans hrel, hD_zero⟩
  obtain ⟨w, hw_thick, hgerm_kw, hrim₁, hdisk₂⟩ := hpres_sub C.sites Subset.rfl C.finite
  have hgerm_jk : SameBoundaryGerm (j ∘ Prod.map splitSphere.stereographic id) (k ∘ C.thickenedBase) := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    exact (hk_ext _ (stereographic_mapsTo_complementaryDisk x.property)).symm.comp_tendsto
      ((splitSphere.smoothAt_stereographic x.val).split (SmoothAt.id 0)).continuousAt
  have hgerm_jw := hgerm_jk.trans hgerm_kw
  -- Step 3: Choose `.first` twisted framed caps via `exists_framed_disk`, and keep `.second` untwisted (`a = 1`)!
  have hw_diffeo : DiffeoOn w C.zeroSection :=
    thickeningAt_diffeoOn (K := C.surface) (fun x _ => hw_thick x)
      ((b.surfaceEmbedding.mono (subset_univ _)).injOn)
  have hex_out : ∀ (p : ScaledDisk) (r : TorusFactor),
      ∃ a : unitCircle → unitCircle, (∀ x, SmoothAt a x) ∧ (IsFreeFactor .partiallyCapped r → a = 1) ∧
        ∃ t : FramedSurface, p ∈ C.sites → HasNullFrameLoop (w ∘ C.outletChart p r a) ∧
          (r = .first → t.sites.sites = ∅ ∧
            SameBoundaryGerm t.attachingBoundary.chart (w ∘ C.outletChart p r a) ∧
            t.image = d₁ p '' closedUnitDisk) := by
    intro p r
    by_cases hp : p ∈ C.sites
    · cases r with
      | first =>
        obtain ⟨a, ha_sm, ha_null, t, ht_emp, ht_germ, ht_img⟩ :=
          exists_framed_disk (b.capEmbeddings p hp) (hrim₁ p hp)
        have hcomp : (w ∘ C.outletChart p .first 1) ∘ rotateNormal a = w ∘ C.outletChart p .first a := by
          simp [HandleSites.outletChart, Function.comp_assoc]
        rw [hcomp] at ha_null ht_germ
        exact ⟨a, ha_sm, fun h => by simp [IsFreeFactor] at h, t,
          fun _ => ⟨ha_null, fun _ => ⟨ht_emp, ht_germ, ht_img⟩⟩⟩
      | second =>
        obtain ⟨D, hD_dif, hD_germ, _⟩ := hdisk₂ p hp
        have hfd : FramedDisk D univ := ⟨hD_dif.localDiffeoAt, by simp⟩
        exact ⟨1, fun _ => SmoothAt.const _ _, fun _ => rfl, Classical.ofNonempty,
          fun _ => ⟨hfd.nullFrameLoop.congrNear hD_germ, fun h => by cases h⟩⟩
    · exact ⟨1, fun _ => SmoothAt.const _ _, fun _ => rfl, Classical.ofNonempty, fun h => (hp h).elim⟩
  choose yarn sky one ca art using hex_out
  let surf : FramedSurface :=
    ⟨C, w, hw_diffeo, hnull.congrNear hgerm_jw, yarn, fun p _ => sky p,
     fun p hp r => (art p r hp).1⟩
  have hbase : ∀ x, x ∈ surf.sites.surface → surf.parametrization x = g x := fun x _ =>
    (hw_thick x).apply_zero
  have hpp : ∀ {p} (hp : p ∈ C.sites),
      (ca p .first).sites.sites = ∅ ∧
      SameBoundaryGerm (ca p .first).attachingBoundary.chart
        (surf.outgoingBoundary (⟨p, hp⟩, .first)).chart ∧
      (ca p .first).image = d₁ p '' closedUnitDisk := fun hp => (art _ .first hp).2 rfl
  have hkk : ∀ {p} (hp : p ∈ C.sites), (ca p .first).interiorImage ⊆ d₁ p '' closedUnitDisk :=
    fun hp _ hm => (hpp hp).2.2 ▸ hm.1
  let st : TowerStage .partiallyCapped :=
    { surface := surf
      freeFactorUntwisted := fun i hi => one i.1 i.2 hi
      cap := fun p => ca p .first
      capsHaveNoSites := fun _ _ hp => (hpp hp).1
      boundaryMatches := fun _ p => (hpp p.2).2.1
      disjointCaps := fun _ _ hp _ hq hne => (b.disjointCaps hp hq hne).mono (hkk hp) (hkk hq)
      disjointFromSurface := fun _ p hp => by
        refine disjoint_left.mpr ?_
        rintro q ⟨x, hx, rfl⟩ hm
        obtain ⟨z, hz, hc⟩ := hkk hp hm
        obtain ⟨u₀, rfl, rfl⟩ := b.intersections p hp x z hz ((hbase x hx).symm.trans hc.symm)
        apply hm.2
        rw [SameBoundaryGerm.framedCircle_image_eq (hpp hp).2.1, FramedCircle.image_eq_range_circle,
          surf.circle_outgoingBoundary]
        exact mem_range_self u₀ }
  let D_o : ScaledDisk → ambientSelfMap := fun p =>
    if hp : p ∈ C.sites then (hdisk₂ p hp).choose else id
  have hD_spec : ∀ p (hp : p ∈ C.sites),
      DiffeoOn (D_o p) (zeroSlice closedUnitDisk) ∧
      SameBoundaryGerm (D_o p) (w ∘ C.outletChart p .second 1) ∧
      (∀ z ∈ closedUnitDisk, D_o p (z, 0) = d₂ p z) := fun p hp => by
    dsimp only [D_o]; rw [dite_eq_left hp]; exact (hdisk₂ p hp).choose_spec
  have hD_img_cl : ∀ p (hp : p ∈ C.sites),
      D_o p '' zeroSlice closedUnitDisk = d₂ p '' closedUnitDisk := fun p hp => by
    ext y; constructor
    · rintro ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
      have hv0 : v = 0 := mem_singleton_iff.mp hv; subst hv0
      exact ⟨z, hz, ((hD_spec p hp).2.2 z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, (hD_spec p hp).2.2 z hz⟩
  have hD_img_op : ∀ p (hp : p ∈ C.sites),
      D_o p '' zeroSlice (ball 0 1) = d₂ p '' ball 0 1 := fun p hp => by
    ext y; constructor
    · rintro ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
      have hv0 : v = 0 := mem_singleton_iff.mp hv; subst hv0
      exact ⟨z, hz, ((hD_spec p hp).2.2 z (ball_subset_closedBall hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, (hD_spec p hp).2.2 z (ball_subset_closedBall hz)⟩
  refine ⟨st, rfl, D_o, hgerm_jw.symm, ?_, ?_, ?_⟩
  · rintro q (H | ⟨_, p, hp, hm⟩)
    · change q ∈ surf.interiorImage at H
      rw [surf.interiorImage_eq_image] at H
      obtain ⟨x, hx, rfl⟩ := H
      rw [hbase x hx.1]
      exact b.interiorSubset hx
    · exact image_subset_iff.mpr (b.caps_mapTo p hp) (hkk hp hm)
  · intro p hp
    have hrot1 : yarn p .second = 1 := one p .second (Or.inr rfl)
    refine ⟨(hD_spec p hp).1, ?_, hD_img_cl p hp, hD_img_op p hp, ?_⟩
    · change SameBoundaryGerm (D_o p) (w ∘ C.outletChart p .second (yarn p .second))
      rw [hrot1]; exact (hD_spec p hp).2.1
    · rw [hD_img_op p hp, disjoint_left]
      rintro y ⟨z, hz, rfl⟩ hsupp
      rcases hsupp with hsurf | hcap
      · obtain ⟨x, hx, heq⟩ := hsurf
        exact hd₂_inter_g p hp x z hz ((hbase x hx).symm.trans heq)
      · obtain ⟨_, q, hq, hm⟩ := hcap
        exact disjoint_left.mp (hd₂_disj_d1 p hp q hq) ⟨z, hz, rfl⟩ (hkk hq hm)
  · intro p hp q hq hne
    change Disjoint (D_o p '' zeroSlice closedUnitDisk) (D_o q '' zeroSlice closedUnitDisk)
    rw [hD_img_cl p hp, hD_img_cl q hq]
    exact hd₂_disj hp hq hne

end WedgePrescription

/-! ## Section 2 — Two-Sided Smooth Polar Collar Blending via 1D MVT -/

section CollarBlend

/-- Elementary `LocalDiffeoAt` for a `2×2` smooth map `F : ℝ × ℝ → ℝ × ℝ` with nonzero Jacobian. -/
lemma fs_localDiffeoAt_prod_real {F : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hsm : SmoothAt F p₀)
    {a b c d : ℝ}
    (h1s : HasDerivAt (fun s => (F (s, p₀.2)).1) a p₀.1)
    (h1r : HasDerivAt (fun r => (F (p₀.1, r)).1) b p₀.2)
    (h2s : HasDerivAt (fun s => (F (s, p₀.2)).2) c p₀.1)
    (h2r : HasDerivAt (fun r => (F (p₀.1, r)).2) d p₀.2)
    (hdet : a * d - b * c ≠ 0) :
    LocalDiffeoAt F p₀ := by
  have hdiff : DifferentiableAt ℝ F p₀ := hsm.contDiffAt.differentiableAt (by simp)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderiv ℝ F p₀
  have hL10 : L (1, 0) = (a, c) := by
    have hi : HasDerivAt (fun s : ℝ => (s, p₀.2)) (1, 0) p₀.1 :=
      (hasDerivAt_id p₀.1).prodMk (hasDerivAt_const p₀.1 p₀.2)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt p₀.1 hi
    exact hcomp.unique (h1s.prodMk h2s)
  have hL01 : L (0, 1) = (b, d) := by
    have hi : HasDerivAt (fun r : ℝ => (p₀.1, r)) (0, 1) p₀.2 :=
      (hasDerivAt_const p₀.2 p₀.1).prodMk (hasDerivAt_id p₀.2)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt p₀.2 hi
    exact hcomp.unique (h1r.prodMk h2r)
  have hL_val : ∀ q : ℝ × ℝ, L q = (a * q.1 + b * q.2, c * q.1 + d * q.2) := fun q => by
    have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_smul, hL10, hL01]
    ext <;> simp [smul_eq_mul, mul_comm]
  let Δ := a * d - b * c
  let Linv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((d / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-b / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-c / Δ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a / Δ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearMap := L.toLinearMap
      invFun := Linv
      left_inv := fun q => by
        change Linv (L q) = q
        rw [hL_val q]
        ext <;> simp only [Linv, ContinuousLinearMap.prod_apply, add_apply,
          smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        · calc d / Δ * (a * q.1 + b * q.2) + -b / Δ * (c * q.1 + d * q.2)
              = (Δ / Δ) * q.1 := by dsimp only [Δ]; ring
            _ = q.1 := by rw [div_self hdet, one_mul]
        · calc -c / Δ * (a * q.1 + b * q.2) + a / Δ * (c * q.1 + d * q.2)
              = (Δ / Δ) * q.2 := by dsimp only [Δ]; ring
            _ = q.2 := by rw [div_self hdet, one_mul]
      right_inv := fun q => by
        change L (Linv q) = q
        rw [hL_val (Linv q)]
        ext <;> simp only [Linv, ContinuousLinearMap.prod_apply, add_apply,
          smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        · calc a * (d / Δ * q.1 + -b / Δ * q.2) + b * (-c / Δ * q.1 + a / Δ * q.2)
              = (Δ / Δ) * q.1 := by dsimp only [Δ]; ring
            _ = q.1 := by rw [div_self hdet, one_mul]
        · calc c * (d / Δ * q.1 + -b / Δ * q.2) + d * (-c / Δ * q.1 + a / Δ * q.2)
              = (Δ / Δ) * q.2 := by dsimp only [Δ]; ring
            _ = q.2 := by rw [div_self hdet, one_mul]
      continuous_toFun := L.continuous
      continuous_invFun := Linv.continuous }
  exact LocalDiffeoAt.of_local_inverse ⟨smoothAt_iff.mp hsm, e, hdiff.hasFDerivAt⟩

/-- Helper: 1D Lipschitz bound from uniform derivative bound on a closed interval via MVT. -/
private lemma fs_mvt_abs_le {f : ℝ → ℝ} {a b K : ℝ} (_hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hK : ∀ x ∈ Icc a b, |deriv f x| ≤ K)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ K * |x - y| := by
  have h1 : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u < v → |f v - f u| ≤ K * (v - u) := by
    intro u v hu hv huv
    have hcont : ContinuousOn f (Icc u v) := fun t ht =>
      (hd t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo u v, HasDerivAt f (deriv f t) t := fun t ht =>
      (hd t ⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) huv hcont hdiff
    have hsub : f v - f u = deriv f c * (v - u) := by
      have hne : (v - u) ≠ 0 := (sub_pos.mpr huv).ne'
      rw [hslope, div_mul_cancel₀ _ hne]
    rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr huv)]
    exact mul_le_mul_of_nonneg_right (hK c ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩) (sub_pos.mpr huv).le
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_pos (sub_pos.mpr hlt)]
    exact h1 x y hx hy hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact h1 y x hy hx hgt

/-- Helper: 1D lower slope bound from uniform positive lower derivative bound on `[a, b]` via MVT. -/
private lemma fs_mvt_abs_ge {f : ℝ → ℝ} {a b c₀ : ℝ}
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hc : ∀ x ∈ Icc a b, c₀ ≤ deriv f x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    c₀ * |x - y| ≤ |f x - f y| := by
  have h1 : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u < v → c₀ * (v - u) ≤ f v - f u := by
    intro u v hu hv huv
    have hcont : ContinuousOn f (Icc u v) := fun t ht =>
      (hd t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo u v, HasDerivAt f (deriv f t) t := fun t ht =>
      (hd t ⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩).hasDerivAt
    obtain ⟨c, hcm, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) huv hcont hdiff
    have hsub : f v - f u = deriv f c * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
    rw [hsub]
    exact mul_le_mul_of_nonneg_right (hc c ⟨hu.1.trans hcm.1.le, hcm.2.le.trans hv.2⟩) (sub_pos.mpr huv).le
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_pos (sub_pos.mpr hlt)]
    exact (h1 x y hx hy hlt).trans (le_abs_self _)
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact (h1 y x hy hx hgt).trans (le_abs_self _)

set_option maxHeartbeats 0 in
/-- **Two-Sided Smooth Polar Collar Blending (`fs_exists_collarBlended_starDisk`)**:
Given a star-shaped closed curve `γ : unitCircle → ℂ` and a smooth local collar `h_cyl : ℝ × ℝ → ℂ`
matching `γ ∘ circleParam` along `[-s_out, s_out] × {1}` (`0 < s_in < s_out < 1/4`) with strictly
positive outward cross product `det(∂_ρ h_cyl(s, 1), ∂_s γ(s)) > 0`, produces `d : ℂ → ℂ` and
`ε > 0` such that:
1. `DiffeoOn d closedUnitDisk`,
2. `∀ v : unitCircle, d v.val = γ v`,
3. `∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d z = c • γ v`,
4. **Two-sided collar agreement**: for ALL `s, ρ : ℝ` with `|s| < s_in` and `|ρ - 1| < ε`,
   `d (ρ • (circleParam s).val) = h_cyl (s, ρ)`! -/
theorem fs_exists_collarBlended_starDisk
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hγ_rad : ∀ v, r₀ < ‖γ v‖)
    (hγ_star : ∀ s : ℝ, 0 < fsCurveWindingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀)
    {s_in s_out : ℝ} (hsin : 0 < s_in) (hsio : s_in < s_out) (hsout : s_out < 1 / 4)
    (h_cyl : ℝ × ℝ → ℂ) (hh_sm : ∀ p : ℝ × ℝ, |p.1| ≤ s_out → p.2 = 1 → SmoothAt h_cyl p)
    (hh_bdy : ∀ s : ℝ, |s| ≤ s_out → h_cyl (s, 1) = γ (circleParam s))
    (hh_out : ∀ s : ℝ, |s| ≤ s_out →
      0 < deriv (fun ρ => (h_cyl (s, ρ)).re) 1 * deriv (fun u => (γ (circleParam u)).im) s -
          deriv (fun ρ => (h_cyl (s, ρ)).im) 1 * deriv (fun u => (γ (circleParam u)).re) s) :
    ∃ (d : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ ε < 1 / 4 ∧
      DiffeoOn d closedUnitDisk ∧
      (∀ v : unitCircle, d v.val = γ v) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d z = c • γ v) ∧
      (∀ s ρ : ℝ, |s| ≤ s_in → |ρ - 1| ≤ ε → d (ρ • (circleParam s).val) = h_cyl (s, ρ)) := by
  have hγ_ne : ∀ v, γ v ≠ 0 := fun v h => by have := hγ_rad v; rw [h, norm_zero] at this; linarith
  have hθ_dif := fsStarCurve_radialDirection_diffeo γ hγ_sm hγ_ne hγ_star v₀ hv₀ huniq
  let θ_inv : unitCircle → unitCircle := Function.invFun (fun v => radialDirection (γ v))
  have hθ_left : Function.LeftInverse θ_inv (fun v => radialDirection (γ v)) :=
    Function.leftInverse_invFun hθ_dif.bijective.1
  have hθ_right : Function.RightInverse θ_inv (fun v => radialDirection (γ v)) :=
    Function.rightInverse_invFun hθ_dif.bijective.2
  have hθ_inv_sm : ∀ w, SmoothAt θ_inv w := fun w => by
    obtain ⟨v, rfl⟩ := hθ_dif.bijective.2 w
    obtain ⟨g, hg⟩ := (hθ_dif.localDiffeoAt v).inverseGerms
    exact hg.flip.smoothAt.congrOfEqOnNhd (hg.rightInverseNear.mono fun y hy => by
      have hy' : radialDirection (γ (g y)) = y := hy
      calc θ_inv y = θ_inv (radialDirection (γ (g y))) := by rw [hy']
        _ = g y := hθ_left (g y))
  -- Define polar pullback `S(s, ρ)` and `Q(s, ρ)` near `K₀ := Icc (-s_out) s_out ×ˢ {1}`:
  let S : ℝ × ℝ → ℝ := fun p => argumentLift (-1 / 2) (θ_inv (radialDirection (h_cyl p)))
  let Q : ℝ × ℝ → ℝ := fun p => ‖h_cyl p‖ / ‖γ (circleParam (S p))‖
  have hS_bdy : ∀ s, |s| ≤ s_out → S (s, 1) = s := fun s hs => by
    dsimp only [S]; rw [hh_bdy s hs, hθ_left]
    rcases abs_le.mp hs with ⟨h1, h2⟩
    exact argumentLift_circleParam ⟨by linarith, by linarith⟩
  have hQ_bdy : ∀ s, |s| ≤ s_out → Q (s, 1) = 1 := fun s hs => by
    dsimp only [Q]; rw [hh_bdy s hs, hS_bdy s hs, div_self (norm_ne_zero_iff.mpr (hγ_ne _))]
  have hSQ_rec : ∀ p, h_cyl p ≠ 0 → Q p • γ (circleParam (S p)) = h_cyl p := fun p hp => by
    dsimp only [Q, S]
    rw [circleParam_argumentLift]
    have hdir : radialDirection (γ (θ_inv (radialDirection (h_cyl p)))) = radialDirection (h_cyl p) :=
      hθ_right _
    have hsc := scale_radialDirection (γ (θ_inv (radialDirection (h_cyl p))))
    rw [hdir] at hsc
    have hne : ‖γ (θ_inv (radialDirection (h_cyl p)))‖ ≠ 0 := norm_ne_zero_iff.mpr (hγ_ne _)
    calc (‖h_cyl p‖ / ‖γ (θ_inv (radialDirection (h_cyl p)))‖) • γ (θ_inv (radialDirection (h_cyl p)))
        = (‖h_cyl p‖ / ‖γ (θ_inv (radialDirection (h_cyl p)))‖) •
            (‖γ (θ_inv (radialDirection (h_cyl p)))‖ • (radialDirection (h_cyl p)).val) :=
          congrArg _ hsc.symm
      _ = (‖h_cyl p‖ / ‖γ (θ_inv (radialDirection (h_cyl p)))‖ *
            ‖γ (θ_inv (radialDirection (h_cyl p)))‖) • (radialDirection (h_cyl p)).val :=
          smul_smul _ _ _
      _ = ‖h_cyl p‖ • (radialDirection (h_cyl p)).val := by rw [div_mul_cancel₀ _ hne]
      _ = h_cyl p := scale_radialDirection _
  have hK0_sm : ∀ s ∈ Icc (-s_out) s_out,
      SmoothAt h_cyl (s, 1) ∧ h_cyl (s, 1) ≠ 0 ∧
      θ_inv (radialDirection (h_cyl (s, 1))) ≠ circleParam (-1 / 2) := fun s hs => by
    have habs : |s| ≤ s_out := abs_le.mpr hs
    refine ⟨hh_sm (s, 1) habs rfl, by rw [hh_bdy s habs]; exact hγ_ne _, ?_⟩
    rw [hh_bdy s habs, hθ_left]
    intro heq
    have := (circleParam_eq_of_close (by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hsout])).mp heq
    linarith [hs.1, hsout]
  have hSQ_sm_at : ∀ p : ℝ × ℝ, SmoothAt h_cyl p → h_cyl p ≠ 0 →
      θ_inv (radialDirection (h_cyl p)) ≠ circleParam (-1 / 2) →
      SmoothAt S p ∧ SmoothAt Q p := fun p hp_sm hp_ne hp_av => by
    have hS : SmoothAt S p :=
      (hp_sm.thenComp ((SmoothAt.radialDirection_smoothAt hp_ne).thenComp
        ((hθ_inv_sm _).thenComp (localDiffeoAt_argumentLift hp_av).smoothAt)))
    have hnorm_sm : ∀ {f : ℝ × ℝ → ℂ}, SmoothAt f p → f p ≠ 0 → SmoothAt (fun q => ‖f q‖) p :=
      fun {f} hf hne => by
        have hns : 0 < (f p).re ^ 2 + (f p).im ^ 2 := by
          simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hne
        have hsq : SmoothAt (fun q => (f q).re ^ 2 + (f q).im ^ 2) p := by
          have h1 : SmoothAt (fun q => (f q).re) p := hf.thenComp (SmoothAt.of_contDiff Complex.reCLM.contDiff)
          have h2 : SmoothAt (fun q => (f q).im) p := hf.thenComp (SmoothAt.of_contDiff Complex.imCLM.contDiff)
          exact ((h1.mul h1).add (h2.mul h2)).congrOfEqOnNhd (Eventually.of_forall fun q => by ring)
        have hsqrt_sm : SmoothAt Real.sqrt ((f p).re ^ 2 + (f p).im ^ 2) :=
          smoothAt_iff.mpr (Filter.eventually_of_mem (Ioi_mem_nhds hns)
            fun x hx => Real.contDiffAt_sqrt (Set.mem_Ioi.mp hx).ne')
        exact (hsq.thenComp hsqrt_sm).congrOfEqOnNhd (Eventually.of_forall fun q => by
          dsimp only [Function.comp_apply]
          rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf)
    exact ⟨hS, (hnorm_sm hp_sm hp_ne).div
      (hnorm_sm (hS.thenComp ((smoothAt_circleParam _).thenComp (hγ_sm _))) (hγ_ne _))
      (norm_ne_zero_iff.mpr (hγ_ne _))⟩
  -- Find uniform strip `η₁ > 0` where `h_cyl`, `S`, `Q` are smooth on `[-s_out, s_out] × [1 - η₁, 1 + η₁]`:
  have hopen_good : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Icc (-s_out) s_out ×ˢ ({1} : Set ℝ) ⊆ U ∧
      ∀ p ∈ U, SmoothAt h_cyl p ∧ h_cyl p ≠ 0 ∧ SmoothAt S p ∧ SmoothAt Q p := by
    let U : Set (ℝ × ℝ) := {p | SmoothAt h_cyl p ∧ h_cyl p ≠ 0 ∧
      θ_inv (radialDirection (h_cyl p)) ≠ circleParam (-1 / 2)}
    have hUo : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      rintro p ⟨h1, h2, h3⟩
      have hcont_t : ContinuousAt (fun q => θ_inv (radialDirection (h_cyl q))) p :=
        (h1.thenComp ((SmoothAt.radialDirection_smoothAt h2).thenComp (hθ_inv_sm _))).continuousAt
      filter_upwards [h1.eventually, h1.continuousAt.eventually_ne h2, hcont_t.eventually_ne h3]
        with q hq1 hq2 hq3
      exact ⟨hq1, hq2, hq3⟩
    exact ⟨U, hUo, by
        rintro ⟨s, ρ⟩ ⟨hs, hρ⟩
        have hρ1 : ρ = 1 := mem_singleton_iff.mp hρ; subst hρ1
        exact hK0_sm s hs,
      fun p hp => ⟨hp.1, hp.2.1, hSQ_sm_at p hp.1 hp.2.1 hp.2.2⟩⟩
  obtain ⟨U_g, hUg_open, hK0_sub, hUg_prop⟩ := hopen_good
  -- Compact box inside `U_g`:
  have hex_η1 : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ < 1 / 4 ∧
      Icc (-s_out) s_out ×ˢ Icc (1 - η₁) (1 + η₁) ⊆ U_g := by
    obtain ⟨η, hη0, hηsub⟩ := ((isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
      hUg_open hK0_sub)
    refine ⟨min (η / 2) (1 / 8), lt_min (half_pos hη0) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun p hp => hηsub ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨(p.1, 1), ⟨hp.1, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simp [hη0], by
      rw [Real.dist_eq, abs_lt]
      have hle := min_le_left (η / 2) (1 / 8)
      constructor <;> linarith [hp.2.1, hp.2.2, hη0]⟩
  obtain ⟨η₁, hη1_pos, hη1_lt, hbox1_sub⟩ := hex_η1
  -- Compute exact `∂_ρ Q(s, 1) = det(∂_ρ h_cyl(s, 1), ∂_s γ(s)) / fsCurveWindingDeriv γ s > 0`:
  have hdQ_pos : ∀ s ∈ Icc (-s_out) s_out, 0 < deriv (fun ρ => Q (s, ρ)) 1 := fun s hs => by
    have habs : |s| ≤ s_out := abs_le.mpr hs
    have hp := hUg_prop (s, 1) (hK0_sub ⟨hs, rfl⟩)
    have hq_d : HasDerivAt (fun ρ => Q (s, ρ)) (deriv (fun ρ => Q (s, ρ)) 1) 1 :=
      ((SmoothAt.const 1 s |>.mk (SmoothAt.id 1)).thenComp hp.2.2.2).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
    have hs_d : HasDerivAt (fun ρ => S (s, ρ)) (deriv (fun ρ => S (s, ρ)) 1) 1 :=
      ((SmoothAt.const 1 s |>.mk (SmoothAt.id 1)).thenComp hp.2.2.1).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
    have hγ_cd : ContDiffAt ℝ ∞ (fun u => γ (circleParam u)) s :=
      ((smoothAt_circleParam s).thenComp (hγ_sm _)).contDiffAt
    have hγr_d : HasDerivAt (fun u => (γ (circleParam u)).re) (deriv (fun u => (γ (circleParam u)).re) s) s :=
      (Complex.reCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp) |>.hasDerivAt
    have hγi_d : HasDerivAt (fun u => (γ (circleParam u)).im) (deriv (fun u => (γ (circleParam u)).im) s) s :=
      (Complex.imCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp) |>.hasDerivAt
    have hhr_d : HasDerivAt (fun ρ => (h_cyl (s, ρ)).re) (deriv (fun ρ => (h_cyl (s, ρ)).re) 1) 1 :=
      (Complex.reCLM.contDiff.contDiffAt.comp _
        ((SmoothAt.const 1 s |>.mk (SmoothAt.id 1)).thenComp hp.1).contDiffAt).differentiableAt (by simp) |>.hasDerivAt
    have hhi_d : HasDerivAt (fun ρ => (h_cyl (s, ρ)).im) (deriv (fun ρ => (h_cyl (s, ρ)).im) 1) 1 :=
      (Complex.imCLM.contDiff.contDiffAt.comp _
        ((SmoothAt.const 1 s |>.mk (SmoothAt.id 1)).thenComp hp.1).contDiffAt).differentiableAt (by simp) |>.hasDerivAt
    have hev : ∀ᶠ ρ in 𝓝 (1 : ℝ), Q (s, ρ) • γ (circleParam (S (s, ρ))) = h_cyl (s, ρ) :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        (hp.1.continuousAt.eventually_ne hp.2.1)).mono fun ρ hρ => hSQ_rec (s, ρ) hρ
    have hre_eq := (hq_d.mul ((hS_bdy s habs ▸ hγr_d).comp 1 hs_d)).congr_of_eventuallyEq
      (hev.mono fun ρ hρ => by
        have := congrArg Complex.re hρ.symm
        simpa [Complex.real_smul] using this) |>.unique hhr_d
    have him_eq := (hq_d.mul ((hS_bdy s habs ▸ hγi_d).comp 1 hs_d)).congr_of_eventuallyEq
      (hev.mono fun ρ hρ => by
        have := congrArg Complex.im hρ.symm
        simpa [Complex.real_smul] using this) |>.unique hhi_d
    dsimp only [Function.comp_apply] at hre_eq him_eq
    rw [hQ_bdy s habs, hS_bdy s habs, one_mul] at hre_eq him_eq
    have hcross : deriv (fun ρ => Q (s, ρ)) 1 * fsCurveWindingDeriv γ s =
        deriv (fun ρ => (h_cyl (s, ρ)).re) 1 * deriv (fun u => (γ (circleParam u)).im) s -
        deriv (fun ρ => (h_cyl (s, ρ)).im) 1 * deriv (fun u => (γ (circleParam u)).re) s := by
      unfold fsCurveWindingDeriv
      rw [← hre_eq, ← him_eq]; ring
    exact pos_of_mul_pos_left (hcross.symm ▸ hh_out s habs) (hγ_star s).le
  -- Continuity of partial derivatives of `S` and `Q` on `U_g`:
  have hpart_cont : ∀ {F : ℝ × ℝ → ℝ}, (∀ p ∈ U_g, SmoothAt F p) →
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun s => F (s, p.2)) p.1) U_g ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun ρ => F (p.1, ρ)) p.2) U_g := fun {F} hF => by
    have hfcd : ContDiffOn ℝ ∞ F U_g := fun p hp => (hF p hp).contDiffAt.contDiffWithinAt
    have hfd_cont : ContinuousOn (fderiv ℝ F) U_g :=
      (hfcd.continuousOn_fderivWithin hUg_open.uniqueDiffOn (by simp)).congr
        fun p hp => (fderivWithin_of_isOpen hUg_open hp).symm
    have heq1 : EqOn (fun p : ℝ × ℝ => deriv (fun s => F (s, p.2)) p.1)
        (fun p => fderiv ℝ F p (1, 0)) U_g := fun p hp =>
      (((hF p hp).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    have heq2 : EqOn (fun p : ℝ × ℝ => deriv (fun ρ => F (p.1, ρ)) p.2)
        (fun p => fderiv ℝ F p (0, 1)) U_g := fun p hp =>
      (((hF p hp).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    exact ⟨((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hfd_cont).congr heq1,
           ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hfd_cont).congr heq2⟩
  obtain ⟨hdSs_cont, hdSr_cont⟩ := hpart_cont (fun p hp => (hUg_prop p hp).2.2.1)
  obtain ⟨hdQs_cont, hdQr_cont⟩ := hpart_cont (fun p hp => (hUg_prop p hp).2.2.2)
  -- Uniform bounds `q_min ≤ ∂_ρ Q(s, 1) ≤ q_max` on `Icc (-s_out) s_out`:
  have hIcc_ne : (Icc (-s_out) s_out).Nonempty := ⟨0, by linarith, by linarith⟩
  have hdQ1_cont : ContinuousOn (fun s => deriv (fun ρ => Q (s, ρ)) 1) (Icc (-s_out) s_out) :=
    hdQr_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => hK0_sub ⟨hs, rfl⟩)
  obtain ⟨s_min, hsmin_m, hsmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hdQ1_cont
  obtain ⟨s_max, hsmax_m, hsmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hdQ1_cont
  let q_min := deriv (fun ρ => Q (s_min, ρ)) 1
  let q_max := deriv (fun ρ => Q (s_max, ρ)) 1
  have hqmin_pos : 0 < q_min := hdQ_pos s_min hsmin_m
  have hqmax_pos : 0 < q_max := lt_of_lt_of_le hqmin_pos (hsmax hsmin_m)
  -- Pick `M = 2 * q_max` and build `d_star`:
  let M : ℝ := 2 * q_max
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  obtain ⟨d_star, δ, hδ0, hδ4, hdstar_dif, hdstar_bdy, hdstar_ray, hdstar_hi⟩ :=
    fsStarDisk_exists γ hγ_sm hr₀ hγ_rad hγ_star v₀ hv₀ huniq hM_pos
  -- Normalized radial pullback `R(s, ρ) = 1 + (Q(s, ρ) - 1) / M`, so `∂_ρ R(s, 1) ∈ [2 c_min, 1/2]`:
  let R : ℝ × ℝ → ℝ := fun p => 1 + (Q p - 1) / M
  let c_min : ℝ := q_min / (4 * q_max)
  have hcmin_pos : 0 < c_min := div_pos hqmin_pos (by linarith)
  have hcmin_le1 : c_min ≤ 1 / 4 := by
    have : q_min ≤ q_max := hsmax hsmin_m
    dsimp only [c_min]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hR_bdy : ∀ s, |s| ≤ s_out → R (s, 1) = 1 := fun s hs => by
    dsimp only [R]; rw [hQ_bdy s hs]; norm_num
  have hR_dstar : ∀ p, h_cyl p ≠ 0 → 1 - δ < R p →
      d_star (R p • (circleParam (S p)).val) = h_cyl p := fun p hp hRgt => by
    have hRpos : 0 < R p := by linarith
    have hnm : ‖R p • (circleParam (S p)).val‖ = R p :=
      norm_fromPolar (q := (circleParam (S p), R p)) hRpos.le
    have hdir : radialDirection (R p • (circleParam (S p)).val) = circleParam (S p) :=
      radialDirection_fromPolar (q := (circleParam (S p), R p)) hRpos
    rw [hdstar_hi _ (by rwa [hnm]), hnm, hdir]
    have hcoef : 1 + M * (R p - 1) = Q p := by dsimp only [R]; field_simp [hM_pos.ne']; ring
    rw [hcoef, hSQ_rec p hp]
  have hdRr_eq : ∀ p ∈ U_g, deriv (fun ρ => R (p.1, ρ)) p.2 = deriv (fun ρ => Q (p.1, ρ)) p.2 / M :=
    fun p hp => by
      have hd := ((SmoothAt.const p.2 p.1 |>.mk (SmoothAt.id p.2)).thenComp
        (hUg_prop p hp).2.2.2).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
      exact (((hd.sub_const 1).div_const M).const_add 1).deriv
  have hdRs_eq : ∀ p ∈ U_g, deriv (fun s => R (s, p.2)) p.1 = deriv (fun s => Q (s, p.2)) p.1 / M :=
    fun p hp => by
      have hd := ((SmoothAt.id p.1 |>.mk (SmoothAt.const p.1 p.2)).thenComp
        (hUg_prop p hp).2.2.2).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
      exact (((hd.sub_const 1).div_const M).const_add 1).deriv
  -- Uniform bound `B₁ ≥ |∂_ρ S|` on `B1 := Icc (-s_out) s_out ×ˢ Icc (1 - η₁) (1 + η₁)`:
  let B1_set := Icc (-s_out) s_out ×ˢ Icc (1 - η₁) (1 + η₁)
  have hB1_comp : IsCompact B1_set := isCompact_Icc.prod isCompact_Icc
  have hB1_ne : B1_set.Nonempty := ⟨(0, 1), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p_b1, _, hpb1_max⟩ := hB1_comp.exists_isMaxOn hB1_ne
    (continuous_abs.comp_continuousOn (hdSr_cont.mono hbox1_sub))
  let B₁ : ℝ := |deriv (fun ρ => S (p_b1.1, ρ)) p_b1.2| + 1
  have hB1_pos : 0 < B₁ := by positivity
  have hB1_le : ∀ p ∈ B1_set, |deriv (fun ρ => S (p.1, ρ)) p.2| ≤ B₁ := fun p hp => by
    have h : |deriv (fun ρ => S (p.1, ρ)) p.2| ≤ |deriv (fun ρ => S (p_b1.1, ρ)) p_b1.2| := hpb1_max hp
    dsimp only [B₁]; linarith
  -- Smooth compactly-supported angular cutoff `χ_s` (using `s^2`, zero at `|s| ≥ s_out`, `1` on `|s| ≤ s_in`):
  let χ_s : ℝ → ℝ := fun s =>
    1 - Real.smoothTransition ((s ^ 2 - s_in ^ 2) / (s_out ^ 2 - s_in ^ 2))
  have hs_den : 0 < s_out ^ 2 - s_in ^ 2 := by nlinarith
  have hχs_cd : ContDiff ℝ ∞ χ_s :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _))
  have hχs_01 : ∀ s, 0 ≤ χ_s s ∧ χ_s s ≤ 1 := fun s =>
    ⟨by unfold χ_s; linarith [Real.smoothTransition.le_one ((s ^ 2 - s_in ^ 2) / (s_out ^ 2 - s_in ^ 2))],
     by unfold χ_s; linarith [Real.smoothTransition.nonneg ((s ^ 2 - s_in ^ 2) / (s_out ^ 2 - s_in ^ 2))]⟩
  have hχs_one : ∀ s, |s| ≤ s_in → χ_s s = 1 := fun s hs => by
    unfold χ_s
    have hsq : s ^ 2 ≤ s_in ^ 2 := by nlinarith [abs_le.mp hs]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hs_den.le), sub_zero]
  have hχs_zero : ∀ s, s_out ≤ |s| → χ_s s = 0 := fun s hs => by
    unfold χ_s
    have hsq : s_out ^ 2 ≤ s ^ 2 := by
      rcases le_abs.mp hs with h | h <;> nlinarith
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hs_den).mpr (by linarith)), sub_self]
  -- Derivative bounds `C_s` for `χ_s` and `C_r` for `Real.smoothTransition`:
  have hderiv_cont : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Continuous (deriv f) := fun {f} hf =>
    ((contDiff_succ_iff_deriv (n := (0 : ℕ∞))).mp
      (hf.of_le (WithTop.coe_le_coe.mpr le_top))).2.2.continuous
  obtain ⟨xs_m, _, hxs_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne
    (continuous_abs.comp (hderiv_cont hχs_cd)).continuousOn
  let C_s : ℝ := |deriv χ_s xs_m| + 1
  have hCs_pos : 0 < C_s := by positivity
  have hCs_le : ∀ s : ℝ, |deriv χ_s s| ≤ C_s := fun s => by
    by_cases hs : |s| ≤ s_out
    · have h : |deriv χ_s s| ≤ |deriv χ_s xs_m| := hxs_max (abs_le.mp hs)
      dsimp only [C_s]; linarith
    · push Not at hs
      have hev : χ_s =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        (continuous_abs.continuousAt.eventually (Ioi_mem_nhds hs)).mono
          fun x hx => hχs_zero x hx.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hCs_pos.le
  obtain ⟨xr_m, _, hxr_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (continuous_abs.comp (hderiv_cont (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))))).continuousOn
  let C_r : ℝ := |deriv Real.smoothTransition xr_m| + 1
  have hCr_pos : 0 < C_r := by positivity
  have hCr_le : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C_r := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have h : |deriv Real.smoothTransition x| ≤ |deriv Real.smoothTransition xr_m| := hxr_max hx
      dsimp only [C_r]; linarith
    · have h0 : deriv Real.smoothTransition x = 0 := by
        rcases not_and_or.mp hx with hlt | hgt
        · push Not at hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            (Iio_mem_nhds hlt) |> fun hm => Filter.eventually_of_mem hm
              fun y hy => Real.smoothTransition.zero_of_nonpos (Set.mem_Iio.mp hy).le
          rw [hev.deriv_eq, deriv_const]
        · push Not at hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            (Ioi_mem_nhds hgt) |> fun hm => Filter.eventually_of_mem hm
              fun y hy => Real.smoothTransition.one_of_one_le (Set.mem_Ioi.mp hy).le
          rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact hCr_pos.le
  -- Choose tight `η₂ ∈ (0, η₁]` controlling `∂_ρ R ∈ [c_min, 3/4]`, `|∂_s S - 1| ≤ 1/4`, `|∂_s R| ≤ α`, `R > 1 - δ`:
  let K_S : ℝ := B₁ * (1 + 2 * C_r)
  have hKS_pos : 0 < K_S := mul_pos hB1_pos (by linarith)
  let α : ℝ := c_min / (8 * K_S)
  have hα_pos : 0 < α := div_pos hcmin_pos (by linarith)
  have hex_η2 : ∃ η₂ : ℝ, 0 < η₂ ∧ η₂ ≤ η₁ ∧
      ∀ s ∈ Icc (-s_out) s_out, ∀ ρ ∈ Icc (1 - η₂) (1 + η₂),
        c_min ≤ deriv (fun x => R (s, x)) ρ ∧
        deriv (fun x => R (s, x)) ρ ≤ 3 / 4 ∧
        1 - δ < R (s, ρ) ∧
        |deriv (fun u => S (u, ρ)) s - 1| ≤ 1 / 4 ∧
        |deriv (fun u => R (u, ρ)) s| ≤ α := by
    let V : Set (ℝ × ℝ) := {p ∈ U_g |
      c_min < deriv (fun x => Q (p.1, x)) p.2 / M ∧
      deriv (fun x => Q (p.1, x)) p.2 / M < 3 / 4 ∧
      1 - δ < R p ∧
      |deriv (fun u => S (u, p.2)) p.1 - 1| < 1 / 4 ∧
      |deriv (fun u => Q (u, p.2)) p.1 / M| < α}
    have hQ_cont : ContinuousOn Q U_g := fun p hp => (hUg_prop p hp).2.2.2.continuousAt.continuousWithinAt
    have hR_cont : ContinuousOn R U_g :=
      continuousOn_const.add ((hQ_cont.sub continuousOn_const).div_const M)
    have hVo : IsOpen V := by
      have h1 : IsOpen {p ∈ U_g | c_min < deriv (fun x => Q (p.1, x)) p.2 / M} :=
        (hdQr_cont.div_const M).isOpen_inter_preimage hUg_open isOpen_Ioi
      have h2 : IsOpen {p ∈ U_g | deriv (fun x => Q (p.1, x)) p.2 / M < 3 / 4} :=
        (hdQr_cont.div_const M).isOpen_inter_preimage hUg_open isOpen_Iio
      have h3 : IsOpen {p ∈ U_g | 1 - δ < R p} :=
        hR_cont.isOpen_inter_preimage hUg_open isOpen_Ioi
      have h4 : IsOpen {p ∈ U_g | |deriv (fun u => S (u, p.2)) p.1 - 1| < 1 / 4} :=
        (continuous_abs.comp_continuousOn (hdSs_cont.sub continuousOn_const)).isOpen_inter_preimage
          hUg_open isOpen_Iio
      have h5 : IsOpen {p ∈ U_g | |deriv (fun u => Q (u, p.2)) p.1 / M| < α} :=
        (continuous_abs.comp_continuousOn (hdQs_cont.div_const M)).isOpen_inter_preimage
          hUg_open isOpen_Iio
      convert (((h1.inter h2).inter h3).inter h4).inter h5 using 1
      ext p; simp only [V, mem_inter_iff, mem_ofPred_eq]; tauto
    have hK0_V : Icc (-s_out) s_out ×ˢ ({1} : Set ℝ) ⊆ V := by
      rintro ⟨s, ρ⟩ ⟨hs, hρ⟩
      have hρ1 : ρ = 1 := mem_singleton_iff.mp hρ; subst hρ1
      have hmem := hK0_sub ⟨hs, rfl⟩
      have hqs : q_min ≤ deriv (fun x => Q (s, x)) 1 := hsmin hs
      have hqm : deriv (fun x => Q (s, x)) 1 ≤ q_max := hsmax hs
      -- Wait: `S(u, 1) = u` and `Q(u, 1) = 1` on `[-s_out, s_out]`; verify endpoints via `ContinuousOn`:
      have heq_const_Icc : ∀ {F : ℝ → ℝ} {c : ℝ},
          ContinuousOn F (Icc (-s_out) s_out) → (∀ u ∈ Ioo (-s_out) s_out, F u = c) → F s = c :=
        fun {F c} hF hopen => by
          by_contra hne
          obtain ⟨δ', hδ', hball⟩ := Metric.continuousWithinAt_iff.mp (hF s hs)
            |F s - c| (abs_pos.mpr (sub_ne_zero.mpr hne))
          let step := min (δ' / 2) (s_out / 2)
          have hstep0 : 0 < step := lt_min (half_pos hδ') (by linarith)
          have hstep_δ : step < δ' := (min_le_left _ _).trans_lt (half_lt_self hδ')
          have hstep_s : step ≤ s_out / 2 := min_le_right _ _
          let u := if s ≤ 0 then s + step else s - step
          have hu_mem : u ∈ Ioo (-s_out) s_out := by
            dsimp only [u]; split_ifs with h0
            · exact ⟨by linarith [hs.1], by linarith⟩
            · exact ⟨by linarith, by linarith [hs.2]⟩
          have hu_dist : dist u s < δ' := by
            rw [Real.dist_eq]; dsimp only [u]; split_ifs
            · rw [show s + step - s = step by ring, abs_of_pos hstep0]; exact hstep_δ
            · rw [show s - step - s = -step by ring, abs_neg, abs_of_pos hstep0]; exact hstep_δ
          have hlt := hball (Ioo_subset_Icc_self hu_mem) hu_dist
          rw [hopen u hu_mem, Real.dist_eq, abs_sub_comm] at hlt
          exact lt_irrefl _ hlt
      have hdS1 : deriv (fun u => S (u, 1)) s = 1 :=
        heq_const_Icc
          (hdSs_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => hK0_sub ⟨hu, rfl⟩))
          (fun u hu => by
            have hev : (fun x => S (x, 1)) =ᶠ[𝓝 u] id :=
              Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2)
                fun x hx => hS_bdy x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
            rw [hev.deriv_eq, deriv_id'])
      have hdQ1 : deriv (fun u => Q (u, 1)) s = 0 :=
        heq_const_Icc
          (hdQs_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => hK0_sub ⟨hu, rfl⟩))
          (fun u hu => by
            have hev : (fun x => Q (x, 1)) =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
              Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2)
                fun x hx => hQ_bdy x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
            rw [hev.deriv_eq, deriv_const])
      refine ⟨hmem, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [c_min, M]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · dsimp only [M]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      · rw [hR_bdy s (abs_le.mp (abs_le.mpr hs) |> abs_le.mpr)]; linarith
      · rw [hdS1, sub_self, abs_zero]; norm_num
      · rw [hdQ1, zero_div, abs_zero]; exact hα_pos
    obtain ⟨η, hη0, hηsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
      hVo hK0_V
    refine ⟨min (η / 2) η₁, lt_min (half_pos hη0) hη1_pos, min_le_right _ _, fun s hs ρ hρ => ?_⟩
    have hpV : (s, ρ) ∈ V := hηsub (Metric.mem_thickening_iff.mpr ⟨(s, 1), ⟨hs, rfl⟩, by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simp [hη0], by
        rw [Real.dist_eq, abs_lt]
        have := min_le_left (η / 2) η₁
        constructor <;> linarith [hρ.1, hρ.2, hη0]⟩⟩)
    rw [hdRr_eq (s, ρ) hpV.1, hdRs_eq (s, ρ) hpV.1]
    exact ⟨hpV.2.1.le, hpV.2.2.1.le, hpV.2.2.2.1, hpV.2.2.2.2.1.le, hpV.2.2.2.2.2.le⟩
  obtain ⟨η₂, hη2_pos, hη2_le, hη2_prop⟩ := hex_η2
  -- Choose blending width `ε > 0`:
  let ε : ℝ := min (min η₂ (min (1 / 8) (δ / 2)))
    (min (1 / (4 * C_s * B₁)) (min (1 / (8 * B₁)) (c_min / (16 * C_s * K_S))))
  have hε_pos : 0 < ε := lt_min (lt_min hη2_pos (lt_min (by norm_num) (half_pos hδ0)))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε_η2 : ε ≤ η₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_8 : ε ≤ 1 / 8 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_δ : ε ≤ δ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_S : C_s * B₁ * ε ≤ 1 / 4 := by
    have h : ε ≤ 1 / (4 * C_s * B₁) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hε_wrap : B₁ * ε ≤ 1 / 8 := by
    have h : ε ≤ 1 / (8 * B₁) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hε_R : 2 * C_s * ε ≤ c_min / (8 * K_S) := by
    have h : ε ≤ c_min / (16 * C_s * K_S) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]; linarith
  -- Radial cutoff `χ_r`: `0` on `ρ ≤ 1 - ε`, `1` on `ρ ≥ 1 - ε/2` (covers ALL `|ρ - 1| ≤ ε/2` two-sided!):
  let χ_r : ℝ → ℝ := fun ρ => Real.smoothTransition ((ρ - (1 - ε)) / (ε / 2))
  have hχr_cd : ContDiff ℝ ∞ χ_r :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχr_01 : ∀ ρ, 0 ≤ χ_r ρ ∧ χ_r ρ ≤ 1 := fun ρ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχr_zero : ∀ ρ, ρ ≤ 1 - ε → χ_r ρ = 0 := fun ρ hρ =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχr_one : ∀ ρ, 1 - ε / 2 ≤ ρ → χ_r ρ = 1 := fun ρ hρ =>
    Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hε_pos)).mpr (by linarith))
  have hχr_deriv_nn : ∀ ρ, 0 ≤ deriv χ_r ρ := fun _ =>
    (show Monotone χ_r from fun _ _ hab =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hab _) (by linarith))).deriv_nonneg
  have hχr_deriv_le : ∀ ρ, |deriv χ_r ρ| ≤ 2 * C_r / ε := fun ρ => by
    have hd : HasDerivAt χ_r (deriv Real.smoothTransition ((ρ - (1 - ε)) / (ε / 2)) * (1 / (ε / 2))) ρ :=
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt).comp ρ
        (((hasDerivAt_id ρ).sub_const (1 - ε)).div_const (ε / 2))
    rw [hd.deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (ε / 2))]
    calc |deriv Real.smoothTransition ((ρ - (1 - ε)) / (ε / 2))| * (1 / (ε / 2))
        ≤ C_r * (1 / (ε / 2)) := mul_le_mul_of_nonneg_right (hCr_le _) (by positivity)
      _ = 2 * C_r / ε := by field_simp [hε_pos.ne']
  have hχr_deriv_zero_hi : ∀ ρ, 1 - ε / 2 < ρ → deriv χ_r ρ = 0 := fun ρ hρ => by
    have hev : χ_r =ᶠ[𝓝 ρ] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun x hx => hχr_one x (Set.mem_Ioi.mp hx).le
    rw [hev.deriv_eq, deriv_const]
  -- Blended polar coordinates `S_b, R_b` (defined on `ℝ × ℝ`, smooth on `ℝ × (-∞, 1 + ε)`):
  let lam : ℝ × ℝ → ℝ := fun p => χ_s p.1 * χ_r p.2
  let S_b : ℝ × ℝ → ℝ := fun p => p.1 + lam p * (S p - p.1)
  let R_b : ℝ × ℝ → ℝ := fun p => p.2 + lam p * (R p - p.2)
  have hSb_id_s : ∀ s ρ, s_out ≤ |s| → S_b (s, ρ) = s := fun s ρ hs => by
    simp [S_b, lam, hχs_zero s hs]
  have hRb_id_s : ∀ s ρ, s_out ≤ |s| → R_b (s, ρ) = ρ := fun s ρ hs => by
    simp [R_b, lam, hχs_zero s hs]
  have hSb_id_r : ∀ s ρ, ρ ≤ 1 - ε → S_b (s, ρ) = s := fun s ρ hρ => by
    simp [S_b, lam, hχr_zero ρ hρ]
  have hRb_id_r : ∀ s ρ, ρ ≤ 1 - ε → R_b (s, ρ) = ρ := fun s ρ hρ => by
    simp [R_b, lam, hχr_zero ρ hρ]
  have hSb_bdy : ∀ s, S_b (s, 1) = s := fun s => by
    by_cases hs : |s| ≤ s_out
    · simp [S_b, hS_bdy s hs]
    · exact hSb_id_s s 1 (not_le.mp hs).le
  have hRb_bdy : ∀ s, R_b (s, 1) = 1 := fun s => by
    by_cases hs : |s| ≤ s_out
    · simp [R_b, hR_bdy s hs]
    · exact hRb_id_s s 1 (not_le.mp hs).le
  -- Smoothness of `(S_b, R_b)` on `ℝ × Iio (1 + ε)`:
  have hSRb_sm : ∀ p : ℝ × ℝ, p.2 < 1 + ε → SmoothAt (fun q => (S_b q, R_b q)) p := fun p hp => by
    by_cases hs : |p.1| < s_out
    · by_cases hr : 1 - ε < p.2
      · have hmem : p ∈ U_g := hbox1_sub ⟨abs_le.mp hs.le, by linarith, by linarith⟩
        have hSsm := (hUg_prop p hmem).2.2.1
        have hQsm := (hUg_prop p hmem).2.2.2
        have hRsm : SmoothAt R p :=
          (SmoothAt.const p (1 : ℝ)).add ((hQsm.sub (SmoothAt.const p (1 : ℝ))).div (SmoothAt.const p M) hM_pos.ne')
        have hlsm : SmoothAt lam p :=
          ((SmoothAt.fst p).thenComp (SmoothAt.of_contDiff hχs_cd)).mul
            ((SmoothAt.snd p).thenComp (SmoothAt.of_contDiff hχr_cd))
        exact ((SmoothAt.fst p).add (hlsm.mul (hSsm.sub (SmoothAt.fst p)))).mk
          ((SmoothAt.snd p).add (hlsm.mul (hRsm.sub (SmoothAt.snd p))))
      · push Not at hr
        by_cases hre : p.2 < 1 - ε
        · exact (SmoothAt.id p).congrOfEqOnNhd
            ((continuous_snd.continuousAt.eventually (Iio_mem_nhds hre)).mono fun q hq =>
              Prod.ext (hSb_id_r q.1 q.2 hq.le) (hRb_id_r q.1 q.2 hq.le))
        · have hmem : p ∈ U_g := hbox1_sub ⟨abs_le.mp hs.le, by linarith, by linarith⟩
          have hSsm := (hUg_prop p hmem).2.2.1
          have hQsm := (hUg_prop p hmem).2.2.2
          have hRsm : SmoothAt R p :=
            (SmoothAt.const p (1 : ℝ)).add ((hQsm.sub (SmoothAt.const p (1 : ℝ))).div (SmoothAt.const p M) hM_pos.ne')
          have hlsm : SmoothAt lam p :=
            ((SmoothAt.fst p).thenComp (SmoothAt.of_contDiff hχs_cd)).mul
              ((SmoothAt.snd p).thenComp (SmoothAt.of_contDiff hχr_cd))
          exact ((SmoothAt.fst p).add (hlsm.mul (hSsm.sub (SmoothAt.fst p)))).mk
            ((SmoothAt.snd p).add (hlsm.mul (hRsm.sub (SmoothAt.snd p))))
    · push Not at hs
      by_cases hse : s_out < |p.1|
      · exact (SmoothAt.id p).congrOfEqOnNhd
          (((continuous_abs.comp continuous_fst).continuousAt.eventually (Ioi_mem_nhds hse)).mono
            fun q hq => Prod.ext (hSb_id_s q.1 q.2 hq.le) (hRb_id_s q.1 q.2 hq.le))
      · have habs : |p.1| = s_out := le_antisymm (not_lt.mp hse) hs
        by_cases hre : p.2 < 1 - ε
        · exact (SmoothAt.id p).congrOfEqOnNhd
            ((continuous_snd.continuousAt.eventually (Iio_mem_nhds hre)).mono fun q hq =>
              Prod.ext (hSb_id_r q.1 q.2 hq.le) (hRb_id_r q.1 q.2 hq.le))
        · push Not at hre
          have hmem : p ∈ U_g := hbox1_sub ⟨abs_le.mp habs.le, by linarith, by linarith⟩
          have hSsm := (hUg_prop p hmem).2.2.1
          have hQsm := (hUg_prop p hmem).2.2.2
          have hRsm : SmoothAt R p :=
            (SmoothAt.const p (1 : ℝ)).add ((hQsm.sub (SmoothAt.const p (1 : ℝ))).div (SmoothAt.const p M) hM_pos.ne')
          have hlsm : SmoothAt lam p :=
            ((SmoothAt.fst p).thenComp (SmoothAt.of_contDiff hχs_cd)).mul
              ((SmoothAt.snd p).thenComp (SmoothAt.of_contDiff hχr_cd))
          exact ((SmoothAt.fst p).add (hlsm.mul (hSsm.sub (SmoothAt.fst p)))).mk
            ((SmoothAt.snd p).add (hlsm.mul (hRsm.sub (SmoothAt.snd p))))
  -- Key MVT difference bounds on `|s| ≤ s_out, ρ ∈ [1 - ε, 1 + ε]`:
  have hS_diff : ∀ s ∈ Icc (-s_out) s_out, ∀ ρ ∈ Icc (1 - ε) (1 + ε), |S (s, ρ) - s| ≤ B₁ * |ρ - 1| := by
    intro s hs ρ hρ
    calc |S (s, ρ) - s| = |S (s, ρ) - S (s, 1)| := by rw [hS_bdy s (abs_le.mpr hs)]
      _ ≤ B₁ * |ρ - 1| := fs_mvt_abs_le (a := 1 - ε) (b := 1 + ε) (by linarith [hε_pos])
          (fun x hx => ((SmoothAt.const x s |>.mk (SmoothAt.id x)).thenComp
            (hUg_prop (s, x) (hbox1_sub ⟨hs, by linarith [hx.1, hε_η2, hη2_le], by linarith [hx.2, hε_η2, hη2_le]⟩)).2.2.1).contDiffAt.differentiableAt (by simp))
          (fun x hx => hB1_le (s, x) ⟨hs, by linarith [hx.1, hε_η2, hη2_le], by linarith [hx.2, hε_η2, hη2_le]⟩)
          hρ ⟨by linarith [hε_pos], by linarith [hε_pos]⟩
  have hR_diff : ∀ s ∈ Icc (-s_out) s_out, ∀ ρ ∈ Icc (1 - ε) (1 + ε), |R (s, ρ) - ρ| ≤ 2 * |ρ - 1| := by
    intro s hs ρ hρ
    have hR1 : |R (s, ρ) - 1| ≤ 1 * |ρ - 1| := by
      calc |R (s, ρ) - 1| = |R (s, ρ) - R (s, 1)| := by rw [hR_bdy s (abs_le.mpr hs)]
        _ ≤ 1 * |ρ - 1| := fs_mvt_abs_le (a := 1 - ε) (b := 1 + ε) (by linarith [hε_pos])
            (fun x hx => (((SmoothAt.const x s |>.mk (SmoothAt.id x)).thenComp
              (hUg_prop (s, x) (hbox1_sub ⟨hs, by linarith [hx.1, hε_η2, hη2_le], by linarith [hx.2, hε_η2, hη2_le]⟩)).2.2.2).contDiffAt.differentiableAt (by simp)
                |>.hasDerivAt.sub_const 1 |>.div_const M |>.const_add 1).differentiableAt)
            (fun x hx => by
              have hp := hη2_prop s hs x ⟨by linarith [hx.1, hε_η2], by linarith [hx.2, hε_η2]⟩
              change |deriv (fun t => R (s, t)) x| ≤ 1
              rw [abs_le]; constructor <;> linarith [hp.1, hp.2.1, hcmin_pos])
            hρ ⟨by linarith [hε_pos], by linarith [hε_pos]⟩
    calc |R (s, ρ) - ρ| = |(R (s, ρ) - 1) - (ρ - 1)| := by ring_nf
      _ ≤ |R (s, ρ) - 1| + |ρ - 1| := abs_sub _ _
      _ ≤ 2 * |ρ - 1| := by linarith
  have hR_gt_rho : ∀ s ∈ Icc (-s_out) s_out, ∀ ρ ∈ Icc (1 - ε) 1, ρ ≤ R (s, ρ) := by
    intro s hs ρ hρ
    rcases hρ.2.eq_or_lt with rfl | hlt
    · rw [hR_bdy s (abs_le.mpr hs)]
    · have hcont : ContinuousOn (fun x => R (s, x)) (Icc ρ 1) := fun x hx =>
        (((SmoothAt.const x s |>.mk (SmoothAt.id x)).thenComp
          (hUg_prop (s, x) (hbox1_sub ⟨hs, by linarith [hx.1, hρ.1], by linarith [hx.2]⟩)).2.2.2).contDiffAt.differentiableAt (by simp)
            |>.hasDerivAt.sub_const 1 |>.div_const M |>.const_add 1).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Ioo ρ 1, HasDerivAt (fun t => R (s, t)) (deriv (fun t => R (s, t)) x) x :=
        fun x hx => (((SmoothAt.const x s |>.mk (SmoothAt.id x)).thenComp
          (hUg_prop (s, x) (hbox1_sub ⟨hs, by linarith [hx.1.le, hρ.1], by linarith [hx.2.le]⟩)).2.2.2).contDiffAt.differentiableAt (by simp)
            |>.hasDerivAt.sub_const 1 |>.div_const M |>.const_add 1).differentiableAt.hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => R (s, x)) _ hlt hcont hdiff
      have hsub : R (s, 1) - R (s, ρ) = deriv (fun t => R (s, t)) c * (1 - ρ) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [hR_bdy s (abs_le.mpr hs)] at hsub
      have hle := (hη2_prop s hs c ⟨by linarith [hc.1.le, hρ.1], by linarith [hc.2.le]⟩).2.1
      nlinarith
  -- Uniform partial derivative estimates for `(S_b, R_b)` on `ℝ × [1 - ε, 1 + ε/2]`:
  have hpd : ∀ s : ℝ, ∀ ρ ∈ Icc (1 - ε) (1 + ε / 2),
      (1 / 2 : ℝ) ≤ deriv (fun u => S_b (u, ρ)) s ∧
      |deriv (fun x => S_b (s, x)) ρ| ≤ K_S ∧
      c_min ≤ deriv (fun x => R_b (s, x)) ρ ∧
      |deriv (fun u => R_b (u, ρ)) s| ≤ c_min / (4 * K_S) := by
    intro s ρ hρ
    have hρ_abs : |ρ - 1| ≤ ε := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    by_cases hs : |s| ≤ s_out
    · have hsI : s ∈ Icc (-s_out) s_out := abs_le.mp hs
      have hmem : (s, ρ) ∈ U_g := hbox1_sub ⟨hsI, by linarith [hρ.1], by linarith [hρ.2]⟩
      have hpr := hη2_prop s hsI ρ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hχsd : HasDerivAt χ_s (deriv χ_s s) s := (hχs_cd.differentiable (by simp) s).hasDerivAt
      have hχrd : HasDerivAt χ_r (deriv χ_r ρ) ρ := (hχr_cd.differentiable (by simp) ρ).hasDerivAt
      have hSsd : HasDerivAt (fun u => S (u, ρ)) (deriv (fun u => S (u, ρ)) s) s :=
        ((SmoothAt.id s |>.mk (SmoothAt.const s ρ)).thenComp (hUg_prop _ hmem).2.2.1).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
      have hSrd : HasDerivAt (fun x => S (s, x)) (deriv (fun x => S (s, x)) ρ) ρ :=
        ((SmoothAt.const ρ s |>.mk (SmoothAt.id ρ)).thenComp (hUg_prop _ hmem).2.2.1).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
      have hRsd : HasDerivAt (fun u => R (u, ρ)) (deriv (fun u => R (u, ρ)) s) s :=
        (((SmoothAt.id s |>.mk (SmoothAt.const s ρ)).thenComp (hUg_prop _ hmem).2.2.2).contDiffAt.differentiableAt (by simp)
          |>.hasDerivAt.sub_const 1 |>.div_const M |>.const_add 1).differentiableAt.hasDerivAt
      have hRrd : HasDerivAt (fun x => R (s, x)) (deriv (fun x => R (s, x)) ρ) ρ :=
        (((SmoothAt.const ρ s |>.mk (SmoothAt.id ρ)).thenComp (hUg_prop _ hmem).2.2.2).contDiffAt.differentiableAt (by simp)
          |>.hasDerivAt.sub_const 1 |>.div_const M |>.const_add 1).differentiableAt.hasDerivAt
      have hSbsd : deriv (fun u => S_b (u, ρ)) s =
          (1 - lam (s, ρ)) + lam (s, ρ) * deriv (fun u => S (u, ρ)) s +
            deriv χ_s s * χ_r ρ * (S (s, ρ) - s) := by
        exact (((hasDerivAt_id s).add ((hχsd.mul_const (χ_r ρ)).mul (hSsd.sub (hasDerivAt_id s)))).congr_deriv
          (by dsimp only [lam]; simp; ring)).deriv
      have hSbrd : deriv (fun x => S_b (s, x)) ρ =
          lam (s, ρ) * deriv (fun x => S (s, x)) ρ + χ_s s * deriv χ_r ρ * (S (s, ρ) - s) := by
        exact (((hasDerivAt_const ρ s).add ((hχrd.const_mul (χ_s s)).mul (hSrd.sub_const s))).congr_deriv
          (by dsimp only [lam]; ring)).deriv
      have hRbrd : deriv (fun x => R_b (s, x)) ρ =
          (1 - lam (s, ρ)) + lam (s, ρ) * deriv (fun x => R (s, x)) ρ +
            χ_s s * deriv χ_r ρ * (R (s, ρ) - ρ) := by
        exact (((hasDerivAt_id ρ).add ((hχrd.const_mul (χ_s s)).mul (hRrd.sub (hasDerivAt_id ρ)))).congr_deriv
          (by dsimp only [lam]; simp; ring)).deriv
      have hRbsd : deriv (fun u => R_b (u, ρ)) s =
          lam (s, ρ) * deriv (fun u => R (u, ρ)) s + deriv χ_s s * χ_r ρ * (R (s, ρ) - ρ) := by
        exact (((hasDerivAt_const s ρ).add ((hχsd.mul_const (χ_r ρ)).mul (hRsd.sub_const ρ))).congr_deriv
          (by dsimp only [lam]; ring)).deriv
      have hl0 : 0 ≤ lam (s, ρ) := mul_nonneg (hχs_01 s).1 (hχr_01 ρ).1
      have hl1 : lam (s, ρ) ≤ 1 := by
        calc χ_s s * χ_r ρ ≤ 1 * 1 := mul_le_mul (hχs_01 s).2 (hχr_01 ρ).2 (hχr_01 ρ).1 zero_le_one
          _ = 1 := one_mul 1
      have hSd : |S (s, ρ) - s| ≤ B₁ * ε :=
        (hS_diff s hsI ρ ⟨hρ.1, by linarith [hρ.2]⟩).trans (mul_le_mul_of_nonneg_left hρ_abs hB1_pos.le)
      have hRd : |R (s, ρ) - ρ| ≤ 2 * ε :=
        (hR_diff s hsI ρ ⟨hρ.1, by linarith [hρ.2]⟩).trans (mul_le_mul_of_nonneg_left hρ_abs (by norm_num))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hSbsd]
        have h1 : 3 / 4 ≤ deriv (fun u => S (u, ρ)) s := by linarith [(abs_le.mp hpr.2.2.2.1).1]
        have h2 : |deriv χ_s s * χ_r ρ * (S (s, ρ) - s)| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hχr_01 ρ).1]
          calc |deriv χ_s s| * χ_r ρ * |S (s, ρ) - s|
              ≤ C_s * 1 * (B₁ * ε) := mul_le_mul (mul_le_mul (hCs_le s) (hχr_01 ρ).2 (hχr_01 ρ).1 hCs_pos.le)
                  hSd (abs_nonneg _) (by positivity)
            _ = C_s * B₁ * ε := by ring
            _ ≤ 1 / 4 := hε_S
        have h3 := (abs_le.mp h2).1
        nlinarith
      · rw [hSbrd]
        have h1 : |lam (s, ρ) * deriv (fun x => S (s, x)) ρ| ≤ B₁ := by
          rw [abs_mul, abs_of_nonneg hl0]
          calc lam (s, ρ) * |deriv (fun x => S (s, x)) ρ|
              ≤ 1 * B₁ := mul_le_mul hl1 (hB1_le (s, ρ) ⟨hsI, by linarith [hρ.1], by linarith [hρ.2]⟩)
                  (abs_nonneg _) zero_le_one
            _ = B₁ := one_mul _
        have h2 : |χ_s s * deriv χ_r ρ * (S (s, ρ) - s)| ≤ 2 * C_r * B₁ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hχs_01 s).1]
          calc χ_s s * |deriv χ_r ρ| * |S (s, ρ) - s|
              ≤ 1 * (2 * C_r / ε) * (B₁ * ε) :=
                mul_le_mul (mul_le_mul (hχs_01 s).2 (hχr_deriv_le ρ) (abs_nonneg _) zero_le_one)
                  hSd (abs_nonneg _) (by positivity)
            _ = 2 * C_r * B₁ := by field_simp [hε_pos.ne']
        calc |lam (s, ρ) * deriv (fun x => S (s, x)) ρ + χ_s s * deriv χ_r ρ * (S (s, ρ) - s)|
            ≤ |lam (s, ρ) * deriv (fun x => S (s, x)) ρ| + |χ_s s * deriv χ_r ρ * (S (s, ρ) - s)| := abs_add_le _ _
          _ ≤ B₁ + 2 * C_r * B₁ := add_le_add h1 h2
          _ = K_S := by dsimp only [K_S]; ring
      · rw [hRbrd]
        have h3 : 0 ≤ χ_s s * deriv χ_r ρ * (R (s, ρ) - ρ) := by
          by_cases hlt : ρ ≤ 1 - ε / 2
          · exact mul_nonneg (mul_nonneg (hχs_01 s).1 (hχr_deriv_nn ρ))
              (sub_nonneg.mpr (hR_gt_rho s hsI ρ ⟨hρ.1, by linarith⟩))
          · rw [hχr_deriv_zero_hi ρ (not_le.mp hlt), mul_zero, zero_mul]
        nlinarith [hpr.1]
      · rw [hRbsd]
        have h1 : |lam (s, ρ) * deriv (fun u => R (u, ρ)) s| ≤ α := by
          rw [abs_mul, abs_of_nonneg hl0]
          calc lam (s, ρ) * |deriv (fun u => R (u, ρ)) s|
              ≤ 1 * α := mul_le_mul hl1 hpr.2.2.2.2 (abs_nonneg _) zero_le_one
            _ = α := one_mul _
        have h2 : |deriv χ_s s * χ_r ρ * (R (s, ρ) - ρ)| ≤ 2 * C_s * ε := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hχr_01 ρ).1]
          calc |deriv χ_s s| * χ_r ρ * |R (s, ρ) - ρ|
              ≤ C_s * 1 * (2 * ε) := mul_le_mul (mul_le_mul (hCs_le s) (hχr_01 ρ).2 (hχr_01 ρ).1 hCs_pos.le)
                  hRd (abs_nonneg _) (by positivity)
            _ = 2 * C_s * ε := by ring
        calc |lam (s, ρ) * deriv (fun u => R (u, ρ)) s + deriv χ_s s * χ_r ρ * (R (s, ρ) - ρ)|
            ≤ α + 2 * C_s * ε := (abs_add_le _ _).trans (add_le_add h1 h2)
          _ ≤ c_min / (8 * K_S) + c_min / (8 * K_S) := add_le_add le_rfl hε_R
          _ = c_min / (4 * K_S) := by field_simp [hKS_pos.ne']; ring
    · push Not at hs
      have hhev : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, ρ), S_b q = q.1 ∧ R_b q = q.2 :=
        ((continuous_abs.comp continuous_fst).continuousAt.eventually (Ioi_mem_nhds hs)).mono
          fun q hq => ⟨hSb_id_s q.1 q.2 hq.le, hRb_id_s q.1 q.2 hq.le⟩
      have h1 : deriv (fun u => S_b (u, ρ)) s = 1 := by
        have he : (fun u => S_b (u, ρ)) =ᶠ[𝓝 s] id :=
          ((continuous_id.prodMk continuous_const).continuousAt.eventually hhev).mono fun _ h => h.1
        rw [he.deriv_eq, deriv_id']
      have h2 : deriv (fun x => S_b (s, x)) ρ = 0 := by
        have he : (fun x => S_b (s, x)) =ᶠ[𝓝 ρ] fun _ => s :=
          ((continuous_const.prodMk continuous_id).continuousAt.eventually hhev).mono fun _ h => h.1
        rw [he.deriv_eq, deriv_const]
      have h3 : deriv (fun x => R_b (s, x)) ρ = 1 := by
        have he : (fun x => R_b (s, x)) =ᶠ[𝓝 ρ] id :=
          ((continuous_const.prodMk continuous_id).continuousAt.eventually hhev).mono fun _ h => h.2
        rw [he.deriv_eq, deriv_id']
      have h4 : deriv (fun u => R_b (u, ρ)) s = 0 := by
        have he : (fun u => R_b (u, ρ)) =ᶠ[𝓝 s] fun _ => ρ :=
          ((continuous_id.prodMk continuous_const).continuousAt.eventually hhev).mono fun _ h => h.2
        rw [he.deriv_eq, deriv_const]
      rw [h1, h2, h3, h4, abs_zero]
      exact ⟨by norm_num, hKS_pos.le, by linarith, by positivity⟩
  -- Define `Ψ : ℂ → ℂ` via `argumentLift (-1/2)`:
  let Ψ : ℂ → ℂ := fun z =>
    if z = 0 then 0 else
      let s := argumentLift (-1 / 2) (radialDirection z)
      R_b (s, ‖z‖) • (circleParam (S_b (s, ‖z‖))).val
  let polC : ℝ × ℝ → ℂ := fun q => q.2 • (circleParam q.1).val
  have hpolC_ld : ∀ {s r : ℝ}, 0 < r → LocalDiffeoAt polC (s, r) := fun {s r} hr =>
    ((localDiffeoAt_circleParam s).prodMap (LocalDiffeoAt.id r)).join
      (localDiffeoAt_fromPolar (q := (circleParam s, r)) hr)
  have hΨ_id_lo : ∀ z : ℂ, ‖z‖ ≤ 1 - ε → Ψ z = z := fun z hz => by
    by_cases h0 : z = 0
    · simp [Ψ, h0]
    · simp only [Ψ, h0, ↓reduceIte, hRb_id_r _ _ hz, hSb_id_r _ _ hz,
        circleParam_argumentLift, scale_radialDirection]
  have hΨ_id_far : ∀ z : ℂ, z ≠ 0 → s_out ≤ |argumentLift (-1 / 2) (radialDirection z)| →
      Ψ z = z := fun z h0 hs => by
    simp only [Ψ, h0, ↓reduceIte, hRb_id_s _ _ hs, hSb_id_s _ _ hs,
      circleParam_argumentLift, scale_radialDirection]
  have hRb_mono : ∀ s : ℝ, StrictMonoOn (fun ρ => R_b (s, ρ)) (Icc (1 - ε) (1 + ε / 2)) := fun s =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun ρ hρ => (((SmoothAt.const ρ s |>.mk (SmoothAt.id ρ)).thenComp
        (hSRb_sm (s, ρ) (by linarith [hρ.2]))).thenComp (SmoothAt.snd _)).continuousAt.continuousWithinAt)
      (fun ρ hρ => by
        rw [interior_Icc] at hρ
        exact hcmin_pos.trans_le (hpd s ρ ⟨hρ.1.le, hρ.2.le⟩).2.2.1)
  have hRb_pos : ∀ s : ℝ, ∀ ρ ∈ Icc (1 - ε) (1 + ε / 2), 0 < R_b (s, ρ) := fun s ρ hρ => by
    have h1 : R_b (s, 1 - ε) ≤ R_b (s, ρ) :=
      (hRb_mono s).monotoneOn ⟨le_rfl, by linarith [hε_pos]⟩ hρ hρ.1
    rw [hRb_id_r s (1 - ε) le_rfl] at h1; linarith [hε_8]
  have hSb_range : ∀ s ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1), ∀ ρ ∈ Icc (1 - ε) (1 + ε / 2),
      S_b (s, ρ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := fun s hs ρ hρ => by
    by_cases hso : |s| ≤ s_out
    · have hρa : |ρ - 1| ≤ ε := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hd : |S (s, ρ) - s| ≤ B₁ * ε :=
        (hS_diff s (abs_le.mp hso) ρ ⟨hρ.1, by linarith [hρ.2]⟩).trans
          (mul_le_mul_of_nonneg_left hρa hB1_pos.le)
      have hl0 := mul_nonneg (hχs_01 s).1 (hχr_01 ρ).1
      have hl1 : lam (s, ρ) ≤ 1 := by
        calc χ_s s * χ_r ρ ≤ 1 * 1 := mul_le_mul (hχs_01 s).2 (hχr_01 ρ).2 (hχr_01 ρ).1 zero_le_one
          _ = 1 := one_mul 1
      have hab : |lam (s, ρ) * (S (s, ρ) - s)| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_nonneg hl0]
        calc lam (s, ρ) * |S (s, ρ) - s| ≤ 1 * (B₁ * ε) := mul_le_mul hl1 hd (abs_nonneg _) zero_le_one
          _ = B₁ * ε := one_mul _
          _ ≤ 1 / 8 := hε_wrap
      dsimp only [S_b]
      constructor <;> linarith [(abs_le.mp hso).1, (abs_le.mp hso).2, (abs_le.mp hab).1, (abs_le.mp hab).2]
    · rw [hSb_id_s s ρ (not_le.mp hso).le]; exact hs
  -- `DiffeoOn Ψ closedUnitDisk`:
  have hΨ_diffeo : DiffeoOn Ψ closedUnitDisk := by
    refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
    · have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
      by_cases hlo : ‖z‖ < 1 - ε
      · refine (LocalDiffeoAt.id z).congrNear ?_
        filter_upwards [Metric.ball_mem_nhds z (show 0 < (1 - ε) - ‖z‖ by linarith)] with x hx
        exact hΨ_id_lo x (by have := norm_sub_norm_le x z; rw [mem_ball, dist_eq_norm] at hx; linarith)
      · push Not at hlo
        have hz_pos : 0 < ‖z‖ := by linarith
        set s := argumentLift (-1 / 2) (radialDirection z)
        have hs_mem : s ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := argumentLift_mem (-1 / 2) _
        by_cases hfar : s_out < |s|
        · refine (LocalDiffeoAt.id z).congrNear ?_
          rcases ne_or_eq (radialDirection z) (circleParam (-1 / 2)) with hav | hcut
          · have hcont_s : ContinuousAt (fun x : ℂ => |argumentLift (-1 / 2) (radialDirection x)|) z :=
              continuous_abs.continuousAt.comp
                ((SmoothAt.radialDirection_smoothAt (norm_pos_iff.mp hz_pos)).thenComp
                  (localDiffeoAt_argumentLift hav).smoothAt).continuousAt
            filter_upwards [continuous_id.continuousAt.eventually_ne (norm_pos_iff.mp hz_pos),
              hcont_s.eventually (Ioi_mem_nhds hfar)] with x hx0 hxs
            exact hΨ_id_far x hx0 hxs.le
          · -- Near `circleParam (-1/2)`, `|argumentLift (-1/2) (radialDirection x)| ≥ 3/8 > s_out`!
            have hcont_r : ContinuousAt (fun x : ℂ => (radialDirection x).val.re) z :=
              Complex.continuous_re.continuousAt.comp
                (((SmoothAt.radialDirection_smoothAt (norm_pos_iff.mp hz_pos)).thenComp
                  (SmoothAt.sphere_inclusion _)).continuousAt)
            have hre_neg : (radialDirection z).val.re = -1 := by
              rw [hcut, circleParam_val]
              have : ((2 * Real.pi * (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
                push_cast; ring
              rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
            filter_upwards [continuous_id.continuousAt.eventually_ne (norm_pos_iff.mp hz_pos),
              hcont_r.eventually (Iio_mem_nhds (show (radialDirection z).val.re < 0 by linarith))] with x hx0 hxr
            refine hΨ_id_far x hx0 ?_
            by_contra hlt; push Not at hlt
            have hval : (radialDirection x).val.re =
                Real.cos (2 * Real.pi * argumentLift (-1 / 2) (radialDirection x)) := by
              rw [← circleParam_argumentLift (-1 / 2) (radialDirection x), circleParam_val]
              simpa [Complex.ofReal_mul] using
                Complex.exp_ofReal_mul_I_re (2 * Real.pi * argumentLift (-1 / 2) (radialDirection x))
            have hcos_pos : 0 < Real.cos (2 * Real.pi * argumentLift (-1 / 2) (radialDirection x)) :=
              Real.cos_pos_of_mem_Ioo ⟨by nlinarith [(abs_lt.mp hlt).1, Real.pi_pos],
                by nlinarith [(abs_lt.mp hlt).2, Real.pi_pos]⟩
            rw [hval] at hxr; linarith
        · push Not at hfar
          have hpol_eq : polC (s, ‖z‖) = z := by
            change ‖z‖ • (circleParam s).val = z; rw [circleParam_argumentLift, scale_radialDirection]
          have hsm_sr := hSRb_sm (s, ‖z‖) (by linarith)
          have h1s : HasDerivAt (fun u => S_b (u, ‖z‖)) (deriv (fun u => S_b (u, ‖z‖)) s) s :=
            (((SmoothAt.id s |>.mk (SmoothAt.const s ‖z‖)).thenComp hsm_sr).thenComp
              (SmoothAt.fst _)).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
          have h1r : HasDerivAt (fun r => S_b (s, r)) (deriv (fun r => S_b (s, r)) ‖z‖) ‖z‖ :=
            (((SmoothAt.const ‖z‖ s |>.mk (SmoothAt.id ‖z‖)).thenComp hsm_sr).thenComp
              (SmoothAt.fst _)).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
          have h2s : HasDerivAt (fun u => R_b (u, ‖z‖)) (deriv (fun u => R_b (u, ‖z‖)) s) s :=
            (((SmoothAt.id s |>.mk (SmoothAt.const s ‖z‖)).thenComp hsm_sr).thenComp
              (SmoothAt.snd _)).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
          have h2r : HasDerivAt (fun r => R_b (s, r)) (deriv (fun r => R_b (s, r)) ‖z‖) ‖z‖ :=
            (((SmoothAt.const ‖z‖ s |>.mk (SmoothAt.id ‖z‖)).thenComp hsm_sr).thenComp
              (SmoothAt.snd _)).contDiffAt.differentiableAt (by simp) |>.hasDerivAt
          have hpb := hpd s ‖z‖ ⟨hlo, by linarith⟩
          have hdet_pos : 0 < deriv (fun u => S_b (u, ‖z‖)) s * deriv (fun r => R_b (s, r)) ‖z‖ -
              deriv (fun r => S_b (s, r)) ‖z‖ * deriv (fun u => R_b (u, ‖z‖)) s := by
            have hcross : |deriv (fun r => S_b (s, r)) ‖z‖ * deriv (fun u => R_b (u, ‖z‖)) s| ≤
                c_min / 4 := by
              rw [abs_mul]
              calc |deriv (fun r => S_b (s, r)) ‖z‖| * |deriv (fun u => R_b (u, ‖z‖)) s|
                  ≤ K_S * (c_min / (4 * K_S)) := mul_le_mul hpb.2.1 hpb.2.2.2 (abs_nonneg _) hKS_pos.le
                _ = c_min / 4 := by field_simp [hKS_pos.ne']
            nlinarith [hpb.1, hpb.2.2.1, (abs_le.mp hcross).2]
          have hF_ld : LocalDiffeoAt (fun q => (S_b q, R_b q)) (s, ‖z‖) :=
            fs_localDiffeoAt_prod_real hsm_sr h1s h1r h2s h2r hdet_pos.ne'
          have hcomp_ld : LocalDiffeoAt (Ψ ∘ polC) (s, ‖z‖) := by
            refine (hF_ld.join (hpolC_ld (hRb_pos s ‖z‖ ⟨hlo, by linarith⟩))).congrNear ?_
            filter_upwards [continuous_snd.continuousAt.eventually (Ioi_mem_nhds hz_pos),
              continuous_fst.continuousAt.eventually (Ioo_mem_nhds
                (show (-1 / 2 : ℝ) < s by linarith [(abs_le.mp hfar).1])
                (show s < -1 / 2 + 1 by linarith [(abs_le.mp hfar).2]))] with q hqr hqs
            have hqne : polC q ≠ 0 := smul_ne_zero hqr.ne' (unitSphere.ne _)
            have hqnm : ‖polC q‖ = q.2 := norm_fromPolar (q := (circleParam q.1, q.2)) hqr.le
            have hqdir : radialDirection (polC q) = circleParam q.1 :=
              radialDirection_fromPolar (q := (circleParam q.1, q.2)) hqr
            have hqarg : argumentLift (-1 / 2) (circleParam q.1) = q.1 :=
              argumentLift_circleParam ⟨hqs.1.le, hqs.2⟩
            change Ψ (polC q) = R_b q • (circleParam (S_b q)).val
            simp only [Ψ, hqne, ↓reduceIte, hqnm, hqdir, hqarg]
          obtain ⟨g, hg⟩ := (hpolC_ld hz_pos (s := s)).inverseGerms
          have hstep : LocalDiffeoAt ((Ψ ∘ polC) ∘ g) (polC (s, ‖z‖)) :=
            hg.flip.localDiffeoAt.join (by rw [hg.leftInverse_apply]; exact hcomp_ld)
          exact hpol_eq ▸ hstep.congrNear (hg.rightInverseNear.mono fun _ e => congrArg Ψ e.symm)
    · -- Global injectivity on `closedUnitDisk` via 1D MVT:
      have hnorm_Ψ : ∀ z ∈ closedUnitDisk, 1 - ε < ‖z‖ → 1 - ε < ‖Ψ z‖ := fun z hz hgt => by
        have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
        set s := argumentLift (-1 / 2) (radialDirection z)
        have hRgt : 1 - ε < R_b (s, ‖z‖) := by
          have hm : R_b (s, 1 - ε) < R_b (s, ‖z‖) :=
            hRb_mono s ⟨le_rfl, by linarith [hε_pos]⟩ ⟨hgt.le, by linarith [mem_closedUnitDisk_iff.mp hz, hε_pos]⟩ hgt
          rwa [hRb_id_r s (1 - ε) le_rfl] at hm
        simp only [Ψ, h0, ↓reduceIte, norm_smul, unitSphere.unit, mul_one]
        change 1 - ε < ‖R_b (s, ‖z‖)‖
        rwa [Real.norm_of_nonneg (by linarith [hε_8, hRgt])]
      by_cases h1 : ‖z₁‖ ≤ 1 - ε
      · by_cases h2 : ‖z₂‖ ≤ 1 - ε
        · rwa [hΨ_id_lo z₁ h1, hΨ_id_lo z₂ h2] at hEq
        · have := hnorm_Ψ z₂ hz₂ (not_le.mp h2)
          rw [← hEq, hΨ_id_lo z₁ h1] at this; linarith
      · by_cases h2 : ‖z₂‖ ≤ 1 - ε
        · have := hnorm_Ψ z₁ hz₁ (not_le.mp h1)
          rw [hEq, hΨ_id_lo z₂ h2] at this; linarith
        · push Not at h1 h2
          have hz1_ne : z₁ ≠ 0 := norm_pos_iff.mp (by linarith)
          have hz2_ne : z₂ ≠ 0 := norm_pos_iff.mp (by linarith)
          set s₁ := argumentLift (-1 / 2) (radialDirection z₁)
          set s₂ := argumentLift (-1 / 2) (radialDirection z₂)
          have hr1 : ‖z₁‖ ∈ Icc (1 - ε) (1 + ε / 2) := ⟨h1.le, by linarith [mem_closedUnitDisk_iff.mp hz₁]⟩
          have hr2 : ‖z₂‖ ∈ Icc (1 - ε) (1 + ε / 2) := ⟨h2.le, by linarith [mem_closedUnitDisk_iff.mp hz₂]⟩
          simp only [Ψ, hz1_ne, hz2_ne, ↓reduceIte] at hEq
          have hp := fromPolar_inj
            (q := (circleParam (S_b (s₁, ‖z₁‖)), R_b (s₁, ‖z₁‖)))
            (c := (circleParam (S_b (s₂, ‖z₂‖)), R_b (s₂, ‖z₂‖)))
            (hRb_pos s₁ ‖z₁‖ hr1) (hRb_pos s₂ ‖z₂‖ hr2) hEq
          have hS_eq : S_b (s₁, ‖z₁‖) = S_b (s₂, ‖z₂‖) :=
            circleParam_inj_Ico (-1 / 2)
              (hSb_range s₁ (argumentLift_mem _ _) ‖z₁‖ hr1)
              (hSb_range s₂ (argumentLift_mem _ _) ‖z₂‖ hr2) (congrArg Prod.fst hp)
          have hR_eq : R_b (s₁, ‖z₁‖) = R_b (s₂, ‖z₂‖) := congrArg Prod.snd hp
          have hs1_Icc : s₁ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
            ⟨(argumentLift_mem (-1 / 2) (radialDirection z₁)).1,
              by have := (argumentLift_mem (-1 / 2) (radialDirection z₁)).2; change s₁ < -1 / 2 + 1 at this; linarith⟩
          have hs2_Icc : s₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
            ⟨(argumentLift_mem (-1 / 2) (radialDirection z₂)).1,
              by have := (argumentLift_mem (-1 / 2) (radialDirection z₂)).2; change s₂ < -1 / 2 + 1 at this; linarith⟩
          have hds : (1 / 2 : ℝ) * |s₁ - s₂| ≤ K_S * |‖z₁‖ - ‖z₂‖| := by
            have hL : (1 / 2 : ℝ) * |s₁ - s₂| ≤ |S_b (s₁, ‖z₁‖) - S_b (s₂, ‖z₁‖)| :=
              fs_mvt_abs_ge (a := -1 / 2) (b := 1 / 2)
                (fun u _ => (((SmoothAt.id u |>.mk (SmoothAt.const u ‖z₁‖)).thenComp
                  (hSRb_sm (u, ‖z₁‖) (by linarith [hr1.2, hε_pos]))).thenComp (SmoothAt.fst _)).contDiffAt.differentiableAt (by simp))
                (fun u _ => (hpd u ‖z₁‖ hr1).1) hs1_Icc hs2_Icc
            have hR' : |S_b (s₂, ‖z₂‖) - S_b (s₂, ‖z₁‖)| ≤ K_S * |‖z₂‖ - ‖z₁‖| :=
              fs_mvt_abs_le (a := 1 - ε) (b := 1 + ε / 2) (by linarith [hε_pos])
                (fun x hx => (((SmoothAt.const x s₂ |>.mk (SmoothAt.id x)).thenComp
                  (hSRb_sm (s₂, x) (by linarith [hx.2, hε_pos]))).thenComp (SmoothAt.fst _)).contDiffAt.differentiableAt (by simp))
                (fun x hx => (hpd s₂ x hx).2.1) hr2 hr1
            rw [hS_eq] at hL; rw [abs_sub_comm ‖z₂‖] at hR'; exact hL.trans hR'
          have hdr : c_min * |‖z₁‖ - ‖z₂‖| ≤ (c_min / (4 * K_S)) * |s₁ - s₂| := by
            have hL : c_min * |‖z₁‖ - ‖z₂‖| ≤ |R_b (s₁, ‖z₁‖) - R_b (s₁, ‖z₂‖)| :=
              fs_mvt_abs_ge (a := 1 - ε) (b := 1 + ε / 2)
                (fun x hx => (((SmoothAt.const x s₁ |>.mk (SmoothAt.id x)).thenComp
                  (hSRb_sm (s₁, x) (by linarith [hx.2, hε_pos]))).thenComp (SmoothAt.snd _)).contDiffAt.differentiableAt (by simp))
                (fun x hx => (hpd s₁ x hx).2.2.1) hr1 hr2
            have hR' : |R_b (s₂, ‖z₂‖) - R_b (s₁, ‖z₂‖)| ≤ (c_min / (4 * K_S)) * |s₂ - s₁| :=
              fs_mvt_abs_le (a := -1 / 2) (b := 1 / 2) (by norm_num)
                (fun u _ => (((SmoothAt.id u |>.mk (SmoothAt.const u ‖z₂‖)).thenComp
                  (hSRb_sm (u, ‖z₂‖) (by linarith [hr2.2, hε_pos]))).thenComp (SmoothAt.snd _)).contDiffAt.differentiableAt (by simp))
                (fun u _ => (hpd u ‖z₂‖ hr2).2.2.2) hs2_Icc hs1_Icc
            rw [hR_eq] at hL; rw [abs_sub_comm s₂] at hR'; exact hL.trans hR'
          have hcomb : c_min * |‖z₁‖ - ‖z₂‖| ≤ (c_min / 2) * |‖z₁‖ - ‖z₂‖| := by
            calc c_min * |‖z₁‖ - ‖z₂‖|
                ≤ (c_min / (4 * K_S)) * (2 * K_S * |‖z₁‖ - ‖z₂‖|) :=
                  hdr.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              _ = (c_min / 2) * |‖z₁‖ - ‖z₂‖| := by field_simp [hKS_pos.ne']; ring
          have hn_eq : ‖z₁‖ = ‖z₂‖ := sub_eq_zero.mp (abs_eq_zero.mp
            (le_antisymm (by nlinarith [abs_nonneg (‖z₁‖ - ‖z₂‖)]) (abs_nonneg _)))
          have hs_eq : s₁ = s₂ := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by
            rw [hn_eq, sub_self, abs_zero, mul_zero] at hds; linarith) (abs_nonneg _)))
          have hdir_eq : radialDirection z₁ = radialDirection z₂ := by
            dsimp only [s₁, s₂] at hs_eq
            rw [← circleParam_argumentLift (-1 / 2) (radialDirection z₁),
                ← circleParam_argumentLift (-1 / 2) (radialDirection z₂), hs_eq]
          rw [← scale_radialDirection z₁, ← scale_radialDirection z₂, hn_eq, hdir_eq]
  have hΨ_maps_ball : MapsTo Ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    by_cases hlo : ‖z‖ ≤ 1 - ε
    · rw [hΨ_id_lo z hlo]; exact hz
    · push Not at hlo
      have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
      set s := argumentLift (-1 / 2) (radialDirection z)
      have hRlt : R_b (s, ‖z‖) < 1 := by
        have hm : R_b (s, ‖z‖) < R_b (s, 1) :=
          hRb_mono s ⟨hlo.le, by linarith [hz, hε_pos]⟩ ⟨by linarith [hε_pos], by linarith [hε_pos]⟩ hz
        rwa [hRb_bdy s] at hm
      have hRpos := hRb_pos s ‖z‖ ⟨hlo.le, by linarith [hz, hε_pos]⟩
      simp only [Ψ, h0, ↓reduceIte, norm_smul, unitSphere.unit, mul_one]
      change ‖R_b (s, ‖z‖)‖ < 1
      rwa [Real.norm_of_nonneg hRpos.le]
  have hΨ_bdy : ∀ v : unitCircle, Ψ v.val = v.val := fun v => by
    simp only [Ψ, unitSphere.ne v, ↓reduceIte, v.unit, radialDirection_at,
      hRb_bdy, hSb_bdy, one_smul, circleParam_argumentLift]
  have hΨ_maps_cl : MapsTo Ψ closedUnitDisk closedUnitDisk := fun z hz => by
    rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with h1 | hlt
    · have := hΨ_bdy ⟨z, mem_sphere_zero_iff_norm.mpr h1⟩; rw [mem_closedUnitDisk_iff, this, h1]
    · exact ball_subset_closedBall (hΨ_maps_ball (mem_ball_zero_iff.mpr hlt))
  refine ⟨d_star ∘ Ψ, ε / 2, half_pos hε_pos, by linarith,
    hΨ_diffeo.join hdstar_dif hΨ_maps_cl,
    fun v => by change d_star (Ψ v.val) = γ v; rw [hΨ_bdy v, hdstar_bdy v],
    fun z hz => hdstar_ray (Ψ z) (hΨ_maps_ball hz),
    fun s ρ hs hρ => ?_⟩
  have hρ_pos : 0 < ρ := by linarith [(abs_le.mp hρ).1]
  have hz_ne : ρ • (circleParam s).val ≠ 0 := smul_ne_zero hρ_pos.ne' (unitSphere.ne _)
  have hnm : ‖ρ • (circleParam s).val‖ = ρ := norm_fromPolar (q := (circleParam s, ρ)) hρ_pos.le
  have hdir : radialDirection (ρ • (circleParam s).val) = circleParam s :=
    radialDirection_fromPolar (q := (circleParam s, ρ)) hρ_pos
  have harg : argumentLift (-1 / 2) (circleParam s) = s :=
    argumentLift_circleParam ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  have hlam1 : lam (s, ρ) = 1 := by
    dsimp only [lam]; rw [hχs_one s hs, hχr_one ρ (by linarith [(abs_le.mp hρ).1]), mul_one]
  change d_star (Ψ (ρ • (circleParam s).val)) = h_cyl (s, ρ)
  simp only [Ψ, hz_ne, ↓reduceIte, hnm, hdir, harg, S_b, R_b, hlam1, one_mul, add_sub_cancel]
  have hmem : (s, ρ) ∈ U_g := hbox1_sub ⟨abs_le.mp (hs.trans hsio.le),
    by linarith [(abs_le.mp hρ).1], by linarith [(abs_le.mp hρ).2]⟩
  have hRgt := (hη2_prop s (abs_le.mp (hs.trans hsio.le)) ρ
    ⟨by linarith [(abs_le.mp hρ).1], by linarith [(abs_le.mp hρ).2]⟩).2.2.1
  exact hR_dstar (s, ρ) (hUg_prop _ hmem).2.1 hRgt

end CollarBlend

#print axioms fs_continuousOn_clm_inverse
#print axioms fs_prescribe_wedge_germs
#print axioms fs_exists_towerStage_with_secondDisks
#print axioms fs_localDiffeoAt_prod_real
#print axioms fs_exists_collarBlended_starDisk

end Poincare4DModern.Core
