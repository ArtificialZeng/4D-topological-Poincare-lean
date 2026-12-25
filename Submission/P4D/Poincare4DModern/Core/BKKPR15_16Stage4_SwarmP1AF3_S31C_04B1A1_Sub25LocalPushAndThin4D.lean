import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B1A1: Localized Scale-1 Push, Single-Step Constant-Inner Thinning & Base-Slab Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1A1_Sub25LocalPushAndThin4D`)

Analytic and differential-topological primitives feeding Piece 1 (`S31CSub25DualSpherePiece`) of
`ChildB` (`S31C_04B0_Sub25ChildBAssembly4D`):

1. **Section 1 (`S31COpenImageAndInj`)**:
   - `s31c_isOpen_image_of_bij_fderiv` and `s31c_isOpen_disc_interior_framing`: open-mapping /
     interior-framing openness for regular 4D immersions;
   - `s31c_exists_open_inj_nhds_of_compact`: compact-to-open injectivity neighborhood for regular
     smooth maps `Euc4 → M` injective on compact `K`;
   - `s31c_exists_sphere_normalShrink_in_open`: shrinks a regular `CInfFramedSphere`'s normal fiber
     into any open neighborhood `U_ok ⊇ Set.range S.core` while keeping `S.core` pointwise fixed;
   - `s31c_modelExactNeck_open_snd_gt` and `s31c_modelExactNeck_injOn`: strict second-factor norm
     bound `‖z₂‖ > 63 / 64` on `{|u 2| < 1/2}` and global injectivity of `swarmBlendNeckShifted (1/16)`
     on `swarmContractionNeck`.
2. **Section 2 (`S31CLocalScale1Push`)**:
   - `s31cLocalScale1` and `s31cLocalChartPush`: localized first-factor contraction
     `z ↦ ((1 - δ * χ z) • z₁, z₂)` matching `v0Scale1 δ` on `v0ModelNeckAndSlab`, preserving
     `euc4SndCLM` identically, and fixing any compact `K_fix` disjoint from `v0ModelNeckAndSlab`
     (in particular, the inner cap sheets `A_in`!) pointwise on an open neighborhood.
3. **Section 3 (`S31CSingleStepConstInnerThin`)**:
   - `s31c_exists_capB_constInner_thin`: single `thinHalfCollar_v5` step giving exact constant inner
     normal offset `±(ρ/2)` on `{‖u‖ ≤ 1/2 - r₀}`, `‖z₂‖ < 63/128` on `{1/2 - r₀ ≤ ‖u‖ < 1/2}`,
     global `Z_ext` / `Z_ns` / `Z_MB_far` clearance, injectivity on `{1/2 - r_inj ≤ ‖u‖}`, and
     sheet separation between `{‖u‖ ≤ 1/2 - r_1}` and `{1/2 - r₀ ≤ ‖u‖ ≤ 1}`.
4. **Section 4 (`S31CBaseSlabDisjOuterSlab`)**:
   - `s31c_baseSlab_disj_outerSlab`: proves via `Module.finrank` (3D outer slab cannot lie inside a
     2D graph `u = a_k v`) that the straightened Stage-1 retained-base slab `F₀(closedBall 0 1 × closedBall 0 (1 + 2*ε_max))`
     is 100% disjoint from `C.scaledEmbed '' v0ModelOuterSlab` (hence from `v0ModelBdySlab`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Open Image, Compact-to-Open Injectivity, Normal Shrink & Model Neck Injectivity -/

section S31COpenImageAndInj

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- A `ContMDiffOn ∞` map `f : Euc4 → M` with bijective `fderiv` at every point of open `U` maps
`U` to an open subset of `M` (and is locally injective on `U`). -/
lemma s31c_isOpen_image_and_locInj_of_bij_fderiv
    {f : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    IsOpen (f '' U) ∧ ∀ z ∈ U, ∃ V ∈ 𝓝 z, V ⊆ U ∧ Set.InjOn f V := by
  have hAt : ∀ z ∈ U, ∃ V ∈ 𝓝 z, V ⊆ U ∧ Set.InjOn f V ∧ f '' V ∈ 𝓝 (f z) := by
    intro z hz
    let e := chartAt Euc4 (f z)
    have hfz_src : f z ∈ e.source := mem_chart_source Euc4 (f z)
    have hU0_open : IsOpen (U ∩ f ⁻¹' e.source) :=
      hf_cd.continuousOn.isOpen_inter_preimage hU e.open_source
    have hz_U0 : z ∈ U ∩ f ⁻¹' e.source := ⟨hz, hfz_src⟩
    have hcomp_cd : ContDiffAt ℝ ∞ (e ∘ f) z := by
      have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (f z) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z)) hfz_src
      exact contMDiffAt_iff_contDiffAt.mp (he_cd.comp z (hf_cd.contMDiffAt (hU.mem_nhds hz)))
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ f) z).toLinearMap (hf_bij z hz)).toContinuousLinearEquiv
    have hL : HasFDerivAt (e ∘ f) (L : Euc4 →L[ℝ] Euc4) z := by
      have hEq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ f) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hcomp_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_cd.toOpenPartialHomeomorph (e ∘ f) hL (by simp)
    have hz_src : z ∈ ph.source := hcomp_cd.mem_toOpenPartialHomeomorph_source hL (by simp)
    have hph_coe : ∀ w, ph w = e (f w) := fun w =>
      congrFun (hcomp_cd.toOpenPartialHomeomorph_coe hL (by simp)) w
    let V : Set Euc4 := (U ∩ f ⁻¹' e.source) ∩ ph.source
    have hV_open : IsOpen V := hU0_open.inter ph.open_source
    have hz_V : z ∈ V := ⟨hz_U0, hz_src⟩
    have hV_sub_U : V ⊆ U := fun _ hw => hw.1.1
    have hV_inj : Set.InjOn f V := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hphEq : ph w₁ = ph w₂ := by rw [hph_coe, hph_coe, hEq]
      exact ph.injOn hw₁.2 hw₂.2 hphEq
    have hIm_nhds : f '' V ∈ 𝓝 (f z) := by
      have hphV_open : IsOpen (ph '' V) := ph.isOpen_image_of_subset_source hV_open Set.inter_subset_right
      have hphV_sub_tgt : ph '' V ⊆ e.target := by
        rintro _ ⟨w, hw, rfl⟩
        rw [hph_coe w]; exact e.map_source hw.1.2
      have hImg_eq : e.symm '' (ph '' V) = f '' V := by
        ext x; constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w, hw, by rw [hph_coe w, e.left_inv hw.1.2]⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨ph w, ⟨w, hw, rfl⟩, by rw [hph_coe w, e.left_inv hw.1.2]⟩
      have hOpen_fV : IsOpen (f '' V) := by
        rw [← hImg_eq]
        exact e.symm.isOpen_image_of_subset_source hphV_open hphV_sub_tgt
      exact hOpen_fV.mem_nhds ⟨z, hz_V, rfl⟩
    exact ⟨V, hV_open.mem_nhds hz_V, hV_sub_U, hV_inj, hIm_nhds⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun x hx => ?_, fun z hz => ?_⟩
  · rcases hx with ⟨z, hz, rfl⟩
    obtain ⟨V, -, hVU, -, hIm⟩ := hAt z hz
    exact Filter.mem_of_superset hIm (Set.image_mono hVU)
  · obtain ⟨V, hVz, hVU, hVinj, -⟩ := hAt z hz
    exact ⟨V, hVz, hVU, hVinj⟩

/-- The interior 4D framing `C.disc.framing '' {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}` of any `SmoothCap4D`
is open in `M`. -/
lemma s31c_isOpen_cap_interior_framing
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) :
    IsOpen (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 ∧ ‖(p.2 : Euc 2)‖ < 1}) := by
  let U : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1)
  have hU_open : IsOpen U := by
    have hEq : U = euc4ToEuc2Prod ⁻¹' (Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using huv
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage euc4ToEuc2Prod_contDiff.continuous
  have hIm_eq : C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 ∧ ‖(p.2 : Euc 2)‖ < 1} =
      C.disc.extMap '' U := by
    ext x; constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩, rfl⟩,
        C.disc.extMap_eq p⟩
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      let p : StandardHandle :=
        (⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hu).le⟩,
         ⟨v, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hv).le⟩)
      exact ⟨p, ⟨mem_ball_zero_iff.mp hu, mem_ball_zero_iff.mp hv⟩, (C.disc.extMap_eq p).symm⟩
  rw [hIm_eq]
  refine (s31c_isOpen_image_and_locInj_of_bij_fderiv hU_open C.disc.contMDiff_extMap.contMDiffOn ?_).1
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  let p : StandardHandle :=
    (⟨u, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hu).le⟩,
     ⟨v, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hv).le⟩)
  exact C.bij_fderiv p

/-- **Compact-to-Open Injectivity Neighborhood (`s31c_exists_open_inj_nhds_of_compact`)**:
If `f : Euc4 → M` is `ContMDiffOn ∞` with bijective `fderiv` on open `U`, and injective on compact
`K ⊆ U`, then there exists an open neighborhood `V` with `K ⊆ V ⊆ U` on which `f` is injective. -/
lemma s31c_exists_open_inj_nhds_of_compact
    {f : Euc4 → M} {U K : Set Euc4} (hU : IsOpen U) (hK_cpt : IsCompact K) (hKU : K ⊆ U)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z))
    (hf_inj : Set.InjOn f K) :
    ∃ V : Set Euc4, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ Set.InjOn f V := by
  have hLocInj := (s31c_isOpen_image_and_locInj_of_bij_fderiv hU hf_cd hf_bij).2
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hK_cpt.exists_thickening_subset_open hU hKU
  by_contra hNo
  have hBad : ∀ n : ℕ, ∃ x y : Euc4,
      x ∈ Metric.thickening (r₀ / (n + 2 : ℝ)) K ∧
      y ∈ Metric.thickening (r₀ / (n + 2 : ℝ)) K ∧
      x ≠ y ∧ f x = f y := by
    intro n
    have hrn_pos : 0 < r₀ / (n + 2 : ℝ) := div_pos hr₀_pos (by positivity)
    have hrn_le : r₀ / (n + 2 : ℝ) ≤ r₀ :=
      div_le_self hr₀_pos.le (by linarith : (1 : ℝ) ≤ n + 2)
    have hV_sub : Metric.thickening (r₀ / (n + 2 : ℝ)) K ⊆ U :=
      (Metric.thickening_mono hrn_le K).trans hr₀_sub
    by_contra hNone
    apply hNo
    refine ⟨Metric.thickening (r₀ / (n + 2 : ℝ)) K, Metric.isOpen_thickening,
      Metric.self_subset_thickening hrn_pos K, hV_sub, fun x hx y hy hEq => ?_⟩
    by_contra hne
    exact hNone ⟨x, y, hx, hy, hne, hEq⟩
  choose x y hx hy hne hfeq using hBad
  -- Extract points `kx n, ky n ∈ K` with `dist (x n) (kx n) < r₀ / (n + 2)`
  have hkx : ∀ n, ∃ a ∈ K, dist (x n) a < r₀ / (n + 2 : ℝ) := fun n =>
    Metric.mem_thickening_iff.mp (hx n)
  have hky : ∀ n, ∃ b ∈ K, dist (y n) b < r₀ / (n + 2 : ℝ) := fun n =>
    Metric.mem_thickening_iff.mp (hy n)
  choose kx hkxK hkx_d using hkx
  choose ky hkyK hky_d using hky
  obtain ⟨⟨a, b⟩, ⟨haK, hbK⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hK_cpt.prod hK_cpt).tendsto_subseq (x := fun n => (kx n, ky n)) fun n => ⟨hkxK n, hkyK n⟩
  have hlim_zero : Tendsto (fun n : ℕ => r₀ / ((φ n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (φ n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa using tendsto_const_nhds.div_atTop h1
  have hx_lim : Tendsto (fun n => x (φ n)) atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop] at hlim_zero ⊢
    have hka := Metric.tendsto_atTop.mp (continuous_fst.continuousAt.tendsto.comp hφ_lim)
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hka (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hlim_zero (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : dist (x (φ n)) (kx (φ n)) < ε / 2 := by
      have hlt := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr₀_pos (by positivity))] at hlt
      exact (hkx_d (φ n)).trans hlt
    have h2 : dist (kx (φ n)) a < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
    linarith [dist_triangle (x (φ n)) (kx (φ n)) a]
  have hy_lim : Tendsto (fun n => y (φ n)) atTop (𝓝 b) := by
    rw [Metric.tendsto_atTop] at hlim_zero ⊢
    have hkb := Metric.tendsto_atTop.mp (continuous_snd.continuousAt.tendsto.comp hφ_lim)
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hkb (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hlim_zero (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : dist (y (φ n)) (ky (φ n)) < ε / 2 := by
      have hlt := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr₀_pos (by positivity))] at hlt
      exact (hky_d (φ n)).trans hlt
    have h2 : dist (ky (φ n)) b < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
    linarith [dist_triangle (y (φ n)) (ky (φ n)) b]
  have hfa : Tendsto (fun n => f (x (φ n))) atTop (𝓝 (f a)) :=
    (hf_cd.continuousOn.continuousAt (hU.mem_nhds (hKU haK))).tendsto.comp hx_lim
  have hfb : Tendsto (fun n => f (y (φ n))) atTop (𝓝 (f b)) :=
    (hf_cd.continuousOn.continuousAt (hU.mem_nhds (hKU hbK))).tendsto.comp hy_lim
  have hfab : f a = f b := tendsto_nhds_unique hfa (by simpa [hfeq] using hfb)
  have hab : a = b := hf_inj haK hbK hfab
  subst hab
  obtain ⟨V, hVa, -, hVinj⟩ := hLocInj a (hKU haK)
  have hev_x : ∀ᶠ n in atTop, x (φ n) ∈ V := hx_lim.eventually hVa
  have hev_y : ∀ᶠ n in atTop, y (φ n) ∈ V := hy_lim.eventually hVa
  obtain ⟨n, hxn, hyn⟩ := (hev_x.and hev_y).exists
  exact hne (φ n) (hVinj hxn hyn (hfeq (φ n)))

/-- Normal-fiber shrinking of a regular `CInfFramedSphere` into any open neighborhood `U_ok`
containing its 2D core `Set.range S.core`, preserving `S.core`, `S.extMap (·, 0)`, and regularity. -/
lemma s31c_exists_sphere_normalShrink_in_open
    {K_obs : Set M} (S : CInfFramedSphere M K_obs)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.framing (y, v)) ∘ sphereLocalFramedMap4D S y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {U_ok : Set M} (hU_open : IsOpen U_ok) (hCore_sub : Set.range S.core ⊆ U_ok) :
    ∃ S' : CInfFramedSphere M K_obs,
      (∀ q : SphereS2, S'.core q = S.core q) ∧
      (∀ q : SphereS2, S'.extMap (q.1, 0) = S.extMap (q.1, 0)) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (S'.framing (y, v)) ∘ sphereLocalFramedMap4D S' y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      Set.range S'.framing ⊆ U_ok := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let G : ℝ × (SphereS2 × ClosedD2) → M := fun p => S.extMap (p.2.1.1, p.1 • p.2.2.1)
  have hG_cont : Continuous G :=
    S.contMDiff_extMap.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  have hSlice : ({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set (SphereS2 × ClosedD2)) ⊆ G ⁻¹' U_ok := by
    rintro ⟨s, ⟨q, v⟩⟩ ⟨hs, _⟩
    rcases Set.mem_singleton_iff.mp hs with rfl
    change S.extMap (q.1, (0 : ℝ) • v.1) ∈ U_ok
    rw [zero_smul]
    have h0 : S.extMap (q.1, (0 : Euc 2)) = S.core q :=
      S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩
    rw [h0]; exact hCore_sub ⟨q, rfl⟩
  obtain ⟨U_s, V_qv, hUs_open, _, h0_Us, hUniv_V, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hU_open.preimage hG_cont) hSlice
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hUs_open 0 (h0_Us rfl)
  let s_v : ℝ := min 1 (ε / 2)
  have hsv_pos : 0 < s_v := lt_min zero_lt_one (half_pos hε)
  have hsv_le1 : s_v ≤ 1 := min_le_left _ _
  have hsv_Us : s_v ∈ U_s := hε_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsv_pos]
    have : s_v ≤ ε / 2 := min_le_right _ _
    linarith)
  obtain ⟨S', hS'_fr, hS'_reg⟩ := exists_regular_sphere_normal_reparam_M S
    (swarmNormalScale2D s_v hsv_pos) (swarmNormalScale2D_mapsTo_closedD2 hsv_pos hsv_le1) hReg
  have hS'_core : ∀ q : SphereS2, S'.core q = S.core q := fun q => by
    change S'.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = S.core q
    rw [hS'_fr]
    change S.framing (q, ⟨(swarmNormalScale2D s_v hsv_pos).toEquiv 0, _⟩) = S.core q
    simp [swarmNormalScale2D, smul_zero]; rfl
  have hS'_ext0 : ∀ q : SphereS2, S'.extMap (q.1, 0) = S.extMap (q.1, 0) := fun q =>
    (S'.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩).trans
      ((hS'_core q).trans (S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩).symm)
  refine ⟨S', hS'_core, hS'_ext0, hS'_reg, ?_⟩
  rintro _ ⟨⟨q, v⟩, rfl⟩
  have hfr_eq : S'.framing (q, v) = G (s_v, (q, v)) := by
    rw [hS'_fr, ← S.extMap_eq]; rfl
  rw [hfr_eq]
  exact hProd (Set.mk_mem_prod hsv_Us (hUniv_V trivial))

/-- Strict second-factor norm bound on the open contraction neck `{|u 2| < 1/2}`:
`63 / 64 < ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖`. -/
lemma s31c_modelExactNeck_open_snd_gt {u : SphereS2} (hu : |u.1 2| < 1 / 2) :
    63 / 64 < ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ := by
  have hfst_snd := v0ModelExactNeck_fst_snd (u := u) hu.le
  rw [hfst_snd.2.2.1]
  change 63 / 64 < swarmR2 (u.1 2)
  set s := u.1 2
  by_cases hsq : s ^ 2 ≤ 235 / 1000
  · rw [swarmR2_eq_one hsq]; norm_num
  · push Not at hsq
    have hs_half_pos : swarmR2 (1 / 2) = 63 / 64 := by
      rw [swarmR2_eq_G (by norm_num)]; unfold swarmG
      have h34 : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
      rw [h34, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3ne]
    have hs_half_neg : swarmR2 (-(1 / 2)) = 63 / 64 := by
      rw [swarmR2_eq_G (by norm_num)]; unfold swarmG
      have h34 : (1 - (-(1 / 2 : ℝ)) ^ 2) = 3 / 4 := by norm_num
      rw [h34, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3ne]
    rcases lt_or_gt_of_ne (show s ≠ 0 by intro h0; rw [h0] at hsq; norm_num at hsq) with hneg | hpos
    · have hmono : StrictMonoOn swarmR2 (Set.Icc (-(1 / 2 : ℝ)) s) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (contDiffOn_swarmR2.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
          fun t ht => ?_
        rw [interior_Icc] at ht
        have ht_neg : t < 0 := by linarith [ht.2]
        have ht_sq : 235 / 1000 < t ^ 2 := by nlinarith [ht.2, hsq]
        exact (deriv_swarmR2_ne_zero_of_sq_gt ht_sq (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2 ht_neg
      have hs_gt : -(1 / 2 : ℝ) < s := (abs_lt.mp hu).1
      rw [← hs_half_neg]
      exact hmono ⟨le_rfl, hs_gt.le⟩ ⟨hs_gt.le, le_rfl⟩ hs_gt
    · have hanti : StrictAntiOn swarmR2 (Set.Icc s (1 / 2 : ℝ)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (contDiffOn_swarmR2.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
          fun t ht => ?_
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have ht_sq : 235 / 1000 < t ^ 2 := by nlinarith [ht.1, hsq]
        exact (deriv_swarmR2_ne_zero_of_sq_gt ht_sq (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1 ht_pos
      have hs_lt : s < 1 / 2 := (abs_lt.mp hu).2
      rw [← hs_half_pos]
      exact hanti ⟨le_rfl, hs_lt.le⟩ ⟨hs_lt.le, le_rfl⟩ hs_lt

/-- Global injectivity of `u ↦ swarmBlendNeckShifted (1 / 16) (u.1, 0)` on `swarmContractionNeck`. -/
lemma s31c_modelExactNeck_injOn :
    Set.InjOn (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) swarmContractionNeck := by
  intro u₁ hu₁ u₂ hu₂ hEq
  change swarmBlendNeckShifted (1 / 16) (u₁.1, 0) = swarmBlendNeckShifted (1 / 16) (u₂.1, 0) at hEq
  set s₁ := u₁.1 2
  set s₂ := u₂.1 2
  have h1 := v0ModelExactNeck_fst_snd hu₁
  have h2 := v0ModelExactNeck_fst_snd hu₂
  have hfst : swarmR1 s₁ • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₁)) torusBaseE0 =
      swarmR1 s₂ • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₂)) torusBaseE0 := by
    rw [← h1.1, ← h2.1, hEq]
  have hr1_eq : swarmR1 s₁ = swarmR1 s₂ := by
    have := congrArg (fun z => ‖euc4FstCLM z‖) hEq
    rwa [h1.2.1, h2.2.1] at this
  have hr1_pos : 0 < swarmR1 s₁ := by linarith [(swarmR1_bounds s₁).1]
  have hrot : rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₁)) torusBaseE0 =
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong s₂)) torusBaseE0 :=
    smul_right_injective (Euc 2) hr1_pos.ne' (by rwa [← hr1_eq] at hfst)
  have hcos : Real.cos (swarmShiftAngle (swarmThetaPreLong s₁)) =
      Real.cos (swarmShiftAngle (swarmThetaPreLong s₂)) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hrot
  have hsin : Real.sin (swarmShiftAngle (swarmThetaPreLong s₁)) =
      Real.sin (swarmShiftAngle (swarmThetaPreLong s₂)) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hrot
  have hth_eq : swarmThetaPreLong s₁ = swarmThetaPreLong s₂ := by
    set α₁ := swarmShiftAngle (swarmThetaPreLong s₁)
    set α₂ := swarmShiftAngle (swarmThetaPreLong s₂)
    have hdiff_cos : Real.cos (α₁ - α₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq α₂
    -- Bound `|α₁ - α₂| < 2 * π` using `swarmThetaPreLong_bounds`!
    have hlo_sh : swarmShiftAngle (1 / 16) - 2 * Real.pi ≤ α₁ ∧
        swarmShiftAngle (1 / 16) - 2 * Real.pi ≤ α₂ := by
      have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
        have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi); rw [sub_add_cancel] at h; linarith
      rw [← hper]
      exact ⟨strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₁).1,
             strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₂).1⟩
    have hhi_sh : α₁ ≤ swarmShiftAngle (-(1 / 16)) ∧ α₂ ≤ swarmShiftAngle (-(1 / 16)) :=
      ⟨strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₁).2,
       strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s₂).2⟩
    have hlt_ord : swarmShiftAngle (-(1 / 16)) < swarmShiftAngle (1 / 16) :=
      strictMono_swarmShiftAngle (by norm_num)
    have hdiff_lt : |α₁ - α₂| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith
    have hα_eq : α₁ = α₂ := by
      by_contra hne
      have hhalf_pos : 0 < |α₁ - α₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      have hhalf_lt : |α₁ - α₂| / 2 < Real.pi := by linarith
      have hsin_pos : 0 < Real.sin (|α₁ - α₂| / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
      have hcos_abs : Real.cos (2 * (|α₁ - α₂| / 2)) = 1 := by
        rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_abs]; exact hdiff_cos
      rw [Real.cos_two_mul'] at hcos_abs
      nlinarith [Real.cos_sq_add_sin_sq (|α₁ - α₂| / 2), hcos_abs, hsin_pos]
    exact strictMono_swarmShiftAngle.injective hα_eq
  -- Deduce `s₁ = s₂` from `swarmThetaPreLong s₁ = swarmThetaPreLong s₂` + `swarmR2 s₁ = swarmR2 s₂`
  have hs_eq : s₁ = s₂ := by
    have hanti_th : StrictAntiOn swarmThetaPreLong (Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_swarmThetaPreLong.continuous.continuousOn
        fun t ht => by rw [interior_Icc] at ht; exact deriv_swarmThetaPreLong_neg (abs_lt.mpr ht)
    have hr2_eq : swarmR2 s₁ = swarmR2 s₂ := by
      have := congrArg (fun z => ‖euc4SndCLM z‖) hEq
      rwa [h1.2.2.1, h2.2.2.1] at this
    by_cases h1in : |s₁| < 495 / 1000
    · have h2in : |s₂| < 495 / 1000 := by
        by_contra h2out; push Not at h2out
        rcases le_abs.mp h2out with h2p | h2n
        · have hth2 : swarmThetaPreLong s₂ = swarmThetaPreLong (495 / 1000) := by
            rw [swarmThetaPreLong_eq_pos h2p, swarmThetaPreLong_eq_pos le_rfl]
          have hlt := hanti_th (abs_le.mp h1in.le) ⟨by norm_num, le_rfl⟩ (abs_lt.mp h1in).2
          linarith
        · have hth2 : swarmThetaPreLong s₂ = swarmThetaPreLong (-(495 / 1000)) := by
            rw [swarmThetaPreLong_eq_neg (by linarith), swarmThetaPreLong_eq_neg le_rfl]
          have hlt := hanti_th ⟨le_rfl, by norm_num⟩ (abs_le.mp h1in.le) (abs_lt.mp h1in).1
          linarith
      exact hanti_th.injOn (abs_le.mp h1in.le) (abs_le.mp h2in.le) hth_eq
    · push Not at h1in
      have h2out : 495 / 1000 ≤ |s₂| := by
        by_contra h2in; push Not at h2in
        rcases le_abs.mp h1in with h1p | h1n
        · have hth1 : swarmThetaPreLong s₁ = swarmThetaPreLong (495 / 1000) := by
            rw [swarmThetaPreLong_eq_pos h1p, swarmThetaPreLong_eq_pos le_rfl]
          have hlt := hanti_th (abs_le.mp h2in.le) ⟨by norm_num, le_rfl⟩ (abs_lt.mp h2in).2
          linarith
        · have hth1 : swarmThetaPreLong s₁ = swarmThetaPreLong (-(495 / 1000)) := by
            rw [swarmThetaPreLong_eq_neg (by linarith), swarmThetaPreLong_eq_neg le_rfl]
          have hlt := hanti_th ⟨le_rfl, by norm_num⟩ (abs_le.mp h2in.le) (abs_lt.mp h2in).1
          linarith
      rcases le_abs.mp h1in with h1p | h1n <;> rcases le_abs.mp h2out with h2p | h2n
      · have hanti_r2 : StrictAntiOn swarmR2 (Set.Icc (495 / 1000 : ℝ) (1 / 2)) :=
          strictAntiOn_of_deriv_neg (convex_Icc _ _)
            (contDiffOn_swarmR2.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
            fun t ht => by
              rw [interior_Icc] at ht
              exact (deriv_swarmR2_ne_zero_of_sq_gt (by nlinarith [ht.1])
                (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1 (by linarith [ht.1])
        exact hanti_r2.injOn ⟨h1p, (abs_le.mp hu₁).2⟩ ⟨h2p, (abs_le.mp hu₂).2⟩ hr2_eq
      · rw [swarmThetaPreLong_eq_pos h1p, swarmThetaPreLong_eq_neg (by linarith)] at hth_eq
        linarith [Real.two_le_pi]
      · rw [swarmThetaPreLong_eq_neg (by linarith), swarmThetaPreLong_eq_pos h2p] at hth_eq
        linarith [Real.two_le_pi]
      · have hmono_r2 : StrictMonoOn swarmR2 (Set.Icc (-(1 / 2 : ℝ)) (-(495 / 1000))) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (contDiffOn_swarmR2.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
            fun t ht => by
              rw [interior_Icc] at ht
              exact (deriv_swarmR2_ne_zero_of_sq_gt (by nlinarith [ht.2])
                (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2 (by linarith [ht.2])
        exact hmono_r2.injOn ⟨(abs_le.mp hu₁).1, by linarith⟩ ⟨(abs_le.mp hu₂).1, by linarith⟩ hr2_eq
  -- Deduce `swarmXY u₁.1 = swarmXY u₂.1` from `euc4SndCLM` equality!
  have hsnd_form (u : SphereS2) (hu : u ∈ swarmContractionNeck) :
      euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) =
        (swarmR2 (u.1 2) / ‖swarmXY u.1‖) • swarmAngleShift2D (swarmXY u.1) ∧
      0 < ‖swarmXY u.1‖ := by
    have hu_le : |u.1 2| ≤ 1 / 2 := hu
    have hs_sq : (u.1 2) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 2)]
    have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp u.2
      have hn : ‖u.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hxy_sq : ‖swarmXY u.1‖ ^ 2 = 1 - u.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
    have hxy_ge : (3 / 4 : ℝ) ≤ ‖swarmXY u.1‖ := by nlinarith [norm_nonneg (swarmXY u.1)]
    have hxy_pos : 0 < ‖swarmXY u.1‖ := by linarith
    have hxy_eq : ‖swarmXY u.1‖ = Real.sqrt (1 - u.1 2 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (swarmXY u.1)), hxy_sq]
    have hg_eq : (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY u.1‖ = swarmG (u.1 2) := by
      unfold swarmG; rw [hxy_eq]
    have hr1_pos' : 0 < swarmR1 (u.1 2) +
        (1 - Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
          Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64 := by
      rw [swarmClamp2D_eq_self (by simp)]; simp; linarith [(swarmR1_bounds (u.1 2)).1]
    have hr2_pos' : 0 < (1 - swarmBeta (u.1 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY u.1‖)) *
        ((1 - (Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
          Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64) / (63 / 64)) -
        (1 / 16 : ℝ) / 8 * swarmMu (u.1 2) * (swarmClamp2D 0) 0 := by
      rw [swarmClamp2D_eq_self (by simp), hg_eq]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
        show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num, mul_one]
      change 0 < swarmR2 (u.1 2); linarith [(swarmR2_bounds hu).1]
    have hpsi := swarmBlendNeckShifted_eq_psi_raw (1 / 16) (u.1, 0) hxy_ge hr1_pos' hr2_pos'
    refine ⟨?_, hxy_pos⟩
    rw [hpsi]
    dsimp only [swarmPsiShift, swarmBlendNeckRaw, euc4SndCLM]
    rw [swarmChiXY_eq_one hxy_ge, swarmClamp2D_eq_self (by simp), hg_eq]
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero,
      Real.sin_zero, sub_zero, show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num,
      one_mul, mul_one, add_sub_cancel]
    have hr2_ge63 : 63 / 64 ≤ 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) := (swarmR2_bounds hu).1
    exact swarmAngleShift2D_smul_pos (div_pos (by linarith) hxy_pos) _
  obtain ⟨hsnd1, hxy1_pos⟩ := hsnd_form u₁ hu₁
  obtain ⟨hsnd2, hxy2_pos⟩ := hsnd_form u₂ hu₂
  have hxy_norm_eq : ‖swarmXY u₁.1‖ = ‖swarmXY u₂.1‖ := by
    have hsq1 : ‖swarmXY u₁.1‖ ^ 2 = 1 - s₁ ^ 2 := by
      rw [norm_swarmXY_sq]
      have h := mem_sphere_zero_iff_norm.mp u₁.2
      have hn : ‖u₁.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simp only [Real.norm_eq_abs, sq_abs] at hn; linarith
    have hsq2 : ‖swarmXY u₂.1‖ ^ 2 = 1 - s₂ ^ 2 := by
      rw [norm_swarmXY_sq]
      have h := mem_sphere_zero_iff_norm.mp u₂.2
      have hn : ‖u₂.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simp only [Real.norm_eq_abs, sq_abs] at hn; linarith
    rw [hs_eq] at hsq1; nlinarith [norm_nonneg (swarmXY u₁.1), norm_nonneg (swarmXY u₂.1)]
  have hsnd_eq : (swarmR2 s₁ / ‖swarmXY u₁.1‖) • swarmAngleShift2D (swarmXY u₁.1) =
      (swarmR2 s₁ / ‖swarmXY u₁.1‖) • swarmAngleShift2D (swarmXY u₂.1) := by
    have h := congrArg euc4SndCLM hEq
    rw [hsnd1, hsnd2, show u₁.1 2 = s₁ from rfl, show u₂.1 2 = s₂ from rfl, ← hs_eq, ← hxy_norm_eq] at h
    exact h
  have hsc_pos : 0 < swarmR2 s₁ / ‖swarmXY u₁.1‖ :=
    div_pos (by linarith [(swarmR2_bounds hu₁).1]) hxy1_pos
  have hang_eq : swarmAngleShift2D (swarmXY u₁.1) = swarmAngleShift2D (swarmXY u₂.1) :=
    smul_right_injective (Euc 2) hsc_pos.ne' hsnd_eq
  have hxy_eq : swarmXY u₁.1 = swarmXY u₂.1 :=
    swarmAngleShift2D_injOn (norm_pos_iff.mp hxy1_pos) (norm_pos_iff.mp hxy2_pos) hang_eq
  apply Subtype.ext; ext i; fin_cases i
  · simpa [swarmXY] using congrArg (fun v : Euc 2 => v 0) hxy_eq
  · simpa [swarmXY] using congrArg (fun v : Euc 2 => v 1) hxy_eq
  · exact hs_eq

end S31COpenImageAndInj

/-! ## Section 2: Localized First-Factor Scale Diffeomorphism (`s31cLocalScale1`) -/

section S31CLocalScale1Push

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Localized first-factor perturbation `z ↦ (-(χ z) • z₁, 0)` for any cutoff `χ : Euc4 → ℝ`. -/
def s31cLocalPert (χ : Euc4 → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((-(χ z)) • euc4FstCLM z, 0)

/-- Localized first-factor contraction `z ↦ ((1 - δ * χ z) • z₁, z₂)`. -/
def s31cLocalScale1 (χ : Euc4 → ℝ) (δ : ℝ) (z : Euc4) : Euc4 :=
  z + δ • s31cLocalPert χ z

lemma contDiff_s31cLocalPert {χ : Euc4 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (s31cLocalPert χ) :=
  euc2ProdToEuc4CLM.contDiff.comp ((hχ.neg.smul euc4FstCLM.contDiff).prodMk contDiff_const)

lemma contDiff_s31cLocalScale1_joint {χ : Euc4 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc4 => s31cLocalScale1 χ p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.smul ((contDiff_s31cLocalPert hχ).comp contDiff_snd))

lemma s31cLocalScale1_zero (χ : Euc4 → ℝ) (z : Euc4) : s31cLocalScale1 χ 0 z = z := by
  simp [s31cLocalScale1]

lemma s31cLocalScale1_fst (χ : Euc4 → ℝ) (δ : ℝ) (z : Euc4) :
    euc4FstCLM (s31cLocalScale1 χ δ z) = (1 - δ * χ z) • euc4FstCLM z := by
  unfold s31cLocalScale1 s31cLocalPert
  rw [map_add, map_smul]
  have h1 : euc4FstCLM (euc2ProdToEuc4 ((-(χ z)) • euc4FstCLM z, 0)) = (-(χ z)) • euc4FstCLM z := by
    simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, smul_smul, sub_smul, one_smul]; module

lemma s31cLocalScale1_snd (χ : Euc4 → ℝ) (δ : ℝ) (z : Euc4) :
    euc4SndCLM (s31cLocalScale1 χ δ z) = euc4SndCLM z := by
  unfold s31cLocalScale1 s31cLocalPert
  rw [map_add, map_smul]
  have h2 : euc4SndCLM (euc2ProdToEuc4 ((-(χ z)) • euc4FstCLM z, 0)) = 0 := by
    simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h2, smul_zero, add_zero]

lemma s31cLocalScale1_eq_self_of_zero {χ : Euc4 → ℝ} (δ : ℝ) {z : Euc4} (hχ0 : χ z = 0) :
    s31cLocalScale1 χ δ z = z := by
  have hz0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  simp [s31cLocalScale1, s31cLocalPert, hχ0, hz0]

lemma s31cLocalScale1_eq_v0Scale1_of_one {χ : Euc4 → ℝ} (δ : ℝ) {z : Euc4}
    (hχ1 : χ z = 1) (hz2 : ‖z‖ ≤ 2) :
    s31cLocalScale1 χ δ z = v0Scale1 δ z := by
  have hfst : euc4FstCLM (s31cLocalScale1 χ δ z) = euc4FstCLM (v0Scale1 δ z) := by
    rw [s31cLocalScale1_fst, hχ1, mul_one, v0Scale1_fst_of_le2 δ hz2]
  have hsnd : euc4SndCLM (s31cLocalScale1 χ δ z) = euc4SndCLM (v0Scale1 δ z) := by
    rw [s31cLocalScale1_snd, v0Scale1_snd]
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod (s31cLocalScale1 χ δ z),
      ← euc2ProdToEuc4_euc4ToEuc2Prod (v0Scale1 δ z)]
  exact congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd)

lemma s31cLocalScale1_norm_le {χ : Euc4 → ℝ} (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : Euc4) :
    ‖s31cLocalScale1 χ δ z‖ ≤ ‖z‖ := by
  have hsq : ‖s31cLocalScale1 χ δ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [v0_euc4_norm_sq_split, v0_euc4_norm_sq_split, s31cLocalScale1_fst, s31cLocalScale1_snd]
    obtain ⟨h0, h1⟩ := hχ_bd z
    have hc0 : 0 ≤ 1 - δ * χ z := by nlinarith
    have hc1 : 1 - δ * χ z ≤ 1 := by nlinarith
    rw [norm_smul, Real.norm_of_nonneg hc0, mul_pow]
    have hcsq : (1 - δ * χ z) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖euc4FstCLM z‖]
  nlinarith [norm_nonneg (s31cLocalScale1 χ δ z), norm_nonneg z]

/-- Chart-lifted localized first-factor contraction `s31cLocalChartPush C χ δ`. -/
def s31cLocalChartPush (C : SmoothChart4D M K) (χ : Euc4 → ℝ) (δ : ℝ) (x : M) : M :=
  if x ∈ C.imgOpenBall then C.scaledEmbed (s31cLocalScale1 χ δ (v0ChartUnscale C x)) else x

lemma s31cLocalChartPush_zero (C : SmoothChart4D M K) (χ : Euc4 → ℝ) (x : M) :
    s31cLocalChartPush C χ 0 x = x := by
  unfold s31cLocalChartPush
  split_ifs with hx
  · rw [s31cLocalScale1_zero, v0Chart_scaledEmbed_unscale C hx]
  · rfl

lemma s31cLocalChartPush_scaledEmbed (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (χ : Euc4 → ℝ) (δ : ℝ) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4) :
    s31cLocalChartPush C χ δ (C.scaledEmbed z) = C.scaledEmbed (s31cLocalScale1 χ δ z) := by
  have hx : C.scaledEmbed z ∈ C.imgOpenBall := by
    refine ⟨C.scaledAffine z, ?_, rfl⟩
    rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp hz, C.scale_pos]
  simp only [s31cLocalChartPush, hx, ↓reduceIte, v0ChartUnscale_scaledEmbed C hR.le hz]

lemma s31cLocalChartPush_eq_self_outside (C : SmoothChart4D M K) (χ : Euc4 → ℝ)
    (hχ_out : ∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0) (δ : ℝ)
    {x : M} (hx : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :
    s31cLocalChartPush C χ δ x = x := by
  unfold s31cLocalChartPush
  split_ifs with hmem
  · have hge : 3 ≤ ‖v0ChartUnscale C x‖ := by
      by_contra hlt
      exact hx ⟨v0ChartUnscale C x, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le,
        v0Chart_scaledEmbed_unscale C hmem⟩
    rw [s31cLocalScale1_eq_self_of_zero δ (hχ_out _ hge), v0Chart_scaledEmbed_unscale C hmem]
  · rfl

lemma s31cLocalChartPush_eq_self_of_zero (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_out : ∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0) (δ : ℝ)
    {x : M} (hx : ∀ z ∈ Metric.closedBall (0 : Euc4) 3, C.scaledEmbed z = x → χ z = 0) :
    s31cLocalChartPush C χ δ x = x := by
  by_cases h3 : x ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
  · rcases h3 with ⟨z, hz, rfl⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hz
    rw [s31cLocalChartPush_scaledEmbed C hR χ δ hz4, s31cLocalScale1_eq_self_of_zero δ (hx z hz rfl)]
  · exact s31cLocalChartPush_eq_self_outside C χ hχ_out δ h3

lemma s31cLocalChartPush_continuousOn_Icc (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_out : ∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0) :
    ContinuousOn (fun p : ℝ × M => s31cLocalChartPush C χ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro ⟨δ, x⟩ ⟨hδ, _⟩
  have hK3_cl : IsClosed (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    ((isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      (C.scaledEmbed_continuousOn (by nlinarith [C.scale_pos] : 3 * C.scale ≤ C.radius))).isClosed
  by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  · have hU_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
      v0Chart_isOpen_scaledEmbed_ball C (by norm_num) hR.le
    have hU_sub : C.scaledEmbed '' Metric.ball (0 : Euc4) 4 ⊆ C.imgOpenBall := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨C.scaledAffine z, ?_, rfl⟩
      rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
    have hUn_cont : ContinuousAt (v0ChartUnscale C) x := by
      have hxs : x ∈ C.e.source := by
        rcases hU_sub hx with ⟨y, hy, rfl⟩
        exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hy))
      exact ((C.e.continuousOn_toFun.continuousAt (C.e.open_source.mem_nhds hxs)).sub continuousAt_const).const_smul C.scale⁻¹
    have hz_mem : v0ChartUnscale C x ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hx with ⟨z, hz, rfl⟩
      rwa [v0ChartUnscale_scaledEmbed C hR.le (Metric.ball_subset_closedBall hz)]
    have hz_scaled_mem : s31cLocalScale1 χ δ (v0ChartUnscale C x) ∈ Metric.ball (0 : Euc4) 4 := by
      rw [mem_ball_zero_iff]
      exact (s31cLocalScale1_norm_le hχ_bd hδ.1 hδ.2 _).trans_lt (mem_ball_zero_iff.mp hz_mem)
    have h1 : ContinuousAt (fun p : ℝ × M => s31cLocalScale1 χ p.1 (v0ChartUnscale C p.2)) (δ, x) :=
      ContinuousAt.comp (g := fun q : ℝ × Euc4 => s31cLocalScale1 χ q.1 q.2)
        (f := fun p : ℝ × M => (p.1, v0ChartUnscale C p.2))
        ((contDiff_s31cLocalScale1_joint hχ_cd).continuous.continuousAt)
        (continuousAt_fst.prodMk (ContinuousAt.comp (g := v0ChartUnscale C) (f := Prod.snd) hUn_cont continuousAt_snd))
    have hse_at : ContinuousAt C.scaledEmbed (s31cLocalScale1 χ δ (v0ChartUnscale C x)) :=
      (C.scaledEmbed_continuousOn hR.le).continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz_scaled_mem) Metric.ball_subset_closedBall)
    have hF_cont : ContinuousAt (fun p : ℝ × M =>
        C.scaledEmbed (s31cLocalScale1 χ p.1 (v0ChartUnscale C p.2))) (δ, x) :=
      ContinuousAt.comp (g := C.scaledEmbed)
        (f := fun p : ℝ × M => s31cLocalScale1 χ p.1 (v0ChartUnscale C p.2)) hse_at h1
    refine (hF_cont.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hx⟩] with p hp
    simp only [s31cLocalChartPush, hU_sub hp.2, ↓reduceIte]
  · refine (continuousAt_snd.congr ?_).continuousWithinAt
    have hnx : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hx ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4))) h3)
    filter_upwards [(isOpen_univ.prod hK3_cl.isOpen_compl).mem_nhds ⟨trivial, hnx⟩] with p hp
    exact (s31cLocalChartPush_eq_self_outside C χ hχ_out p.1 hp.2).symm

/-- Compact closed-obstacle clearance under `s31cLocalChartPush C χ δ`. -/
lemma s31cLocalChartPush_compact_avoids_closed (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_out : ∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0)
    {A Z : Set M} (hA_cpt : IsCompact A) (hZ_cl : IsClosed Z) (hDisj : Disjoint A Z) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₁ → Disjoint (s31cLocalChartPush C χ δ '' A) Z := by
  let S : Set (ℝ × M) := {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ A | s31cLocalChartPush C χ p.1 p.2 ∈ Z}
  have hS_cpt : IsCompact S := by
    have hcont : ContinuousOn (fun p : ℝ × M => s31cLocalChartPush C χ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ A) :=
      (s31cLocalChartPush_continuousOn_Icc C hR hχ_cd hχ_bd hχ_out).mono (Set.prod_mono Subset.rfl (subset_univ _))
    exact (isCompact_Icc.prod hA_cpt).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod hA_cpt.isClosed) hZ_cl)
      (fun _ hp => hp.1)
  by_cases hne : S.Nonempty
  · obtain ⟨pmin, hpmin, hmin⟩ := hS_cpt.exists_isMinOn hne continuous_fst.continuousOn
    have hp_pos : 0 < pmin.1 := by
      refine lt_of_le_of_ne hpmin.1.1.1 fun h0 => ?_
      have hZ : pmin.2 ∈ Z := by have := hpmin.2; rw [← h0, s31cLocalChartPush_zero] at this; exact this
      exact Set.disjoint_left.mp hDisj hpmin.1.2 hZ
    refine ⟨min 1 (pmin.1 / 2), lt_min zero_lt_one (half_pos hp_pos), min_le_left _ _,
      fun δ hδ0 hδle => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨a, haA, rfl⟩ hZ
    have hmem : (δ, a) ∈ S := ⟨⟨⟨hδ0, hδle.trans (min_le_left _ _)⟩, haA⟩, hZ⟩
    have hge := hmin hmem
    have hlt : δ < pmin.1 := lt_of_le_of_lt (hδle.trans (min_le_right _ _)) (by linarith)
    exact not_lt_of_ge hge hlt
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, le_rfl, fun δ hδ0 hδ1 => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨a, haA, rfl⟩ hZ
    have hmem : (δ, a) ∈ S := ⟨⟨⟨hδ0, hδ1⟩, haA⟩, hZ⟩
    rw [hne] at hmem; exact hmem

/-- **Localized First-Factor Contraction Builder (`s31c_exists_localScale1_cutoff_and_thresh`)**:
Given ANY compact `A_fix ⊆ M` disjoint from `C.scaledEmbed '' v0ModelNeckAndSlab`, constructs a
fixed `C^∞` cutoff `χ : Euc4 → ℝ` (`0 ≤ χ ≤ 1`, `χ = 1` on `v0ModelNeckAndSlab`, `χ = 0` outside
`Metric.ball 0 3` AND on an open neighborhood of `C.scaledEmbed ⁻¹' A_fix ∩ closedBall 0 3`) and
`δ_loc ∈ (0, 1/64]` such that for every `δ ∈ [0, δ_loc]`, `s31cLocalChartPush C χ δ` lifts to a
global `SmoothDiffeo4D M` fixing an open neighborhood of `A_fix` pointwise! -/
theorem s31c_exists_localScale1_cutoff_and_thresh
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {A_fix : Set M} (hAfix_cpt : IsCompact A_fix)
    (hDisj : Disjoint (C.scaledEmbed '' v0ModelNeckAndSlab) A_fix) :
    ∃ (χ : Euc4 → ℝ) (U_fix : Set M) (δ_loc : ℝ),
      ContDiff ℝ ∞ χ ∧
      (∀ z : Euc4, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ v0ModelNeckAndSlab, χ z = 1) ∧
      (∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0) ∧
      IsOpen U_fix ∧ A_fix ⊆ U_fix ∧
      (∀ δ : ℝ, ∀ x ∈ U_fix, s31cLocalChartPush C χ δ x = x) ∧
      0 < δ_loc ∧ δ_loc ≤ 1 / 64 ∧
      (∀ δ : ℝ, |δ| ≤ δ_loc →
        ∃ Ψ : SmoothDiffeo4D M, ∀ x : M, Ψ x = s31cLocalChartPush C χ δ x) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hNS_cpt : IsCompact v0ModelNeckAndSlab := by
    have h1 : IsCompact v0ModelExactNeck :=
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
        continuous_const).isCompact.image
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have h2 : IsCompact v0ModelOuterSlab :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
        swarmModelMeridianB.framing.continuous
    exact h1.union h2
  let K_pre : Set Euc4 := Metric.closedBall (0 : Euc4) 3 ∩ C.scaledEmbed ⁻¹' A_fix
  have hKpre_cl : IsClosed K_pre :=
    ((C.scaledEmbed_continuousOn hR.le).mono (Metric.closedBall_subset_closedBall (by norm_num))).preimage_isClosed_of_isClosed
      Metric.isClosed_closedBall hAfix_cpt.isClosed
  let U_ns : Set Euc4 := Metric.ball (0 : Euc4) (5 / 2) \ K_pre
  have hUns_open : IsOpen U_ns := Metric.isOpen_ball.sdiff hKpre_cl
  have hNS_sub_Uns : v0ModelNeckAndSlab ⊆ U_ns := fun z hz => by
    refine ⟨Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2) (v0ModelNeckAndSlab_subset_ball2 hz), ?_⟩
    rintro ⟨_, hzA⟩
    exact Set.disjoint_left.mp hDisj ⟨z, hz, rfl⟩ hzA
  -- Shrink `U_ns` slightly to a compactly-contained open set `W_ns` so `A_fix` gets an open neighborhood!
  obtain ⟨r_sep, hr_sep_pos, hr_sep_sub⟩ := hNS_cpt.exists_thickening_subset_open hUns_open hNS_sub_Uns
  let W_ns : Set Euc4 := Metric.thickening (r_sep / 2) v0ModelNeckAndSlab
  have hWns_open : IsOpen W_ns := Metric.isOpen_thickening
  have hNS_sub_Wns : v0ModelNeckAndSlab ⊆ W_ns := Metric.self_subset_thickening (half_pos hr_sep_pos) _
  have hClWns_sub : closure W_ns ⊆ U_ns :=
    (closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening).trans
      ((Metric.cthickening_subset_thickening' hr_sep_pos (half_lt_self hr_sep_pos) v0ModelNeckAndSlab).trans hr_sep_sub)
  have hClWns_cpt : IsCompact (closure W_ns) := by
    have hsub3 : closure W_ns ⊆ Metric.closedBall (0 : Euc4) 3 :=
      hClWns_sub.trans (Set.sdiff_subset.trans (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num))))
    exact (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset isClosed_closure hsub3
  obtain ⟨χ, hχ_cd, hχ_bd, hχ_one, hχ_zero⟩ :=
    exists_smooth_cutoff_between_compact_open hNS_cpt hWns_open hNS_sub_Wns
  have hχ_out3 : ∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0 := fun z hz =>
    hχ_zero z fun hW => by
      have hlt : ‖z‖ < 5 / 2 := mem_ball_zero_iff.mp (hClWns_sub (subset_closure hW)).1
      linarith
  let K_supp_M : Set M := C.scaledEmbed '' closure W_ns
  have hKsupp_cl : IsClosed K_supp_M :=
    (hClWns_cpt.image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR.le).mono
        (hClWns_sub.trans (Set.sdiff_subset.trans
          (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))))))).isClosed
  let U_fix : Set M := K_supp_Mᶜ
  have hUfix_open : IsOpen U_fix := hKsupp_cl.isOpen_compl
  have hAfix_sub_Ufix : A_fix ⊆ U_fix := fun x hx ⟨z, hz_cl, hzEq⟩ => by
    have hz_U := hClWns_sub hz_cl
    have hz3 : z ∈ Metric.closedBall (0 : Euc4) 3 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (5 / 2 : ℝ) ≤ 3) hz_U.1)
    exact hz_U.2 ⟨hz3, show C.scaledEmbed z ∈ A_fix by rwa [hzEq]⟩
  have hFix_Ufix : ∀ δ : ℝ, ∀ x ∈ U_fix, s31cLocalChartPush C χ δ x = x := fun δ x hx =>
    s31cLocalChartPush_eq_self_of_zero C hR hχ_out3 δ fun z _ hzEq =>
      hχ_zero z fun hW => hx ⟨z, subset_closure hW, hzEq⟩
  -- Banach contraction threshold `δ_loc ∈ (0, 1/64]`
  have hcont_fd : Continuous (fun z : Euc4 => ‖fderiv ℝ (s31cLocalPert χ) z‖) :=
    ((contDiff_s31cLocalPert hχ_cd).continuous_fderiv (by simp)).norm
  obtain ⟨zmax, -, hzmax⟩ := (isCompact_closedBall (0 : Euc4) 4).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hcont_fd.continuousOn
  let M_fd : ℝ := ‖fderiv ℝ (s31cLocalPert χ) zmax‖
  have hM_nn : 0 ≤ M_fd := norm_nonneg _
  have hfd_bd : ∀ z : Euc4, ‖fderiv ℝ (s31cLocalPert χ) z‖ ≤ M_fd := fun z => by
    by_cases hz : ‖z‖ ≤ 4
    · exact hzmax (mem_closedBall_zero_iff.mpr hz)
    · push Not at hz
      have hz0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hev : s31cLocalPert χ =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : (3 : ℝ) < ‖z‖)]
          with w hw
        simp [s31cLocalPert, hχ_out3 w (le_of_lt hw), hz0]
      rw [hev.fderiv_eq, fderiv_const_apply]; simp [hM_nn]
  let δ_loc : ℝ := min (1 / 64) (1 / (2 * (M_fd + 1)))
  have hδloc_pos : 0 < δ_loc := lt_min (by norm_num) (by positivity)
  have hδloc_le : δ_loc ≤ 1 / 64 := min_le_left _ _
  refine ⟨χ, U_fix, δ_loc, hχ_cd, hχ_bd, hχ_one, hχ_out3, hUfix_open, hAfix_sub_Ufix, hFix_Ufix,
    hδloc_pos, hδloc_le, fun δ hδ => ?_⟩
  let g : Euc4 → Euc4 := fun z => δ • s31cLocalPert χ z
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_s31cLocalPert hχ_cd).const_smul δ
  have hg_lip : ∀ z : Euc4, ‖fderiv ℝ g z‖ ≤ 1 / 2 := fun z => by
    have hfd : fderiv ℝ g z = δ • fderiv ℝ (s31cLocalPert χ) z :=
      (((contDiff_s31cLocalPert hχ_cd).differentiable (by simp) z).hasFDerivAt.const_smul δ).fderiv
    rw [hfd, norm_smul, Real.norm_eq_abs]
    have hδ_le2 : |δ| ≤ 1 / (2 * (M_fd + 1)) := hδ.trans (min_le_right _ _)
    have hmul : |δ| * ‖fderiv ℝ (s31cLocalPert χ) z‖ ≤ (1 / (2 * (M_fd + 1))) * M_fd :=
      mul_le_mul hδ_le2 (hfd_bd z) (norm_nonneg _) (by positivity)
    have hfrac : (1 / (2 * (M_fd + 1))) * M_fd ≤ 1 / 2 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M_fd + 1))]; linarith
    exact hmul.trans hfrac
  let ψ : SmoothEucDiffeo 4 := banachContractionDiffeoEuc g hg_cd hg_lip
  have hψ_eq : ∀ z : Euc4, ψ.toEquiv z = s31cLocalScale1 χ δ z := fun z => rfl
  let ch := OpenChart4D_A4.ofSmoothChart4D C hR
  have hΦ_inj : Set.InjOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (C.scaledEmbed_injOn hR.le).mono Metric.ball_subset_closedBall
  have hψ_id : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) (7 / 2) → ψ.toEquiv z = z := fun z hz => by
    rw [hψ_eq z]
    exact s31cLocalScale1_eq_self_of_zero δ (hχ_out3 z (by linarith [not_lt.mp (by simpa [mem_ball_zero_iff] using hz)]))
  obtain ⟨Ψ, hΨ_K, hΨ_out, -⟩ :=
    SwarmV5.exists_smoothDiffeo4D_of_compact_supported (Φ := C.scaledEmbed)
      Metric.isOpen_ball Metric.isOpen_ball (isCompact_closedBall (0 : Euc4) (7 / 2))
      Metric.ball_subset_closedBall (Metric.closedBall_subset_ball (by norm_num))
      ch.smooth_on ch.regular hΦ_inj ψ hψ_id
  refine ⟨Ψ, fun x => ?_⟩
  by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
  · rcases hx with ⟨z, hz, rfl⟩
    have hzK : z ∈ Metric.closedBall (0 : Euc4) (7 / 2) := Metric.ball_subset_closedBall hz
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hzK
    rw [hΨ_K z hzK, hψ_eq z, s31cLocalChartPush_scaledEmbed C hR χ δ hz4]
  · have hx3 : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hx (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) h3)
    rw [hΨ_out x hx, s31cLocalChartPush_eq_self_outside C χ hχ_out3 δ hx3]

end S31CLocalScale1Push

/-! ## Section 3: Single-Step Constant-Inner-Offset Half-Collar Thinning -/

section S31CSingleStepConstInnerThin

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

private lemma s31c_norm_pair0 (t : ℝ) : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ = |t| := by
  have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = |t| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2), abs_nonneg t]

/-- Canonical constant-offset normal vector `(±o, 0) : Euc 2` for Sheet `s : Bool`. -/
def s31cSheetOff (s : Bool) (o : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![if s then o else -o, 0]

lemma s31cSheetOff_norm (s : Bool) {o : ℝ} (ho : 0 ≤ o) : ‖s31cSheetOff s o‖ = o := by
  unfold s31cSheetOff; rw [s31c_norm_pair0]; cases s <;> simp [abs_of_nonneg ho]

/-- ClosedD2 version of `s31cSheetOff s o` for `0 ≤ o ≤ 1`. -/
def s31cSheetOffD (s : Bool) {o : ℝ} (ho0 : 0 ≤ o) (ho1 : o ≤ 1) : ClosedD2 :=
  ⟨s31cSheetOff s o, mem_closedBall_zero_iff.mpr (by rwa [s31cSheetOff_norm s ho0])⟩

set_option maxHeartbeats 600000 in
/-- **Single-Step Constant-Inner-Offset Half-Collar Thinning (`s31c_exists_capB_constInner_thin`)**:
Applies ONE `thinHalfCollar_v5` directly to `M_B` (no two-step composition!) so that:
- On `{‖u‖ ≤ 1/2 - r₀}`, BOTH contraction sheets `M_B'.disc.framing (u, swarmContractionOffset s)`
  equal the **exact constant parallel offset** `discOffsetCore4D M_B.disc (s31cSheetOff s (ρ / 2)) u.1`;
- On `{1/2 - r₀ ≤ ‖u‖ < 1/2}`, `M_B'.disc.framing (u, swarmContractionOffset s) ∈ C.scaledEmbed '' ball 0 2`
  with `‖euc4SndCLM‖ < 63 / 128`;
- `M_B.disc.framing` is globally injective on `{1/2 - r_inj ≤ ‖p.1‖}`, and `r₀ < r_1 / 2 ≤ r_inj / 4`;
- Both sheets avoid `Z_ext` everywhere, `{‖u‖ ≤ 1/2 - r₀}` avoids `Z_ns`, `{1/2 - r₀ ≤ ‖u‖ ≤ 1}`
  avoids `Z_MB_far` AND avoids `M_B'.disc.framing '' ({‖u‖ ≤ 1/2 - r_1} × {±1/2})`! -/
theorem s31c_exists_capB_constInner_thin
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B : SmoothCap4D b)
    (hCollar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    {Z_ext Z_ns Z_MB_other : Set M}
    (hZext_cl : IsClosed Z_ext) (hZns_cl : IsClosed Z_ns) (hZMB_cl : IsClosed Z_MB_other)
    (hOuter_ext : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      Z_ext)
    (hOuter_MB : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      Z_MB_other)
    (hOuter_ownInner : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}))
    (hCore_ext : Disjoint (Set.range M_B.disc.core) Z_ext)
    (hInner_ns : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns)
    {r_cap ρ_cap : ℝ} (hr_cap_pos : 0 < r_cap) (hρ_cap_pos : 0 < ρ_cap) :
    ∃ (r_inj r_1 r₀ ρ : ℝ)
      (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 < 1 / 2 - r₀ / 2) (ha1 : 1 / 2 - r₀ / 2 < 1 / 2),
      0 < r_inj ∧ r_inj < 1 / 4 ∧
      0 < r_1 ∧ r_1 ≤ r_inj / 2 ∧
      0 < r₀ ∧ r₀ < r_1 / 2 ∧ r₀ ≤ r_cap ∧
      ρ ≤ min (1 / 2) ρ_cap ∧
      Set.InjOn M_B.disc.framing {p : StandardHandle | 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖} ∧
      (∀ (u : ClosedD2), 1 / 2 - r_1 ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
        M_B.disc.core u ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
        ‖euc4SndCLM (v0ChartUnscale C (M_B.disc.core u))‖ < 63 / 128) ∧
      (let M_B' := M_B.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1
       (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
         M_B'.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p)) ∧
       Set.range M_B'.disc.framing ⊆ Set.range M_B.disc.framing ∧
       (∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
         M_B'.disc.framing (u, swarmContractionOffset s) =
           discOffsetCore4D M_B.disc (s31cSheetOff s (ρ / 2)) u.1) ∧
       (∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
         M_B'.disc.framing (u, swarmContractionOffset s) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
         ‖euc4SndCLM (v0ChartUnscale C (M_B'.disc.framing (u, swarmContractionOffset s)))‖ < 63 / 128) ∧
       (∀ s : Bool, Disjoint
         (Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)) Z_ext) ∧
       (∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
         M_B'.disc.framing (u, swarmContractionOffset s) ∉ Z_ns) ∧
       (∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ →
         M_B'.disc.framing (u, swarmContractionOffset s) ∉ Z_MB_other) ∧
       (∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ →
         M_B'.disc.framing (u, swarmContractionOffset s) ∉ M_B.disc.core '' {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ 1 / 2 - r_1}) ∧
       (∀ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2),
         1 / 2 - r₀ ≤ ‖(u₁ : Euc 2)‖ → ‖(u₂ : Euc 2)‖ ≤ 1 / 2 - r_1 →
         M_B'.disc.framing (u₁, swarmContractionOffset s₁) ≠
           M_B'.disc.framing (u₂, swarmContractionOffset s₂))) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Compact-to-open injectivity of `M_B.disc.extMap` around `{1/2 ≤ ‖p.1‖}`
  let K_half : Set Euc4 := handleToEuc4 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  have hKhalf_cpt : IsCompact K_half :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val))
  have hKhalf_inj : Set.InjOn M_B.disc.extMap K_half := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [M_B.disc.extMap_eq, M_B.disc.extMap_eq, hCollar p₁ hp₁, hCollar p₂ hp₂] at hEq
    have h4 (p : StandardHandle) : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
    have hmb := C.scaledEmbed_injOn hR.le (h4 p₁) (h4 p₂) hEq
    exact congrArg handleToEuc4 (swarmMeridianB_handle_injective hmb)
  -- Open neighborhood `U_reg` of `StandardHandle` where `M_B.disc.extMap` has bijective `fderiv`
  have hOpen_bij : ∃ U_reg : Set Euc4, IsOpen U_reg ∧
      (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ U_reg ∧
      ∀ z ∈ U_reg, Function.Bijective (fderiv ℝ (chartAt Euc4 (M_B.disc.extMap z) ∘ M_B.disc.extMap) z) := by
    have hEach : ∀ p : StandardHandle, ∃ W : Set Euc4, IsOpen W ∧ handleToEuc4 p ∈ W ∧
        ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (M_B.disc.extMap z) ∘ M_B.disc.extMap) z) := by
      intro p
      let z₀ := handleToEuc4 p
      let e := chartAt Euc4 (M_B.disc.extMap z₀)
      have hsrc : M_B.disc.extMap z₀ ∈ e.source := mem_chart_source Euc4 _
      let W₀ : Set Euc4 := M_B.disc.extMap ⁻¹' e.source
      have hW₀_open : IsOpen W₀ := e.open_source.preimage M_B.disc.contMDiff_extMap.continuous
      have hcomp_cd : ContDiffOn ℝ ∞ (e ∘ M_B.disc.extMap) W₀ := fun z hz =>
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hz).comp z
            (M_B.disc.contMDiff_extMap z))).contDiffWithinAt
      let L : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ (e ∘ M_B.disc.extMap) z₀).toLinearMap (M_B.bij_fderiv p)).toContinuousLinearEquiv
      let εL : ℝ := (‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hεL : 0 < εL := inv_pos.mpr (by linarith [norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4)])
      have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ M_B.disc.extMap)) W₀ :=
        hcomp_cd.continuousOn_fderiv_of_isOpen hW₀_open (by simp)
      let W : Set Euc4 := W₀ ∩ {z | ‖fderiv ℝ (e ∘ M_B.disc.extMap) z - (L : Euc4 →L[ℝ] Euc4)‖ < εL}
      have hW_open : IsOpen W := (hfd_cont.sub continuousOn_const).norm.isOpen_inter_preimage hW₀_open isOpen_Iio
      have hz₀_W : z₀ ∈ W := by
        refine ⟨hsrc, ?_⟩
        change ‖fderiv ℝ (e ∘ M_B.disc.extMap) z₀ - (L : Euc4 →L[ℝ] Euc4)‖ < εL
        have hEq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ M_B.disc.extMap) z₀ := ContinuousLinearMap.ext fun _ => rfl
        rw [hEq, sub_self, norm_zero]; exact hεL
      refine ⟨W, hW_open, hz₀_W, fun z hz => ?_⟩
      -- Bijectivity in chart `e` implies bijectivity in `chartAt Euc4 (M_B.disc.extMap z)` by chart transition!
      have hbij_e : Function.Bijective (fderiv ℝ (e ∘ M_B.disc.extMap) z) := by
        have hinj : Function.Injective (fderiv ℝ (e ∘ M_B.disc.extMap) z) := by
          intro a b hab; by_contra hne
          have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          have hker : fderiv ℝ (e ∘ M_B.disc.extMap) z (a - b) = 0 := by rw [map_sub, hab, sub_self]
          have h1 : ‖a - b‖ ≤ ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L (a - b)‖ := by
            simpa [L.symm_apply_apply] using (L.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L (a - b))
          have h2 : ‖L (a - b)‖ = ‖(fderiv ℝ (e ∘ M_B.disc.extMap) z - (L : Euc4 →L[ℝ] Euc4)) (a - b)‖ := by
            have : (fderiv ℝ (e ∘ M_B.disc.extMap) z - (L : Euc4 →L[ℝ] Euc4)) (a - b) = -L (a - b) := by
              simp [hker]
            rw [this, norm_neg]
          have h3 : ‖(fderiv ℝ (e ∘ M_B.disc.extMap) z - (L : Euc4 →L[ℝ] Euc4)) (a - b)‖ ≤
              ‖fderiv ℝ (e ∘ M_B.disc.extMap) z - (L : Euc4 →L[ℝ] Euc4)‖ * ‖a - b‖ :=
            (fderiv ℝ (e ∘ M_B.disc.extMap) z - (L : Euc4 →L[ℝ] Euc4)).le_opNorm _
          have h4 : ‖fderiv ℝ (e ∘ M_B.disc.extMap) z - (L : Euc4 →L[ℝ] Euc4)‖ * ‖a - b‖ < εL * ‖a - b‖ :=
            mul_lt_mul_of_pos_right hz.2 hpos
          have h5 : (‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * εL = 1 :=
            mul_inv_cancel₀ (by linarith [norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4)])
          nlinarith [norm_nonneg (L (a - b)), norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4)]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      -- Transition `φ := chartAt (f z) ∘ e.symm` is a local diffeomorphism at `e (f z)`!
      let ez := chartAt Euc4 (M_B.disc.extMap z)
      have hez_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ez (e.symm (e (M_B.disc.extMap z))) := by
        rw [e.left_inv hz.1]
        exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      have htrans_cd : ContDiffAt ℝ ∞ (ez ∘ e.symm) (e (M_B.disc.extMap z)) :=
        contMDiffAt_iff_contDiffAt.mp
          (hez_at.comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hz.1))))
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (ez.symm (ez (M_B.disc.extMap z))) := by
        rw [ez.left_inv (mem_chart_source Euc4 _)]
        exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hz.1
      have htrans_inv_cd : ContDiffAt ℝ ∞ (e ∘ ez.symm) (ez (M_B.disc.extMap z)) :=
        contMDiffAt_iff_contDiffAt.mp
          (he_at.comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ez.open_target.mem_nhds (ez.map_source (mem_chart_source Euc4 _)))))
      have htr_bij : Function.Bijective (fderiv ℝ (ez ∘ e.symm) (e (M_B.disc.extMap z))) := by
        have hcomp_id : ((e ∘ ez.symm) ∘ (ez ∘ e.symm)) =ᶠ[𝓝 (e (M_B.disc.extMap z))] id := by
          have hes_cont : ContinuousAt e.symm (e (M_B.disc.extMap z)) :=
            e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hz.1))
          filter_upwards [e.open_target.mem_nhds (e.map_source hz.1),
            hes_cont.preimage_mem_nhds (ez.open_source.mem_nhds (by
              rw [e.left_inv hz.1]; exact mem_chart_source Euc4 _))]
            with w hw1 hw2
          simp only [Function.comp_apply, id_eq, ez.left_inv hw2, e.right_inv hw1]
        have htr_inv_fd : HasFDerivAt (e ∘ ez.symm) (fderiv ℝ (e ∘ ez.symm) (ez (M_B.disc.extMap z)))
            ((ez ∘ e.symm) (e (M_B.disc.extMap z))) := by
          simp only [Function.comp_apply, e.left_inv hz.1]
          exact (htrans_inv_cd.differentiableAt (by simp)).hasFDerivAt
        have hfd_comp := HasFDerivAt.comp (e (M_B.disc.extMap z))
          htr_inv_fd (htrans_cd.differentiableAt (by simp)).hasFDerivAt
        have hfd_id : fderiv ℝ ((e ∘ ez.symm) ∘ (ez ∘ e.symm)) (e (M_B.disc.extMap z)) =
            ContinuousLinearMap.id ℝ Euc4 := by rw [hcomp_id.fderiv_eq, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (ez ∘ e.symm) (e (M_B.disc.extMap z))) := by
          intro a b hab
          have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) (hfd_comp.fderiv.symm.trans hfd_id)
          have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) (hfd_comp.fderiv.symm.trans hfd_id)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
          rw [← h, ← h', hab]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hev_eq : (ez ∘ M_B.disc.extMap) =ᶠ[𝓝 z] ((ez ∘ e.symm) ∘ (e ∘ M_B.disc.extMap)) := by
        filter_upwards [hW₀_open.mem_nhds hz.1] with w hw
        simp only [Function.comp_apply, e.left_inv hw]
      rw [hev_eq.fderiv_eq]
      have hfd := HasFDerivAt.comp z (htrans_cd.differentiableAt (by simp)).hasFDerivAt
        ((hcomp_cd.contDiffAt (hW₀_open.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
      rw [hfd.fderiv]
      exact htr_bij.comp hbij_e
    choose W hW_open hWp hW_bij using hEach
    refine ⟨⋃ p : StandardHandle, W p, isOpen_iUnion hW_open, ?_, fun z hz => ?_⟩
    · rintro _ ⟨p, -, rfl⟩; exact Set.mem_iUnion.mpr ⟨p, hWp p⟩
    · rcases Set.mem_iUnion.mp hz with ⟨p, hp⟩; exact hW_bij p z hp
  obtain ⟨U_reg, hUreg_open, hStd_Ureg, hUreg_bij⟩ := hOpen_bij
  obtain ⟨V_inj, hVinj_open, hKhalf_Vinj, hVinj_Ureg, hVinj_inj⟩ :=
    s31c_exists_open_inj_nhds_of_compact hUreg_open hKhalf_cpt
      (fun _ ⟨p, _, hp⟩ => hStd_Ureg ⟨p, trivial, hp⟩)
      M_B.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKhalf_inj
  obtain ⟨δ_inj, hδinj_pos, hδinj_sub⟩ := hKhalf_cpt.exists_thickening_subset_open hVinj_open hKhalf_Vinj
  let r_inj : ℝ := min (1 / 8) (δ_inj / 2)
  have hrinj_pos : 0 < r_inj := lt_min (by norm_num) (half_pos hδinj_pos)
  have hrinj_lt : r_inj < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hInj_ring : Set.InjOn M_B.disc.framing {p : StandardHandle | 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖} := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hmem (p : StandardHandle) (hp : 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖) : handleToEuc4 p ∈ V_inj := by
      by_cases hge : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
      · exact hKhalf_Vinj ⟨p, hge, rfl⟩
      · push Not at hge
        have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := by linarith
        let u' : ClosedD2 := ⟨((1 / 2 : ℝ) / ‖(p.1 : Euc 2)‖) • (p.1 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hp_pos.ne']; norm_num⟩
        have hu'_n : ‖(u' : Euc 2)‖ = 1 / 2 := by
          change ‖((1 / 2 : ℝ) / ‖(p.1 : Euc 2)‖) • (p.1 : Euc 2)‖ = 1 / 2
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp_pos.ne']
        refine hδinj_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (u', p.2), ⟨(u', p.2), hu'_n.ge, rfl⟩, ?_⟩)
        rw [dist_eq_norm]
        have hsub : handleToEuc4 p - handleToEuc4 (u', p.2) = euc2ProdToEuc4 ((p.1 : Euc 2) - u'.1, 0) := by
          ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4]
        rw [hsub]
        have hn : ‖euc2ProdToEuc4 ((p.1 : Euc 2) - u'.1, 0)‖ = ‖(p.1 : Euc 2) - u'.1‖ := by
          have hsq : ‖euc2ProdToEuc4 ((p.1 : Euc 2) - u'.1, 0)‖ ^ 2 = ‖(p.1 : Euc 2) - u'.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 ((p.1 : Euc 2) - u'.1, 0)), norm_nonneg ((p.1 : Euc 2) - u'.1)]
        have hdiff : (p.1 : Euc 2) - u'.1 = (1 - (1 / 2 : ℝ) / ‖(p.1 : Euc 2)‖) • (p.1 : Euc 2) := by
          dsimp only [u']; rw [sub_smul, one_smul]
        rw [hn, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (by rw [sub_nonpos, one_le_div hp_pos]; exact hge.le)]
        have hmul : -((1 : ℝ) - (1 / 2 : ℝ) / ‖(p.1 : Euc 2)‖) * ‖(p.1 : Euc 2)‖ = 1 / 2 - ‖(p.1 : Euc 2)‖ := by
          field_simp [hp_pos.ne']; ring
        rw [hmul]
        have : r_inj ≤ δ_inj / 2 := min_le_right _ _
        linarith
    have hEq' : M_B.disc.extMap (handleToEuc4 p₁) = M_B.disc.extMap (handleToEuc4 p₂) := by
      rwa [M_B.disc.extMap_eq, M_B.disc.extMap_eq]
    have hh := hVinj_inj (hmem p₁ hp₁) (hmem p₂ hp₂) hEq'
    have h1 := congrArg euc4FstCLM hh
    have h2 := congrArg euc4SndCLM hh
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  -- Step 2: Uniform `r_snd` from `exists_capB_innerCollar_sndNorm_lt` on `M_B`, and `r_1 := min (r_inj / 2) r_snd`
  obtain ⟨r_snd, hrsnd_pos, hrsnd_lt, hInner_snd⟩ := exists_capB_innerCollar_sndNorm_lt C hR M_B hCollar
  let r_1 : ℝ := min (r_inj / 2) r_snd
  have hr1_pos : 0 < r_1 := lt_min (half_pos hrinj_pos) hrsnd_pos
  have hr1_le_inj : r_1 ≤ r_inj / 2 := min_le_left _ _
  have hr1_le_snd : r_1 ≤ r_snd := min_le_right _ _
  -- Step 3: Compactness around `{1/2 ≤ ‖u‖ ≤ 1, w 1 = 0}` against closed `Z_col_avoid`
  let Z_own_r1 : Set M := M_B.disc.core '' {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ 1 / 2 - r_1}
  have hZown_cl : IsClosed Z_own_r1 :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image M_B.disc.core.continuous).isClosed
  let Z_col_avoid : Set M := Z_ext ∪ (Z_MB_other ∪ Z_own_r1)
  have hZcol_cl : IsClosed Z_col_avoid := hZext_cl.union (hZMB_cl.union hZown_cl)
  have hOuter_avoid : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      Z_col_avoid :=
    Disjoint.union_right hOuter_ext (Disjoint.union_right hOuter_MB
      (hOuter_ownInner.mono_right (Set.image_mono fun v hv => by
        have hv' : ‖(v : Euc 2)‖ ≤ 1 / 2 - r_1 := hv
        change ‖(v : Euc 2)‖ < 1 / 2; linarith)))
  let S_col : Set StandardHandle :=
    {p : StandardHandle | (p.2 : Euc 2) 1 = 0 ∧ M_B.disc.framing p ∈ Z_col_avoid}
  have hScol_cpt : IsCompact S_col :=
    ((isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const).inter
      (hZcol_cl.preimage M_B.disc.framing.continuous)).isCompact
  obtain ⟨r_col, hrcol_pos, hrcol_clear⟩ : ∃ r_col : ℝ, 0 < r_col ∧
      ∀ p : StandardHandle, 1 / 2 - r_col ≤ ‖(p.1 : Euc 2)‖ → (p.2 : Euc 2) 1 = 0 →
        M_B.disc.framing p ∉ Z_col_avoid := by
    by_cases hne : S_col.Nonempty
    · obtain ⟨pmax, hpmax, hmax⟩ := hScol_cpt.exists_isMaxOn hne
        ((continuous_subtype_val.comp continuous_fst).norm).continuousOn
      have hlt : ‖(pmax.1 : Euc 2)‖ < 1 / 2 := by
        by_contra hge; push Not at hge
        exact Set.disjoint_left.mp hOuter_avoid ⟨pmax, ⟨hge, hpmax.1⟩, rfl⟩ hpmax.2
      refine ⟨(1 / 2 - ‖(pmax.1 : Euc 2)‖) / 2, by linarith, fun p hp1 hp2 hpZ => ?_⟩
      have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pmax.1 : Euc 2)‖ := hmax ⟨hp2, hpZ⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 8, by norm_num, fun p _ hp2 hpZ => ?_⟩
      have hmem : p ∈ S_col := ⟨hp2, hpZ⟩
      rw [hne] at hmem; exact hmem
  let r₀ : ℝ := min (min r_col (r_1 / 4)) (min r_snd r_cap)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hrcol_pos (by linarith)) (lt_min hrsnd_pos hr_cap_pos)
  have hr₀_le_col : r₀ ≤ r_col := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_lt_r1 : r₀ < r_1 / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hr₀_le_snd : r₀ ≤ r_snd := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_le_cap : r₀ ≤ r_cap := (min_le_right _ _).trans (min_le_right _ _)
  have hr₀_lt_4 : r₀ < 1 / 4 := by linarith
  -- Step 4: Compactness in normal radius `ρ` on `{‖u‖ ≤ 1/2 - r₀}` against `Z_ext ∪ Z_ns` and on
  -- `{‖u‖ ≤ 1/2 - r_1}` against `K_collar := M_B.disc.framing '' {1/2 - r₀ ≤ ‖u‖ ∧ w 1 = 0}`!
  let K_collar : Set M := M_B.disc.framing ''
    {p : StandardHandle | 1 / 2 - r₀ ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}
  have hKcol_cl : IsClosed K_collar :=
    (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
      M_B.disc.framing.continuous).isClosed
  have hCore_in_disj_Kcol : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_1}) K_collar := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨p, ⟨hp1, hp2⟩, hpEq⟩
    exact hrcol_clear p (by linarith) hp2 (Or.inr (Or.inr ⟨u, hu, hpEq.symm⟩))
  have hThresh (r_u : ℝ) (hru_pos : 0 < r_u) {Z : Set M} (hZ_cl : IsClosed Z)
      (hDisj : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_u}) Z) :
      ∃ ρ_z : ℝ, 0 < ρ_z ∧ ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 / 2 - r_u →
        ‖(p.2 : Euc 2)‖ ≤ ρ_z → M_B.disc.framing p ∉ Z := by
    let S_z : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 - r_u ∧ M_B.disc.framing p ∈ Z}
    have hSz_cpt : IsCompact S_z :=
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (hZ_cl.preimage M_B.disc.framing.continuous)).isCompact
    by_cases hne : S_z.Nonempty
    · obtain ⟨pmin, hpmin, hmin⟩ := hSz_cpt.exists_isMinOn hne
        ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
      have hpv_pos : 0 < ‖(pmin.2 : Euc 2)‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
        have hp_eq : pmin = (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext (norm_eq_zero.mp h0.symm))
        have hcoreZ : M_B.disc.core pmin.1 ∈ Z := by
          change M_B.disc.framing (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Z
          rw [← hp_eq]; exact hpmin.2
        exact Set.disjoint_left.mp hDisj ⟨pmin.1, hpmin.1, rfl⟩ hcoreZ
      refine ⟨‖(pmin.2 : Euc 2)‖ / 2, half_pos hpv_pos, fun p hp1 hp2 hpZ => ?_⟩
      have hge : ‖(pmin.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin ⟨hp1, hpZ⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun p hp1 _ hpZ => ?_⟩
      have hmem : p ∈ S_z := ⟨hp1, hpZ⟩; rw [hne] at hmem; exact hmem
  obtain ⟨ρ_ext_ns, hρens_pos, hρens_clear⟩ := hThresh r₀ hr₀_pos (hZext_cl.union hZns_cl)
    (Disjoint.union_right (hCore_ext.mono_left (Set.image_subset_range _ _))
      (hInner_ns.mono_left (Set.image_mono fun u hu => by
        have hu' : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ := hu
        change ‖(u : Euc 2)‖ < 1 / 2; linarith)))
  obtain ⟨ρ_col, hρcol_pos, hρcol_clear⟩ := hThresh r_1 hr1_pos hKcol_cl hCore_in_disj_Kcol
  let ρ : ℝ := min (min (1 / 2) ρ_cap) (min ρ_ext_ns ρ_col)
  have hρ0 : 0 < ρ := lt_min (lt_min (by norm_num) hρ_cap_pos) (lt_min hρens_pos hρcol_pos)
  have hρ_le_cap : ρ ≤ min (1 / 2) ρ_cap := min_le_left _ _
  have hρ1 : ρ ≤ 1 := (hρ_le_cap.trans (min_le_left _ _)).trans (by norm_num)
  have ha0 : 0 < 1 / 2 - r₀ / 2 := by linarith
  have ha1 : 1 / 2 - r₀ / 2 < 1 / 2 := by linarith
  let M_B' := M_B.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1
  let w_sc (s : Bool) (u : ClosedD2) : ClosedD2 :=
    ⟨WithLp.toLp 2 ![thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) *
        (if s then (1 / 2 : ℝ) else -(1 / 2)), 0], by
      rw [mem_closedBall_zero_iff, s31c_norm_pair0, abs_mul]
      have hsc0 : 0 ≤ thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) :=
        le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hsc1 : thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) ≤ 1 :=
        (thinNormalScale_bounds hρ1 _).2
      rw [abs_of_nonneg hsc0]; cases s <;> simp <;> linarith⟩
  have hSheet_sc (s : Bool) (u : ClosedD2) :
      M_B'.disc.framing (u, swarmContractionOffset s) = M_B.disc.framing (u, w_sc s u) := by
    change M_B.disc.framing (u, _) = M_B.disc.framing (u, w_sc s u)
    congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    ext i; fin_cases i <;> cases s <;> simp [w_sc, swarmContractionOffset, PiLp.smul_apply]
  have hw_sc_w1 (s : Bool) (u : ClosedD2) : ((w_sc s u : Euc 2)) 1 = 0 := by simp [w_sc]
  have hw_sc_norm_in (s : Bool) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀) :
      ‖(w_sc s u : Euc 2)‖ = ρ / 2 := by
    have hsc_eq : thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) = ρ :=
      thinNormalScale_eq_rho (by linarith) (by linarith)
    change ‖(WithLp.toLp 2 ![thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) *
        (if s then (1 / 2 : ℝ) else -(1 / 2)), 0] : Euc 2)‖ = ρ / 2
    rw [hsc_eq, s31c_norm_pair0, abs_mul, abs_of_pos hρ0]
    cases s <;> simp <;> ring
  have hInner_const (s : Bool) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀) :
      M_B'.disc.framing (u, swarmContractionOffset s) =
        discOffsetCore4D M_B.disc (s31cSheetOff s (ρ / 2)) u.1 := by
    have hsc_eq : thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) = ρ :=
      thinNormalScale_eq_rho (by linarith) (by linarith)
    rw [hSheet_sc s u, ← M_B.disc.extMap_eq]
    unfold discOffsetCore4D; congr 1
    refine congrArg euc2ProdToEuc4 (Prod.ext rfl ?_)
    ext i; fin_cases i
    · dsimp only [w_sc, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsc_eq]; cases s <;> simp [s31cSheetOff] <;> ring
    · simp [w_sc, s31cSheetOff]
  refine ⟨r_inj, r_1, r₀, ρ, hρ0, hρ1, ha0, ha1,
    hrinj_pos, hrinj_lt, hr1_pos, hr1_le_inj, hr₀_pos, hr₀_lt_r1, hr₀_le_cap, hρ_le_cap,
    hInj_ring,
    fun u hu_ge hu_lt => by
      have h := hInner_snd u 0 (by norm_num) (by linarith) hu_lt
      have h0 : (⟨WithLp.toLp 2 ![(0 : ℝ), 0], by rw [mem_closedBall_zero_iff, s31c_norm_pair0]; norm_num⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := by
        apply Subtype.ext; ext i; fin_cases i <;> simp
      have hcore : M_B.disc.core u = M_B.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
      rw [hcore, ← h0]; exact h,
    fun p hp => (M_B.thinHalfCollar_eq_of_half_v5 hρ0 hρ1 ha0 ha1 p hp).trans (hCollar p hp),
    M_B.thinHalfCollar_range_subset_v5 hρ0 hρ1 ha0 ha1,
    hInner_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `‖euc4SndCLM‖ < 63/128` on `1/2 - r₀ ≤ ‖u‖ < 1/2`
    intro s u hu_ge hu_lt
    change M_B'.disc.framing (u, swarmContractionOffset s) ∈ _ ∧ _
    rw [hSheet_sc s u]
    have hsc0 : 0 ≤ thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) :=
      le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hsc1 : thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) ≤ 1 :=
      (thinNormalScale_bounds hρ1 _).2
    have ht : |thinNormalScale ρ (2 * (1 / 2 - r₀ / 2)) (2 * ‖(u : Euc 2)‖) *
        (if s then (1 / 2 : ℝ) else -(1 / 2))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hsc0]; cases s <;> simp <;> linarith
    exact hInner_snd u _ ht (by linarith) hu_lt
  · -- `Z_ext` clearance everywhere
    intro s; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hZ
    change M_B'.disc.framing (u, swarmContractionOffset s) ∈ Z_ext at hZ
    rw [hSheet_sc s u] at hZ
    by_cases hu : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
    · exact hrcol_clear (u, w_sc s u) (by linarith) (hw_sc_w1 s u) (Or.inl hZ)
    · push Not at hu
      have hρ_le : ρ ≤ ρ_ext_ns := (min_le_right _ _).trans (min_le_left _ _)
      have hn2 : ‖(w_sc s u : Euc 2)‖ ≤ ρ_ext_ns := by rw [hw_sc_norm_in s u hu.le]; linarith
      exact hρens_clear (u, w_sc s u) hu.le hn2 (Or.inl hZ)
  · -- `Z_ns` clearance on `‖u‖ ≤ 1/2 - r₀`
    intro s u hu hZ
    change M_B'.disc.framing (u, swarmContractionOffset s) ∈ Z_ns at hZ
    rw [hSheet_sc s u] at hZ
    have hρ_le : ρ ≤ ρ_ext_ns := (min_le_right _ _).trans (min_le_left _ _)
    have hn2 : ‖(w_sc s u : Euc 2)‖ ≤ ρ_ext_ns := by rw [hw_sc_norm_in s u hu]; linarith
    exact hρens_clear (u, w_sc s u) hu hn2 (Or.inr hZ)
  · -- `Z_MB_other` clearance on `1/2 - r₀ ≤ ‖u‖`
    intro s u hu hZ
    change M_B'.disc.framing (u, swarmContractionOffset s) ∈ Z_MB_other at hZ
    rw [hSheet_sc s u] at hZ
    exact hrcol_clear (u, w_sc s u) (by linarith) (hw_sc_w1 s u) (Or.inr (Or.inl hZ))
  · -- `Z_own_r1` clearance on `1/2 - r₀ ≤ ‖u‖`
    intro s u hu hZ
    change M_B'.disc.framing (u, swarmContractionOffset s) ∈ _ at hZ
    rw [hSheet_sc s u] at hZ
    exact hrcol_clear (u, w_sc s u) (by linarith) (hw_sc_w1 s u) (Or.inr (Or.inr hZ))
  · -- Sheet separation: `1/2 - r₀ ≤ ‖u₁‖` vs `‖u₂‖ ≤ 1/2 - r_1`
    intro s₁ s₂ u₁ u₂ hu₁ hu₂ hEq
    change M_B'.disc.framing (u₁, swarmContractionOffset s₁) =
      M_B'.disc.framing (u₂, swarmContractionOffset s₂) at hEq
    rw [hSheet_sc s₁ u₁, hSheet_sc s₂ u₂] at hEq
    have hρ_le : ρ ≤ ρ_col := (min_le_right _ _).trans (min_le_right _ _)
    have hn2 : ‖(w_sc s₂ u₂ : Euc 2)‖ ≤ ρ_col := by rw [hw_sc_norm_in s₂ u₂ (by linarith)]; linarith
    exact hρcol_clear (u₂, w_sc s₂ u₂) hu₂ hn2 ⟨(u₁, w_sc s₁ u₁), ⟨hu₁, hw_sc_w1 s₁ u₁⟩, hEq⟩

end S31CSingleStepConstInnerThin

/-! ## Section 4: 3D-vs-2D Graph Disjointness of Straightened Base Slab from `v0ModelOuterSlab` -/

section S31CBaseSlabDisjOuterSlab

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 600000 in
/-- **3D-vs-2D Dimension Obstruction (`s31c_baseSlab_disj_outerSlab`)**:
Because `ownProbe.hGraph_iff` forces `W.extMap⁻¹ (exactNeckAndSlab Qv k)` inside
`closedBall 0 1 × closedBall 0 (2 * ρ_own k)` to be the **2-dimensional** smooth graph `u = a_k v`,
it CANNOT contain ANY point of the **3-dimensional** smooth outer slab `C.scaledEmbed '' v0ModelOuterSlab`!
Hence `F₀ '' (euc2ProdToEuc4 '' (closedBall 0 1 ×ˢ closedBall 0 1))` — and by compactness,
`F₀ '' (euc2ProdToEuc4 '' (closedBall 0 1 ×ˢ closedBall 0 (1 + 2 * ε_slab)))` for some `ε_slab ∈ (0, ε_max]` —
is 100% disjoint from `C.scaledEmbed '' v0ModelOuterSlab` (and in particular from `v0ModelBdySlab`)! -/
theorem s31c_baseSlab_disj_outerSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) ownProbe.Z_own_probe)
    (k : Qv.Q.S.κ)
    {Φ₀ : SmoothEucDiffeo 4} {ε_max : ℝ}
    (hε_pos : 0 < ε_max) (hε_le : ε_max ≤ 1 / 4)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ₀.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball (ownProbe.x₀ k).1 (3 * ownProbe.δ₀ k) ∧ ‖v‖ < 7 / 4) →
      Φ₀.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (hGraph_F0 : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
      ((S1.B.base k).F (S1.ρ k) (Φ₀.toEquiv (euc2ProdToEuc4 (u, v))) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = (ownProbe.x₀ k).1)) :
    ∃ ε_slab : ℝ, 0 < ε_slab ∧ ε_slab ≤ ε_max ∧
      Disjoint
        (((S1.B.base k).F (S1.ρ k) ∘ Φ₀.toEquiv) ''
          (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_slab))))
        ((Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelOuterSlab) := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  let W := Qv.Q.S.whitney k
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hDisj1 : Disjoint
      (((S1.B.base k).F (S1.ρ k) ∘ Φ₀.toEquiv) ''
        (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (C.scaledEmbed '' v0ModelOuterSlab) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu1, hv1⟩, rfl⟩, rfl⟩ ⟨_, ⟨p_os, ⟨hp_half, hp_w1⟩, rfl⟩, hzEq⟩
    have hu_le1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu1
    have hv_le1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv1
    have hNS_mem : (S1.B.base k).F (S1.ρ k) (Φ₀.toEquiv (euc2ProdToEuc4 (u, v))) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k := by
      have hEq_pt : (S1.B.base k).F (S1.ρ k) (Φ₀.toEquiv (euc2ProdToEuc4 (u, v))) =
          C.scaledEmbed (swarmModelMeridianB.framing p_os) := hzEq.symm
      rw [hEq_pt]; exact Or.inr ⟨_, ⟨p_os, ⟨hp_half, hp_w1⟩, rfl⟩, rfl⟩
    have hu_x0 : u = (ownProbe.x₀ k).1 := (hGraph_F0 u v hu_le1 (by linarith)).mp hNS_mem
    subst hu_x0
    let u' : Euc 2 := euc4FstCLM (Φ₀.toEquiv (euc2ProdToEuc4 ((ownProbe.x₀ k).1, v)))
    have hΦ_eq : Φ₀.toEquiv (euc2ProdToEuc4 ((ownProbe.x₀ k).1, v)) = euc2ProdToEuc4 (u', v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ₀.toEquiv _)]
      change euc2ProdToEuc4 (u', euc4SndCLM (Φ₀.toEquiv _)) = _
      rw [hΦ_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu'_ball : u' ∈ Metric.ball (ownProbe.x₀ k).1 (3 * ownProbe.δ₀ k) := by
      by_contra hout
      have hfix := hΦ_out u' v fun h => hout h.1
      have hinj := Φ₀.toEquiv.injective (hΦ_eq.trans hfix.symm)
      have hEq := congrArg euc4FstCLM hinj
      simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4] at hEq
      exact hout (hEq ▸ Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos k]))
    have hu'_lt_band : ‖u'‖ < Qv.Q.bandStart k := by
      have h1 : ‖u'‖ ≤ ‖u' - (ownProbe.x₀ k).1‖ + ‖(ownProbe.x₀ k).1‖ := by
        simpa [sub_add_cancel] using norm_add_le (u' - (ownProbe.x₀ k).1) (ownProbe.x₀ k).1
      have h2 : ‖u' - (ownProbe.x₀ k).1‖ < 3 * ownProbe.δ₀ k := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu'_ball
      linarith [ownProbe.hx₀_band k, ownProbe.hδ₀_pos k]
    have hu'_lt_1 : ‖u'‖ < 1 := hu'_lt_band.trans ((Qv.Q.bandStart_lt_half k).trans (by norm_num))
    have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
    have hρ_lt_own : (S1.ρ k).1 < ownProbe.ρ_own k :=
      lt_of_le_of_lt (thinNormalScale_bounds hρ1 _).1 (ownProbe.hForce_thin S1 hS1_own k)
    let v' : Euc 2 := (S1.ρ k).1 • v
    have hv'_le1 : ‖v'‖ ≤ 1 := by
      dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (S1.ρ k).2.1.le]; nlinarith [norm_nonneg v]
    have hv'_lt_2own : ‖v'‖ < 2 * ownProbe.ρ_own k := by
      dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (S1.ρ k).2.1.le]
      nlinarith [hρ_lt_own, ownProbe.hρown_pos k, (S1.ρ k).2.1, norm_nonneg v]
    have hFeq : (S1.B.base k).F (S1.ρ k) (Φ₀.toEquiv (euc2ProdToEuc4 ((ownProbe.x₀ k).1, v))) =
        W.extMap (euc2ProdToEuc4 (u', v')) := by
      rw [hΦ_eq]
      change W.extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u', v))) = _
      rw [preparedThinMap_product_eq_v3,
        thinNormalScale_eq_rho (by linarith [(S1.B.a_room k).2] : 2 * S1.B.a k < 1)
          (by linarith [hu'_lt_band.trans (S1.B.a_room k).1] : 2 * ‖u'‖ ≤ 2 * S1.B.a k)]
    -- Local inverse of `e ∘ W.extMap` at `p_w := (u', v') ∈ StandardHandle`!
    let p_w : StandardHandle :=
      (⟨u', mem_closedBall_zero_iff.mpr hu'_lt_1.le⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'_le1⟩)
    let z_w : Euc4 := handleToEuc4 p_w
    let q₀ : Euc4 := handleToEuc4 p_os
    let MB0 := Qv.capSmooth k (extra05_capBIdx Qv k)
    have hMB0_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        MB0.disc.extMap (handleToEuc4 p) = C.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp => by
      rw [MB0.disc.extMap_eq]; dsimp only [MB0]; rw [Qv.capSmooth_eq]
      exact Qv.capB_matches_model_collar k p hp
    have hPt_eq : MB0.disc.extMap q₀ = W.extMap z_w := by
      rw [hMB0_collar p_os hp_half, hzEq]; exact hFeq
    let e := chartAt Euc4 (W.extMap z_w)
    have hzw_src : W.extMap z_w ∈ e.source := mem_chart_source Euc4 _
    have hWcomp_cd : ContDiffAt ℝ ∞ (e ∘ W.extMap) z_w :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hzw_src).comp z_w
          (W.contMDiff_extMap z_w))
    let Lw : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ W.extMap) z_w).toLinearMap
        (Qv.Q.S.whitney_bij_fderiv k p_w)).toContinuousLinearEquiv
    have hLw : HasFDerivAt (e ∘ W.extMap) (Lw : Euc4 →L[ℝ] Euc4) z_w := by
      have hEq : (Lw : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ W.extMap) z_w := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hWcomp_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hWcomp_cd.toOpenPartialHomeomorph (e ∘ W.extMap) hLw (by simp)
    have hzw_ph : z_w ∈ ph.source := hWcomp_cd.mem_toOpenPartialHomeomorph_source hLw (by simp)
    have hph_coe : ∀ z, ph z = e (W.extMap z) := fun z =>
      congrFun (hWcomp_cd.toOpenPartialHomeomorph_coe hLw (by simp)) z
    have hph_inv_cd : ContDiffAt ℝ ∞ ph.symm (e (W.extMap z_w)) :=
      hWcomp_cd.to_localInverse hLw (by simp)
    have hph_inv_bij : Function.Bijective (fderiv ℝ ph.symm (e (W.extMap z_w))) := by
      have hcomp_id : (ph.symm ∘ (e ∘ W.extMap)) =ᶠ[𝓝 z_w] id := by
        filter_upwards [ph.open_source.mem_nhds hzw_ph] with z hz
        simp only [Function.comp_apply, id_eq, ← hph_coe z, ph.left_inv hz]
      have hfd_comp := HasFDerivAt.comp z_w
        (hph_inv_cd.differentiableAt (by simp)).hasFDerivAt hLw
      have hfd_id : fderiv ℝ (ph.symm ∘ (e ∘ W.extMap)) z_w = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hcomp_id.fderiv_eq, fderiv_id]
      have hsurj : Function.Surjective (fderiv ℝ ph.symm (e (W.extMap z_w))) := by
        intro w
        refine ⟨(Lw : Euc4 →L[ℝ] Euc4) w, ?_⟩
        have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) (hfd_comp.fderiv.symm.trans hfd_id)
        simpa using h
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
    -- Map `g q := ph.symm (e (MB0.disc.extMap q))` near `q₀`!
    let fM : Euc4 → M := MB0.disc.extMap
    let g : Euc4 → Euc4 := fun q => ph.symm (e (fM q))
    have hfM_sm_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fM q₀ := MB0.disc.contMDiff_extMap q₀
    have hfM_src : fM q₀ ∈ e.source := by dsimp only [fM]; rw [hPt_eq]; exact hzw_src
    have hefM_cd : ContDiffAt ℝ ∞ (e ∘ fM) q₀ :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hfM_src).comp q₀ hfM_sm_at)
    have hefM_bij : Function.Bijective (fderiv ℝ (e ∘ fM) q₀) := by
      have hEq_e : e = chartAt Euc4 (MB0.disc.extMap (handleToEuc4 p_os)) := by
        dsimp only [e]; rw [← hPt_eq]
      rw [hEq_e]; exact MB0.bij_fderiv p_os
    have hph_inv_at_fM : ContDiffAt ℝ ∞ ph.symm (e (fM q₀)) := by
      dsimp only [fM]; rw [hPt_eq]; exact hph_inv_cd
    have hg_cd_at : ContDiffAt ℝ ∞ g q₀ := hph_inv_at_fM.comp q₀ hefM_cd
    have hg_fd_bij : Function.Bijective (fderiv ℝ g q₀) := by
      have hfd := HasFDerivAt.comp q₀ (hph_inv_at_fM.differentiableAt (by simp)).hasFDerivAt
        (hefM_cd.differentiableAt (by simp)).hasFDerivAt
      rw [show g = ph.symm ∘ (e ∘ fM) from rfl, hfd.fderiv]
      have hbij1 : Function.Bijective (fderiv ℝ ph.symm (e (fM q₀))) := by
        dsimp only [fM]; rw [hPt_eq]; exact hph_inv_bij
      exact hbij1.comp hefM_bij
    -- Open neighborhood `U_good` of `q₀` where `g` is `C^∞`, `W.extMap (g q) = fM q`, `‖(g q).1‖ < 1`,
    -- `‖(g q).2‖ < 2 * ρ_own`, and `fderiv ℝ g q` is bijective!
    have hg_q0 : g q₀ = z_w := by
      dsimp only [g, fM]; rw [hPt_eq, ← hph_coe z_w]; exact ph.left_inv hzw_ph
    have hUgood_nhds : ∀ᶠ q in 𝓝 q₀,
        ContDiffAt ℝ 1 g q ∧
        Function.Bijective (fderiv ℝ g q) ∧
        W.extMap (g q) = fM q ∧
        ‖euc4FstCLM (g q)‖ < 1 ∧
        ‖euc4SndCLM (g q)‖ < 2 * ownProbe.ρ_own k := by
      have hev_cd : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 1 g q :=
        (hg_cd_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
      let Lg : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ g q₀).toLinearMap hg_fd_bij).toContinuousLinearEquiv
      let εg : ℝ := (‖(Lg.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hεg : 0 < εg := inv_pos.mpr (by linarith [norm_nonneg (Lg.symm : Euc4 →L[ℝ] Euc4)])
      have hfd_cont_at : ContinuousAt (fderiv ℝ g) q₀ := hg_cd_at.continuousAt_fderiv (by simp)
      have hev_bij : ∀ᶠ q in 𝓝 q₀, ‖fderiv ℝ g q - (Lg : Euc4 →L[ℝ] Euc4)‖ < εg :=
        (hfd_cont_at.sub continuousAt_const).norm.eventually (gt_mem_nhds (by
          change ‖fderiv ℝ g q₀ - (Lg : Euc4 →L[ℝ] Euc4)‖ < εg
          have hEq : (Lg : Euc4 →L[ℝ] Euc4) = fderiv ℝ g q₀ := ContinuousLinearMap.ext fun _ => rfl
          rw [hEq, sub_self, norm_zero]; exact hεg))
      have hefM_cont : ContinuousAt (e ∘ fM) q₀ := hefM_cd.continuousAt
      have hfM_cont : ContinuousAt fM q₀ := hfM_sm_at.continuousAt
      have hg_cont : ContinuousAt g q₀ := hg_cd_at.continuousAt
      have hW_at : ContinuousAt W.extMap (g q₀) := W.contMDiff_extMap.continuous.continuousAt
      have hfst_at : ContinuousAt (fun z : Euc4 => ‖euc4FstCLM z‖) (g q₀) :=
        euc4FstCLM.continuous.norm.continuousAt
      have hsnd_at : ContinuousAt (fun z : Euc4 => ‖euc4SndCLM z‖) (g q₀) :=
        euc4SndCLM.continuous.norm.continuousAt
      filter_upwards [hev_cd, hev_bij,
        hfM_cont.preimage_mem_nhds (e.open_source.mem_nhds hfM_src),
        hefM_cont.preimage_mem_nhds (ph.open_target.mem_nhds (by
          change e (fM q₀) ∈ ph.target
          have hEq1 : e (fM q₀) = ph z_w := by rw [hph_coe, show fM q₀ = W.extMap z_w from hPt_eq]
          rw [hEq1]; exact ph.map_source hzw_ph)),
        (hW_at.comp hg_cont).preimage_mem_nhds (e.open_source.mem_nhds (by
          change W.extMap (g q₀) ∈ e.source; rw [hg_q0]; exact hzw_src)),
        (hfst_at.comp hg_cont).eventually (gt_mem_nhds (by
          change ‖euc4FstCLM (g q₀)‖ < 1; rw [hg_q0]
          simpa [z_w, p_w, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu'_lt_1)),
        (hsnd_at.comp hg_cont).eventually (gt_mem_nhds (by
          change ‖euc4SndCLM (g q₀)‖ < 2 * ownProbe.ρ_own k; rw [hg_q0]
          simpa [z_w, p_w, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv'_lt_2own))]
        with q hq_cd hq_fd hq_src hq_tgt hq_Wsrc hq_u1 hq_v2
      refine ⟨hq_cd, ?_, ?_, hq_u1, hq_v2⟩
      · have hinj : Function.Injective (fderiv ℝ g q) := by
          intro a b hab; by_contra hne
          have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          have hker : fderiv ℝ g q (a - b) = 0 := by rw [map_sub, hab, sub_self]
          have h1 : ‖a - b‖ ≤ ‖(Lg.symm : Euc4 →L[ℝ] Euc4)‖ * ‖Lg (a - b)‖ := by
            simpa [Lg.symm_apply_apply] using (Lg.symm : Euc4 →L[ℝ] Euc4).le_opNorm (Lg (a - b))
          have h2 : ‖Lg (a - b)‖ = ‖(fderiv ℝ g q - (Lg : Euc4 →L[ℝ] Euc4)) (a - b)‖ := by
            have : (fderiv ℝ g q - (Lg : Euc4 →L[ℝ] Euc4)) (a - b) = -Lg (a - b) := by
              simp [hker]
            rw [this, norm_neg]
          have h3 := (fderiv ℝ g q - (Lg : Euc4 →L[ℝ] Euc4)).le_opNorm (a - b)
          have h4 := mul_lt_mul_of_pos_right hq_fd hpos
          have h5 : (‖(Lg.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * εg = 1 :=
            mul_inv_cancel₀ (by linarith [norm_nonneg (Lg.symm : Euc4 →L[ℝ] Euc4)])
          nlinarith [norm_nonneg (Lg (a - b)), norm_nonneg (Lg.symm : Euc4 →L[ℝ] Euc4)]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      · have hEq_e : e (W.extMap (g q)) = e (fM q) := by
          rw [← hph_coe (g q)]; exact ph.right_inv hq_tgt
        exact e.injOn hq_Wsrc hq_src hEq_e
    obtain ⟨δ_g, hδg_pos, hδg_good⟩ := Metric.eventually_nhds_iff.mp hUgood_nhds
    -- Pick an interior point `q_c` of the 3D slab inside `Metric.ball q₀ δ_g`!
    have hp_pos : 0 < ‖(p_os.1 : Euc 2)‖ := by linarith
    let t : ℝ := min (1 / 2) (δ_g / 8)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let u_c : Euc 2 := ((1 - t) + t * ((3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖)) • (p_os.1 : Euc 2)
    let w_c : Euc 2 := (1 - t) • (p_os.2 : Euc 2)
    let q_c : Euc4 := euc2ProdToEuc4 (u_c, w_c)
    have huc_norm : ‖u_c‖ = (1 - t) * ‖(p_os.1 : Euc 2)‖ + t * (3 / 4 : ℝ) := by
      dsimp only [u_c]
      have hsc_pos : 0 < (1 - t) + t * ((3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖) := by positivity
      rw [norm_smul, Real.norm_of_nonneg hsc_pos.le, add_mul, mul_assoc, div_mul_cancel₀ _ hp_pos.ne']
    have huc_gt : 1 / 2 < ‖u_c‖ := by rw [huc_norm]; nlinarith
    have huc_lt : ‖u_c‖ < 1 := by
      rw [huc_norm]; nlinarith [mem_closedBall_zero_iff.mp p_os.1.2]
    have hwc_lt : ‖w_c‖ < 1 := by
      dsimp only [w_c]; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [mem_closedBall_zero_iff.mp p_os.2.2]
    have hwc1 : w_c 1 = 0 := by simp [w_c, PiLp.smul_apply, hp_w1]
    have hqc_dist : dist q_c q₀ < δ_g := by
      rw [dist_eq_norm]
      have hsub : q_c - q₀ = euc2ProdToEuc4 (u_c - p_os.1.1, w_c - p_os.2.1) := by
        ext i; fin_cases i <;> simp [q_c, q₀, handleToEuc4, euc2ProdToEuc4]
      rw [hsub]
      have hdu : ‖u_c - p_os.1.1‖ ≤ t := by
        have h1 : u_c - p_os.1.1 = (t * ((3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖ - 1)) • (p_os.1 : Euc 2) := by
          dsimp only [u_c]
          have hcoef : (1 - t) + t * ((3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖) - 1 =
              t * ((3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖ - 1) := by ring
          rw [← hcoef, sub_smul, one_smul]
        rw [h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos]
        have h2 : |(3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖ - 1| * ‖(p_os.1 : Euc 2)‖ = |3 / 4 - ‖(p_os.1 : Euc 2)‖| :=
          calc |(3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖ - 1| * ‖(p_os.1 : Euc 2)‖
              = |(3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖ - 1| * |‖(p_os.1 : Euc 2)‖| := by rw [abs_of_pos hp_pos]
            _ = |((3 / 4 : ℝ) / ‖(p_os.1 : Euc 2)‖ - 1) * ‖(p_os.1 : Euc 2)‖| := (abs_mul _ _).symm
            _ = |3 / 4 - ‖(p_os.1 : Euc 2)‖| := by rw [sub_mul, div_mul_cancel₀ _ hp_pos.ne', one_mul]
        rw [mul_assoc, h2]
        have h3 : |3 / 4 - ‖(p_os.1 : Euc 2)‖| ≤ 1 / 2 := by
          rw [abs_le]; constructor <;> linarith [mem_closedBall_zero_iff.mp p_os.1.2]
        nlinarith
      have hdw : ‖w_c - p_os.2.1‖ ≤ t := by
        have h1 : w_c - p_os.2.1 = (-t) • (p_os.2 : Euc 2) := by
          dsimp only [w_c]; rw [sub_smul, one_smul, neg_smul]; abel
        rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        nlinarith [mem_closedBall_zero_iff.mp p_os.2.2]
      have hsq : ‖euc2ProdToEuc4 (u_c - p_os.1.1, w_c - p_os.2.1)‖ ^ 2 ≤ 2 * t ^ 2 := by
        rw [v0_euc4_norm_sq_split]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod_euc2ProdToEuc4]
        nlinarith [norm_nonneg (u_c - p_os.1.1), norm_nonneg (w_c - p_os.2.1)]
      have ht_le : t ≤ δ_g / 8 := min_le_right _ _
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u_c - p_os.1.1, w_c - p_os.2.1))]
    obtain ⟨hqc_cd, hqc_bij, -, -, -⟩ := hδg_good hqc_dist
    -- Define `ψ(h) := euc4FstCLM (g (q_c + h)) - a_k (euc4SndCLM (g (q_c + h)))`!
    let ψ : Euc4 → Euc 2 := fun h => euc4FstCLM (g (q_c + h)) - ownProbe.a_k k (euc4SndCLM (g (q_c + h)))
    have hψ_zero_on_H3 : ∀ h : Euc4, ‖h‖ < min (min (δ_g - dist q_c q₀) (1 - ‖w_c‖)) (min (‖u_c‖ - 1 / 2) (1 - ‖u_c‖)) →
        (euc4SndCLM h) 1 = 0 → ψ h = 0 := by
      intro h hh hh1
      have hq_d : dist (q_c + h) q₀ < δ_g := by
        have h1 : dist (q_c + h) q_c = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
        have h2 : ‖h‖ < δ_g - dist q_c q₀ := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        linarith [dist_triangle (q_c + h) q_c q₀]
      obtain ⟨-, -, hW_eq, hu1_g, hv2_g⟩ := hδg_good hq_d
      have h_fst_le : ‖(euc4ToEuc2Prod h).1‖ ≤ ‖h‖ := by
        have hsq := v0_euc4_norm_sq_split h
        change ‖h‖ ^ 2 = ‖(euc4ToEuc2Prod h).1‖ ^ 2 + ‖(euc4ToEuc2Prod h).2‖ ^ 2 at hsq
        nlinarith [norm_nonneg (euc4ToEuc2Prod h).1, norm_nonneg h, sq_nonneg ‖(euc4ToEuc2Prod h).2‖]
      have h_snd_le : ‖(euc4ToEuc2Prod h).2‖ ≤ ‖h‖ := by
        have hsq := v0_euc4_norm_sq_split h
        change ‖h‖ ^ 2 = ‖(euc4ToEuc2Prod h).1‖ ^ 2 + ‖(euc4ToEuc2Prod h).2‖ ^ 2 at hsq
        nlinarith [norm_nonneg (euc4ToEuc2Prod h).2, norm_nonneg h, sq_nonneg ‖(euc4ToEuc2Prod h).1‖]
      have hu_ge : 1 / 2 ≤ ‖euc4FstCLM (q_c + h)‖ := by
        rw [map_add]; simp only [q_c, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
        have htri : ‖u_c‖ ≤ ‖u_c + (euc4ToEuc2Prod h).1‖ + ‖(euc4ToEuc2Prod h).1‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (u_c + (euc4ToEuc2Prod h).1) (euc4ToEuc2Prod h).1
        have hlt : ‖h‖ < ‖u_c‖ - 1 / 2 := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hu_le : ‖euc4FstCLM (q_c + h)‖ ≤ 1 := by
        rw [map_add]; simp only [q_c, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
        have htri := norm_add_le u_c (euc4ToEuc2Prod h).1
        have hlt : ‖h‖ < 1 - ‖u_c‖ := hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      have hw_le : ‖euc4SndCLM (q_c + h)‖ ≤ 1 := by
        rw [map_add]; simp only [q_c, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
        have htri := norm_add_le w_c (euc4ToEuc2Prod h).2
        have hlt : ‖h‖ < 1 - ‖w_c‖ := hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        linarith
      let p_h : StandardHandle :=
        (⟨euc4FstCLM (q_c + h), mem_closedBall_zero_iff.mpr hu_le⟩,
         ⟨euc4SndCLM (q_c + h), mem_closedBall_zero_iff.mpr hw_le⟩)
      have hp_eq : handleToEuc4 p_h = q_c + h := euc2ProdToEuc4_euc4ToEuc2Prod (q_c + h)
      have hp_w1' : (p_h.2 : Euc 2) 1 = 0 := by
        change (euc4SndCLM (q_c + h)) 1 = 0
        rw [map_add]; simp only [PiLp.add_apply, q_c, euc4SndCLM, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hwc1, zero_add]
        exact hh1
      have hmem_NS : W.extMap (euc2ProdToEuc4 (euc4FstCLM (g (q_c + h)), euc4SndCLM (g (q_c + h)))) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k := by
        have hpair_eq : euc2ProdToEuc4 (euc4FstCLM (g (q_c + h)), euc4SndCLM (g (q_c + h))) = g (q_c + h) :=
          euc2ProdToEuc4_euc4ToEuc2Prod (g (q_c + h))
        rw [hpair_eq, hW_eq]
        have hMB_eq : fM (q_c + h) = C.scaledEmbed (swarmModelMeridianB.framing p_h) := by
          dsimp only [fM]; rw [← hp_eq]; exact hMB0_collar p_h hu_ge
        rw [hMB_eq]
        exact Or.inr ⟨_, ⟨p_h, ⟨hu_ge, hp_w1'⟩, rfl⟩, rfl⟩
      have hgraph := (ownProbe.hGraph_iff k _ _ hu1_g.le hv2_g.le).mp hmem_NS
      exact sub_eq_zero.mpr hgraph
    -- Compute `fderiv ℝ ψ 0` and contradict `3 ≤ 2` via `Module.finrank`!
    let L_a : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ (ownProbe.a_k k) (euc4SndCLM (g q_c))
    let L_g : Euc4 →L[ℝ] Euc4 := fderiv ℝ g q_c
    let Φ_diff : Euc4 →L[ℝ] Euc 2 := (euc4FstCLM - L_a.comp euc4SndCLM).comp L_g
    have hψ_fd : HasFDerivAt ψ Φ_diff 0 := by
      have hg_shift : HasFDerivAt (fun h : Euc4 => g (q_c + h)) L_g 0 := by
        have hadd : HasFDerivAt (fun h : Euc4 => q_c + h) (ContinuousLinearMap.id ℝ Euc4) 0 :=
          (hasFDerivAt_id (0 : Euc4)).const_add q_c
        have hg_at0 : HasFDerivAt g L_g (q_c + 0) := by
          rw [add_zero]; exact (hqc_cd.differentiableAt (by simp)).hasFDerivAt
        have hcomp := hg_at0.comp (0 : Euc4) hadd
        rw [ContinuousLinearMap.comp_id] at hcomp
        exact hcomp
      have h1 : HasFDerivAt (fun h : Euc4 => euc4FstCLM (g (q_c + h))) (euc4FstCLM.comp L_g) 0 :=
        euc4FstCLM.hasFDerivAt.comp 0 hg_shift
      have ha_at0 : HasFDerivAt (ownProbe.a_k k) L_a (euc4SndCLM (g (q_c + 0))) := by
        rw [add_zero]; exact ((ownProbe.ha_cd k).differentiable (by simp) _).hasFDerivAt
      have h2 : HasFDerivAt (fun h : Euc4 => ownProbe.a_k k (euc4SndCLM (g (q_c + h))))
          (L_a.comp (euc4SndCLM.comp L_g)) 0 :=
        ha_at0.comp 0 (euc4SndCLM.hasFDerivAt.comp 0 hg_shift)
      have hsub := h1.sub h2
      have hEq : (euc4FstCLM.comp L_g - L_a.comp (euc4SndCLM.comp L_g)) = Φ_diff := by
        ext v; simp [Φ_diff]
      rwa [hEq] at hsub
    -- `H₃ := ker (proj₃)` is contained in `ker Φ_diff`!
    let proj3 : Euc4 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap.comp euc4SndCLM.toLinearMap
    let H3 : Submodule ℝ Euc4 := LinearMap.ker proj3
    have hH3_le : H3 ≤ LinearMap.ker Φ_diff.toLinearMap := by
      intro h hh
      change Φ_diff h = 0
      have hh1 : (euc4SndCLM h) 1 = 0 := hh
      let r_b : ℝ := min (min (δ_g - dist q_c q₀) (1 - ‖w_c‖)) (min (‖u_c‖ - 1 / 2) (1 - ‖u_c‖))
      have hrb_pos : 0 < r_b := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      have hd : HasDerivAt (fun s : ℝ => ψ (s • h)) (Φ_diff h) 0 := by
        have hsm : HasDerivAt (fun s : ℝ => s • h) h 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
        have hψ_at0 : HasFDerivAt ψ Φ_diff ((0 : ℝ) • h) := by rwa [zero_smul]
        exact hψ_at0.comp_hasDerivAt 0 hsm
      have hev0 : (fun s : ℝ => ψ (s • h)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : Euc 2) := by
        by_cases h0 : h = 0
        · subst h0; exact Filter.Eventually.of_forall fun s => by
            change ψ (s • (0 : Euc4)) = 0; rw [smul_zero]
            exact hψ_zero_on_H3 0 (by rw [norm_zero]; exact hrb_pos) (by simp)
        · have hhn : 0 < ‖h‖ := norm_pos_iff.mpr h0
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hrb_pos hhn)] with s hs
          have hsn : ‖s • h‖ < r_b := by
            rw [norm_smul, Real.norm_eq_abs]
            have habs : |s| < r_b / ‖h‖ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
            exact (mul_lt_mul_of_pos_right habs hhn).trans_eq (div_mul_cancel₀ _ hhn.ne')
          exact hψ_zero_on_H3 (s • h) hsn (by rw [map_smul]; simp [PiLp.smul_apply, hh1])
      have hd0 : HasDerivAt (fun s : ℝ => ψ (s • h)) 0 0 := (hasDerivAt_const (0 : ℝ) (0 : Euc 2)).congr_of_eventuallyEq hev0
      exact hd.unique hd0
    have hΦ_surj : Function.Surjective Φ_diff.toLinearMap := by
      intro w
      obtain ⟨v, hv⟩ := hqc_bij.2 (euc2ProdToEuc4 (w, 0))
      refine ⟨v, ?_⟩
      change (euc4FstCLM - L_a.comp euc4SndCLM) (L_g v) = w
      rw [hv]; simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hproj3_surj : Function.Surjective proj3 := by
      intro c
      refine ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, c]), ?_⟩
      simp [proj3, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hfin_ker : Module.finrank ℝ (LinearMap.ker Φ_diff.toLinearMap) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ_diff.toLinearMap
      rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top] at hrn
      have h4 : Module.finrank ℝ Euc4 = 4 := finrank_euclideanSpace_fin
      have h2 : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
      omega
    have hfin_H3 : Module.finrank ℝ H3 = 3 := by
      change Module.finrank ℝ (LinearMap.ker proj3) = 3
      have hrn := LinearMap.finrank_range_add_finrank_ker proj3
      rw [LinearMap.range_eq_top.mpr hproj3_surj, finrank_top] at hrn
      have h4 : Module.finrank ℝ Euc4 = 4 := finrank_euclideanSpace_fin
      have h1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      omega
    have hle := Submodule.finrank_mono hH3_le
    omega
  -- Compactness extension from `closedBall 0 1 × closedBall 0 1` to `closedBall 0 1 × closedBall 0 (1 + 2 * ε_slab)`!
  have hOS_cl : IsClosed (C.scaledEmbed '' v0ModelOuterSlab) := by
    have hOS_cpt : IsCompact v0ModelOuterSlab :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
        swarmModelMeridianB.framing.continuous
    exact (hOS_cpt.image_of_continuousOn ((C.scaledEmbed_continuousOn hR4.le).mono fun z hz =>
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inr hz))))).isClosed
  have hF0_cont : Continuous ((S1.B.base k).F (S1.ρ k) ∘ Φ₀.toEquiv) := by
    have hF_cont : Continuous ((S1.B.base k).F (S1.ρ k)) :=
      W.contMDiff_extMap.continuous.comp
        ((contDiff_affDisc4DInv 0 2).comp
          ((contDiff_thinNormalMap4D
            (by linarith [(S1.B.a_room k).1, Qv.Q.bandStart_pos k] : 0 < 2 * S1.B.a k)
            (by linarith [(S1.B.a_room k).2] : 2 * S1.B.a k < 1)).comp
            (contDiff_affDisc4D 0 2))).continuous
    exact hF_cont.comp Φ₀.contDiff_toFun.continuous
  let K1 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hK1_cpt : IsCompact K1 :=
    ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hK1_sub : K1 ⊆ ((S1.B.base k).F (S1.ρ k) ∘ Φ₀.toEquiv) ⁻¹' (C.scaledEmbed '' v0ModelOuterSlab)ᶜ :=
    fun z hz hmem => Set.disjoint_left.mp hDisj1 ⟨z, hz, rfl⟩ hmem
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ :=
    hK1_cpt.exists_thickening_subset_open (hOS_cl.isOpen_compl.preimage hF0_cont) hK1_sub
  let ε_slab : ℝ := min ε_max (r_th / 4)
  refine ⟨ε_slab, lt_min hε_pos (by positivity), min_le_left _ _, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu1, hv1⟩, rfl⟩, rfl⟩ hOS
  by_cases hv_le1 : ‖v‖ ≤ 1
  · exact hK1_sub ⟨(u, v), ⟨hu1, mem_closedBall_zero_iff.mpr hv_le1⟩, rfl⟩ hOS
  · push Not at hv_le1
    have hvn_pos : 0 < ‖v‖ := by linarith
    let v1 : Euc 2 := ‖v‖⁻¹ • v
    have hv1_n : ‖v1‖ = 1 := by
      dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne']
    have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_th K1 := by
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 (u, v1), ⟨(u, v1), ⟨hu1, mem_closedBall_zero_iff.mpr hv1_n.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v1) = euc2ProdToEuc4 (0, v - v1) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 (0, v - v1)‖ = ‖v - v1‖ := by
        have hsq : ‖euc2ProdToEuc4 (0, v - v1)‖ ^ 2 = ‖v - v1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v1)), norm_nonneg (v - v1)]
      have hvv1 : v - v1 = (‖v‖ - 1) • v1 := by
        dsimp only [v1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hvn_pos.ne', one_smul]
      rw [hn, hvv1, norm_smul, Real.norm_of_nonneg (by linarith), hv1_n, mul_one]
      have hle : ε_slab ≤ r_th / 4 := min_le_right _ _
      linarith [mem_closedBall_zero_iff.mp hv1]
    exact hrth_sub hth hOS

end S31CBaseSlabDisjOuterSlab

#print axioms Poincare4DModern.Core.s31c_isOpen_image_and_locInj_of_bij_fderiv
#print axioms Poincare4DModern.Core.s31c_exists_open_inj_nhds_of_compact
#print axioms Poincare4DModern.Core.s31c_exists_sphere_normalShrink_in_open
#print axioms Poincare4DModern.Core.s31c_modelExactNeck_open_snd_gt
#print axioms Poincare4DModern.Core.s31c_modelExactNeck_injOn
#print axioms Poincare4DModern.Core.s31c_exists_localScale1_cutoff_and_thresh
#print axioms Poincare4DModern.Core.s31c_exists_capB_constInner_thin
#print axioms Poincare4DModern.Core.s31c_baseSlab_disj_outerSlab

end Poincare4DModern.Core
