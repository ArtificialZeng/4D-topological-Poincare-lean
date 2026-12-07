import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D3A_Pass2GBHelpers4D

/-!
# Frontier #3 `Sub3.2` Pass 2B — Module 03D3B: Simultaneous Multi-Stage `GB` Pushout & Vertical-Corridor Cut-and-Cap Engine
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D3B_Pass2GBPushoutEngine4D`)

Provides the abstract simultaneous Pass 2B engine over any finite pairwise-disjoint family of
`SmoothModelSurfaceStage4D` branches `st : ∀ i : Fin M_st, SmoothModelSurfaceStage4D (b i)`:

1. **`v6_compose_disjoint_support_maps`**:
   Composes finitely many continuous ambient maps `P : Fin k → C(M, M)` with pairwise-disjoint
   invariant supports `B : Fin k → Set M` into a single `Q : C(M, M)` acting as `P i` on `B i`
   and `id` outside `⋃ i, B i`.
2. **`v6_stage_base_hit_torus_sep_4d`**:
   For an open-base point `x ∈ A_ret` (`∀ j₂, punctureRadius g < ‖x - c j₂‖`), finds `(δ_x, ε_sep)`
   keeping `st.baseMap '' (ball x δ_x × closedBall 0 (1 + 2 * ε_sep))` completely disjoint from all
   tori `⋃ j₂, st.torusMap j₂ '' modelPuncturedTorus4D`.
3. **`v6_pass2B_stage_family_pushout_corridor_4d`**:
   Given a smooth sheared map `f_sh` transverse to all base & torus cores of `st i`, avoiding
   outer rims `K_rim i` and 1D seam circles `v6StageSeamCurve (st i) j₂`, with pairwise-distinct
   `x`-coordinates on all core hits `P_hits` and vertical-strip `K_MB` clearance above each hit:
   - extracts pairwise-disjoint base pushout boxes `(δ_u i, ε_base i)` and builds base corridor
     caps `G_B a` at radius `1 + ε_base i_a` via `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`,
   - runs all base radial pushouts simultaneously (`f_afterBase := P_all_base ∘ f_sh`), clearing
     EVERY base (including all puncture seams!) off `F_out_base`,
   - extracts seam margins `η_Q` and pairwise-disjoint torus pushout boxes `ε_tor` avoiding all
     base caps' square boundaries, builds torus corridor caps `G_T b`,
   - runs all torus radial pushouts simultaneously (`f_pushed := P_all_tor ∘ f_afterBase`),
   - invokes `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor` ONCE to clear ALL `st i` bodies
     simultaneously while certifying the literal `c = 0` vertical corridor `v0VertArcPt`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Disjoint-Support Continuous Map Composition & Point-Torus Separation -/

section DisjointSupportCompose

variable {M : Type} [MetricSpace M]

/-- Compose finitely many continuous maps `P : Fin k → C(M, M)` with pairwise-disjoint invariant
supports `B : Fin k → Set M` into a single `Q : C(M, M)` acting as `P i` on `B i` and `id`
outside `⋃ i, B i`. -/
theorem v6_compose_disjoint_support_maps
    {k : ℕ} (P : Fin k → C(M, M)) (B : Fin k → Set M)
    (hB_pw : Pairwise fun i j : Fin k => Disjoint (B i) (B j))
    (hOut : ∀ i x, x ∉ B i → P i x = x)
    (hIn : ∀ i x, x ∈ B i → P i x ∈ B i) :
    ∃ Q : C(M, M),
      (∀ i x, x ∈ B i → Q x = P i x) ∧
      (∀ x, (∀ i, x ∉ B i) → Q x = x) := by
  induction k with
  | zero =>
    exact ⟨ContinuousMap.id M, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    let P' : Fin n → C(M, M) := fun i => P i.castSucc
    let B' : Fin n → Set M := fun i => B i.castSucc
    have hB'_pw : Pairwise fun i j : Fin n => Disjoint (B' i) (B' j) :=
      fun i j hij => hB_pw (fun h => hij (Fin.castSucc_inj.mp h))
    obtain ⟨Q', hQ'_in, hQ'_out⟩ := ih P' B' hB'_pw
      (fun i x hx => hOut i.castSucc x hx) (fun i x hx => hIn i.castSucc x hx)
    refine ⟨(P (Fin.last n)).comp Q', fun i x => ?_, fun x hx => ?_⟩
    · refine Fin.lastCases (fun hx => ?_) (fun j hx => ?_) i
      · have hnot : ∀ j : Fin n, x ∉ B' j := fun j hj =>
          Set.disjoint_left.mp (hB_pw (Fin.castSucc_ne_last j)) hj hx
        change P (Fin.last n) (Q' x) = P (Fin.last n) x
        rw [hQ'_out x hnot]
      · change P (Fin.last n) (Q' x) = P j.castSucc x
        rw [hQ'_in j x hx]
        have hnot_last : P j.castSucc x ∉ B (Fin.last n) := fun hl =>
          Set.disjoint_left.mp (hB_pw (Fin.castSucc_ne_last j)) (hIn j.castSucc x hx) hl
        exact hOut (Fin.last n) _ hnot_last
    · change P (Fin.last n) (Q' x) = x
      rw [hQ'_out x (fun j => hx j.castSucc)]
      exact hOut (Fin.last n) x (hx (Fin.last n))

end DisjointSupportCompose

section BaseTorusPointSep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- An open-base point `x ∈ A_ret` with `∀ j₂, punctureRadius g < ‖x - c j₂‖` has a product
neighborhood `ball x δ_x × closedBall 0 (1 + 2 * ε_sep)` whose `st.baseMap`-image is completely
disjoint from ALL tori `⋃ j₂, st.torusMap j₂ '' modelPuncturedTorus4D`! -/
lemma v6_stage_base_hit_torus_sep_4d
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {x : Euc 2} (hx1 : ‖x‖ ≤ 1)
    (hx_out : ∀ j₂ : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus < ‖x - punctureCenter st.toThickened.genus j₂‖) :
    ∃ (δ_x ε_sep : ℝ), 0 < δ_x ∧ 0 < ε_sep ∧
      Disjoint (st.baseMap '' (euc2ProdToEuc4 ''
        (Metric.ball x δ_x ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_sep))))
        (⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D) := by
  let K_tor : Set M := ⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))).isClosed
  let U_sep : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' K_torᶜ
  have hUsep_open : IsOpen U_sep :=
    st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKtor_cl.isOpen_compl
  have hFiber_sub : euc2ProdToEuc4 '' (({x} : Set (Euc 2)) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_sep := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at hu; subst u
    let p : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨v, hv⟩)
    have hpb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := fun j₂ => (hx_out j₂).le
    refine ⟨st.base_subset_dom ⟨p, hpb, rfl⟩, fun hT => ?_⟩
    rcases Set.mem_iUnion.mp hT with ⟨j₂, hj₂⟩
    have hmem : st.baseMap (handleToEuc4 p) ∈
        (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)) ∩
        (st.torusMap j₂ '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 p, ⟨p, hpb, rfl⟩, rfl⟩, hj₂⟩
    rw [st.base_inter_torus j₂] at hmem
    rcases hmem with ⟨_, ⟨q_s, hqs, rfl⟩, hqs_eq⟩
    have hEq := st.injOn_base ⟨p, hpb, rfl⟩
      ⟨q_s, punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs, rfl⟩ hqs_eq.symm
    have hxeq : x = q_s.1.1 := by
      simpa [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    have hgt := hx_out j₂
    rw [hxeq] at hgt
    linarith [show ‖q_s.1.1 - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus from hqs]
  obtain ⟨δ_x, ε_sep, hδx0, hεs0, hProd⟩ :=
    s24c_exists_prod_thick_in_open isCompact_singleton hUsep_open hFiber_sub
  refine ⟨δ_x, ε_sep, hδx0, hεs0, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hT
  have hu_cth : u ∈ Metric.cthickening δ_x ({x} : Set (Euc 2)) := by
    rw [Metric.mem_cthickening_iff]
    exact (Metric.infEDist_le_edist_of_mem (Set.mem_singleton x)).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hu).le)
  exact (hProd ⟨(u, v), ⟨hu_cth, hv⟩, rfl⟩).2 hT

omit [SecondCountableTopology M] in
/-- Compact base annulus `A_trim × {r_lo / 2 ≤ ‖v‖ ≤ 1}` is disjoint from all torus cores
`⋃ j₂, st.torusMap j₂ '' (torusPunctured2D × {0})`, yielding `(δ_ann, ε_ann)` so the entire pushout
box `cthickening δ_ann A_trim × {r_lo / 2 ≤ ‖v‖ ≤ 1 + 2 * ε_ann}` avoids every torus core! -/
lemma v6_stage_base_annulus_torCore_sep_4d
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {η_r r_lo : ℝ} (_hηr0 : 0 < η_r) (hrlo0 : 0 < r_lo) (hrlo1 : r_lo < 1) :
    let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧
      ∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖}
    let A_trim : Set (Euc 2) := {u ∈ A_ret | ‖u‖ ≤ 1 - η_r}
    let K_torCore : Set M := ⋃ j₂ : Fin st.toThickened.genus,
      st.torusMap j₂ '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)
    ∃ (δ_ann ε_ann : ℝ), 0 < δ_ann ∧ 0 < ε_ann ∧
      Disjoint (st.baseMap '' (euc2ProdToEuc4 ''
        (Metric.cthickening δ_ann A_trim ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_ann}))) K_torCore := by
  intro A_ret A_trim K_torCore
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mk0 : BoundaryS1 × BoundaryS1 → Euc4 := fun q => torusThickMap q.1.1 q.2.1 0
  have hmk0_c : Continuous mk0 := s32c_torusThickMap_continuous.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_const)
  have hKtorCore_cl : IsClosed K_torCore := isClosed_iUnion_of_finite fun j₂ =>
    ((v0_isCompact_torusPunctured2D.image hmk0_c).image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (by
        rintro _ ⟨q, hq, rfl⟩; exact st.torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩))).isClosed
  have hAtrim_cpt : IsCompact A_trim := (v6_stage_Aret_isCompact st).of_isClosed_subset
    ((v6_stage_Aret_isCompact st).isClosed.inter (isClosed_le continuous_norm continuous_const)) fun _ h => h.1
  let V_ann : Set (Euc 2) := {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1}
  have hVann_cpt : IsCompact V_ann := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun _ hv => mem_closedBall_zero_iff.mpr hv.2
  let K_ann : Set Euc4 := euc2ProdToEuc4 '' (A_trim ×ˢ V_ann)
  have hKann_cpt : IsCompact K_ann := (hAtrim_cpt.prod hVann_cpt).image euc2ProdToEuc4CLM.continuous
  let U_sep : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' K_torCoreᶜ
  have hUsep_open : IsOpen U_sep :=
    st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKtorCore_cl.isOpen_compl
  have hKann_sub : K_ann ⊆ U_sep := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
    let p_h : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.1.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv2⟩)
    refine ⟨st.base_subset_dom ⟨p_h, hu.1.2, rfl⟩, fun hT => ?_⟩
    rcases Set.mem_iUnion.mp hT with ⟨j₂, _, ⟨⟨θ, φ⟩, hq, rfl⟩, hEq⟩
    have hmem : st.baseMap (handleToEuc4 p_h) ∈
        (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)) ∩
        (st.torusMap j₂ '' modelPuncturedTorus4D) :=
      ⟨⟨handleToEuc4 p_h, ⟨p_h, hu.1.2, rfl⟩, rfl⟩,
       ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hEq⟩⟩
    rw [st.base_inter_torus j₂] at hmem
    rcases hmem with ⟨_, ⟨q_s, hqs, rfl⟩, hqs_eq⟩
    have hEq_b := st.injOn_base ⟨p_h, hu.1.2, rfl⟩
      ⟨q_s, punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hqs, rfl⟩ hqs_eq.symm
    have hv_eq : v = q_s.2.1 := by
      simpa [p_h, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_b
    let e_s : BoundaryS1 := ⟨(punctureRadius st.toThickened.genus)⁻¹ •
      (q_s.1.1 - punctureCenter st.toThickened.genus j₂), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (punctureRadius_pos st.genus_pos).le),
        show ‖q_s.1.1 - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus from hqs,
        inv_mul_cancel₀ (punctureRadius_pos st.genus_pos).ne']⟩
    let pat : attachingRegion := ⟨(boundaryS1ToD2 e_s, q_s.2), e_s.2⟩
    have hps_eq : punctureSeamMap st.toThickened.genus st.genus_pos j₂ pat = q_s := by
      apply Prod.ext
      · apply Subtype.ext; change punctureCenter _ j₂ + punctureRadius _ • e_s.1 = q_s.1.1
        dsimp only [e_s]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos st.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have hgl := st.seam_glue j₂ pat
    rw [hps_eq] at hgl
    have hEq_t := st.injOn_torus j₂
      ⟨((st.seamParam j₂ ⟨pat.1.1.1, pat.2⟩).1, pat.1.2),
       ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show _ = (1 / 16 : ℝ) from (st.seamParam j₂ ⟨pat.1.1.1, pat.2⟩).2], Set.mem_univ _⟩, rfl⟩
      ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩
      (hgl.symm.trans (hqs_eq.trans hEq.symm))
    have hU1 := (r2bTorusUnpack_torusThickMap (θ := (st.seamParam j₂ ⟨pat.1.1.1, pat.2⟩).1.1)
      (φ := (st.seamParam j₂ ⟨pat.1.1.1, pat.2⟩).1.2) (v := pat.1.2.1)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp pat.1.2.2)); linarith)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp pat.1.2.2)); linarith)).2.1
    have hU2 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := 0) (by simp) (by simp)).2.1
    have hq20 : q_s.2.1 = 0 := by have := congrArg r2bTorusUnpackV hEq_t; rwa [hU1, hU2] at this
    rw [hv_eq, hq20, norm_zero] at hv1; linarith
  obtain ⟨r_sep, hrsep0, hrsep_sub⟩ := hKann_cpt.exists_thickening_subset_open hUsep_open hKann_sub
  let δ_ann : ℝ := r_sep / 4
  let ε_ann : ℝ := r_sep / 8
  refine ⟨δ_ann, ε_ann, by positivity, by positivity, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu_cth, hv1, hv2⟩, rfl⟩, rfl⟩ hT
  by_cases hAne : A_trim.Nonempty
  · obtain ⟨u₀, hu₀, hdu⟩ := hAtrim_cpt.exists_infDist_eq_dist hAne u
    have hdu_le : dist u u₀ ≤ δ_ann := by
      rw [← hdu]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hu_cth)
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_ann : v₀ ∈ V_ann := by
      dsimp only [v₀]; split_ifs with h1
      · exact ⟨hv1, h1⟩
      · push Not at h1
        have hn1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
        exact ⟨by linarith, hn1.le⟩
    have hdv_le : dist v v₀ ≤ 2 * ε_ann := by
      rw [dist_eq_norm]; dsimp only [v₀]; split_ifs with h1
      · rw [sub_self, norm_zero]; positivity
      · push Not at h1
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
    have hdz : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u₀, v₀)) < r_sep := by
      have hsq := s24c_euc2Prod_dist_le u v u₀ v₀
      dsimp only [δ_ann, ε_ann] at hdu_le hdv_le; linarith
    exact (hrsep_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u₀, v₀), ⟨hu₀, hv₀_ann⟩, rfl⟩, hdz⟩)).2 hT
  · have hEmpty : A_trim = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    rw [hEmpty, Metric.cthickening_empty] at hu_cth; exact hu_cth.elim

/-- Extract positive minimum of `u ↦ ‖b (r_sq • u)‖` on compact `r2bUnitSqBdry` when `b` is
continuous on `ball 0 r_dom` (`2 * r_sq < r_dom`) and nonvanishing on `r2bUnitSq \ {0}`. -/
lemma v6_sqBdry_norm_min_pos
    {b : Euc 2 → Euc 2} {r_dom r_sq : ℝ} (hrsq0 : 0 < r_sq) (h2r : 2 * r_sq < r_dom)
    (hb_cont : ContinuousOn b (Metric.ball (0 : Euc 2) r_dom))
    (hb_ne : ∀ u ∈ r2bUnitSq, u ≠ 0 → b (r_sq • u) ≠ 0) :
    ∃ m > 0, ∀ u ∈ r2bUnitSqBdry, m ≤ ‖b (r_sq • u)‖ := by
  have hBdry_sub_sq : r2bUnitSqBdry ⊆ r2bUnitSq := fun u hu => by
    have hmax : max |u 0| |u 1| = 1 := hu
    exact ⟨(le_max_left _ _).trans_eq hmax, (le_max_right _ _).trans_eq hmax⟩
  have hBdry_cpt : IsCompact r2bUnitSqBdry := by
    have hEq : r2bUnitSqBdry = {u : Euc 2 | max |u 0| |u 1| = 1} := rfl
    have hcl : IsClosed r2bUnitSqBdry := by
      rw [hEq]
      exact isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)) continuous_const
    exact (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset hcl fun u hu => by
      have hsq := hBdry_sub_sq hu
      rw [mem_closedBall_zero_iff]
      have hnorm : ‖u‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.1, abs_nonneg (u 0)]
        have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.2, abs_nonneg (u 1)]
        linarith
      nlinarith [norm_nonneg u]
  have hBdry_ne : r2bUnitSqBdry.Nonempty := ⟨WithLp.toLp 2 ![1, 0], by simp [r2bUnitSqBdry]⟩
  have hsmul : Continuous (fun u : Euc 2 => r_sq • u) := continuous_const_smul r_sq
  have hCont : ContinuousOn (fun u : Euc 2 => ‖b (r_sq • u)‖) r2bUnitSqBdry := by
    refine (hb_cont.comp hsmul.continuousOn ?_).norm
    intro u hu
    have hsq := hBdry_sub_sq hu
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrsq0.le]
    have hun : ‖u‖ ≤ 2 := by
      have hnorm : ‖u‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.1, abs_nonneg (u 0)]
        have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.2, abs_nonneg (u 1)]
        linarith
      nlinarith [norm_nonneg u]
    nlinarith
  obtain ⟨u₀, hu₀, hmin⟩ := hBdry_cpt.exists_isMinOn hBdry_ne hCont
  have hu₀_ne : u₀ ≠ 0 := fun h0 => by subst h0; simp [r2bUnitSqBdry] at hu₀
  exact ⟨‖b (r_sq • u₀)‖, norm_pos_iff.mpr (hb_ne u₀ (hBdry_sub_sq hu₀) hu₀_ne), fun u hu => hmin hu⟩

omit [SecondCountableTopology M] in
/-- Extract uniform seam margin `η_Q > 0` for a compact set `C` disjoint from `st.baseMap '' (A_ret × ClosedD2)`. -/
lemma v6_torus_seam_margin_of_compact
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {C : Set M} (hC_cpt : IsCompact C)
    (hC_disj_base : Disjoint C (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos))) :
    ∃ η_Q : ℝ, 0 < η_Q ∧ ∀ y ∈ C, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
      y ≠ st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let dom : Set ((BoundaryS1 × BoundaryS1) × Euc 2) := torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hdom_cpt : IsCompact dom := v0_isCompact_torusPunctured2D.prod (isCompact_closedBall _ 1)
  have hdom_sub : mkT '' dom ⊆ st.torusOpenDom j₂ := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    exact st.torus_subset_dom j₂ ⟨(q, ⟨v, hv⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩
  have hGmk_c : ContinuousOn (st.torusMap j₂ ∘ mkT) dom :=
    ((st.contMDiffOn_torusMap j₂).continuousOn.mono hdom_sub).comp hmkT_c.continuousOn (Set.mapsTo_image _ _)
  let S_q : Set (BoundaryS1 × BoundaryS1) := Prod.fst '' (dom ∩ (st.torusMap j₂ ∘ mkT) ⁻¹' C)
  have hSq_cpt : IsCompact S_q :=
    (hdom_cpt.of_isClosed_subset
      (hGmk_c.preimage_isClosed_of_isClosed hdom_cpt.isClosed hC_cpt.isClosed)
      Set.inter_subset_left).image continuous_fst
  let qFun : BoundaryS1 × BoundaryS1 → ℝ :=
    fun q => ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 - 1 / 16
  have hqf_c : Continuous qFun :=
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)).sub continuous_const
  have hSq_pos : ∀ q ∈ S_q, 0 < qFun q := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hq, hv⟩, hgv⟩, rfl⟩
    refine sub_pos.mpr (lt_of_le_of_ne hq fun heq => ?_)
    let q_b : torusPuncturedBdry := ⟨(θ, φ), heq.symm⟩
    let e_s : BoundaryS1 := (st.seamParam j₂).symm q_b
    let pat : attachingRegion := ⟨(boundaryS1ToD2 e_s, ⟨v, hv⟩), e_s.2⟩
    have hgl := st.seam_glue j₂ pat
    have hsp : st.seamParam j₂ ⟨pat.1.1.1, pat.2⟩ = q_b := by
      have h1 : (⟨pat.1.1.1, pat.2⟩ : BoundaryS1) = e_s := Subtype.ext rfl
      rw [h1]; exact (st.seamParam j₂).apply_symm_apply q_b
    rw [hsp] at hgl
    have hpb : punctureSeamMap st.toThickened.genus st.genus_pos j₂ pat ∈
        puncturedDiscBase st.toThickened.genus st.genus_pos :=
      punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ (by
        change ‖(punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_s.1) -
          punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos st.genus_pos).le,
          norm_eq_one_of_boundaryS1, mul_one])
    exact Set.disjoint_left.mp hC_disj_base hgv
      ⟨handleToEuc4 (punctureSeamMap st.toThickened.genus st.genus_pos j₂ pat), ⟨_, hpb, rfl⟩, hgl⟩
  obtain ⟨η_Q, hηQ0, hηQ⟩ : ∃ η_Q : ℝ, 0 < η_Q ∧ ∀ q ∈ S_q, 2 * η_Q < qFun q := by
    by_cases hne : S_q.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hSq_cpt.exists_isMinOn hne hqf_c.continuousOn
      exact ⟨qFun q₀ / 3, by linarith [hSq_pos q₀ hq₀], fun q hq => by
        have hle : qFun q₀ ≤ qFun q := hmin hq
        linarith [hle, hSq_pos q₀ hq₀]⟩
    · exact ⟨1 / 32, by norm_num, fun q hq => (hne ⟨q, hq⟩).elim⟩
  refine ⟨η_Q, hηQ0, fun y hyC θ φ v hq hle hEq => ?_⟩
  have hgt := hηQ (θ, φ) ⟨((θ, φ), v.1), ⟨⟨hq, v.2⟩, show st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ C by
    rw [← hEq]; exact hyC⟩, rfl⟩
  dsimp only [qFun] at hgt; linarith

end BaseTorusPointSep

/-! ## Section 2: Master Simultaneous Multi-Stage `GB` Pushout + Corridor Cut-and-Cap Engine -/

section MultiStageGBCorridorEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 20000000 in
/-- **Master Simultaneous Multi-Stage `GB` Pushout & Vertical-Corridor Cut-and-Cap Engine
(`v6_pass2B_stage_family_pushout_corridor_4d`)**:
Clears ALL `M_st` pairwise-disjoint `SmoothModelSurfaceStage4D` bodies simultaneously in ONE
vertical-corridor pass from a smooth sheared transverse map `f_sh` avoiding `K_avoid ∪ K_bB`! -/
theorem v6_pass2B_stage_family_pushout_corridor_4d
    {M_st : ℕ} {K_b : Fin M_st → Set M} {b : ∀ i : Fin M_st, FramedDiskBoundary M (K_b i)}
    (st : ∀ i : Fin M_st, SmoothModelSurfaceStage4D (b i))
    (hSt_pw : Pairwise fun i₁ i₂ : Fin M_st =>
      Disjoint (st i₁).toThickened.thickening (st i₂).toThickened.thickening)
    {K_avoid K_bB K_MB U_shell : Set M}
    (hKavoid_cl : IsClosed K_avoid) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hUsh_open : IsOpen U_shell)
    (hBdry_in_avoid : ∀ i : Fin M_st, Set.range (b i).map ⊆ K_avoid)
    (hSt_shell : ∀ i : Fin M_st, (st i).toThickened.thickening ⊆ U_shell)
    (hOpen_avoid : ∀ i : Fin M_st,
      Disjoint ((st i).toThickened.thickening \ Set.range (b i).map) (K_avoid ∪ K_bB ∪ K_MB))
    -- Corridor cap data for every open-base and torus point of every `st i` (from `BdyV2_06A`):
    (hCor_base : ∀ (i : Fin M_st) (u₀ : Euc 2), ‖u₀‖ < 1 →
      (∀ j₂ : Fin (st i).toThickened.genus,
        punctureRadius (st i).toThickened.genus < ‖u₀ - punctureCenter (st i).toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st i).baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_avoid ∪ ⋃ m : Fin M_st, (st m).toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hCor_tor : ∀ (i : Fin M_st) (j₂ : Fin (st i).toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st i).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_avoid ∪ ⋃ m : Fin M_st, (st m).toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    -- Smooth sheared map `f_sh` on open `U_sh ⊇ parabLens2D`:
    {f_sh : Euc 2 → M} {U_sh : Set (Euc 2)}
    (hUsh_f_open : IsOpen U_sh) (hLens_Ush : parabLens2D ⊆ U_sh)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_sh)
    (hf_avoid : Disjoint (f_sh '' parabLens2D) (K_avoid ∪ K_bB))
    (hf_shell : f_sh '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f_sh '' parabLensBdry2D) (⋃ i : Fin M_st, (st i).toThickened.thickening))
    -- Per-stage rim clearance, seam clearance, and core transversality:
    (η_r : Fin M_st → ℝ) (hηr0 : ∀ i, 0 < η_r i)
    (hf_noRim : ∀ i : Fin M_st, Disjoint (f_sh '' parabLens2D) ((st i).baseMap '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧
        (∀ j₂ : Fin (st i).toThickened.genus,
          punctureRadius (st i).toThickened.genus ≤ ‖u - punctureCenter (st i).toThickened.genus j₂‖) ∧
        1 - 2 * η_r i ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1))))
    (hf_noSeam : ∀ (i : Fin M_st) (j₂ : Fin (st i).toThickened.genus), ∀ p ∈ parabLens2D,
      ∀ s ∈ Metric.closedBall (0 : Euc 1) 4, f_sh p ≠ v6StageSeamCurve (st i) j₂ s)
    (hf_base_tr : ∀ (i : Fin M_st), ∀ p ∈ parabLens2D, ∀ x : Euc 2, ‖x‖ ≤ 1 - η_r i →
      (∀ j₂ : Fin (st i).toThickened.genus,
        punctureRadius (st i).toThickened.genus ≤ ‖x - punctureCenter (st i).toThickened.genus j₂‖) →
      f_sh p = (st i).baseMap (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => (st i).baseMap (euc2ProdToEuc4 (u, 0))) f_sh x p)
    (hf_tor_tr : ∀ (i : Fin M_st) (j₂ : Fin (st i).toThickened.genus), ∀ p ∈ parabLens2D,
      ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_sh p = (st i).torusMap j₂ (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => (st i).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f_sh 0 p)
    -- Distinct `x`-coordinates on ALL core hits + vertical-strip `K_MB` clearance above each hit:
    (hHits_injX : ∀ p₁ p₂ : Euc 2,
      p₁ ∈ parabLens2D → p₂ ∈ parabLens2D →
      f_sh p₁ ∈ (⋃ i : Fin M_st, (st i).toThickened.coreSurface) →
      f_sh p₂ ∈ (⋃ i : Fin M_st, (st i).toThickened.coreSurface) →
      p₁ ≠ p₂ → p₁ 0 ≠ p₂ 0)
    (hHits_noMB_above : ∀ p : Euc 2, p ∈ parabLens2D →
      f_sh p ∈ (⋃ i : Fin M_st, (st i).toThickened.coreSurface) →
      ∃ δ_mb > 0, ∀ q ∈ parabLens2D, |q 0 - p 0| ≤ δ_mb → p 1 ≤ q 1 → f_sh q ∉ K_MB) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = f_sh p) ∧
      Disjoint (f_core '' parabLens2D) (K_avoid ∪ ⋃ i : Fin M_st, (st i).toThickened.thickening) ∧
      f_core '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, f_core (v0VertArcPt p τ) ∉ K_bB) := by
  classical
  let K_allSt : Set M := ⋃ i : Fin M_st, (st i).toThickened.thickening
  let K_bad : Set M := K_avoid ∪ K_allSt
  have hSt_cl : ∀ i : Fin M_st, IsClosed (st i).toThickened.thickening := fun i =>
    (st i).toThickened.isCompact_thickening.isClosed
  have hKallSt_cl : IsClosed K_allSt := isClosed_iUnion_of_finite hSt_cl
  have hBdry_sub : parabLensBdry2D ⊆ parabLens2D := fun q ⟨h1, h2⟩ => by
    have hq0sq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0)]
    rcases h2 with hlo | hhi
    · exact ⟨h1, hlo.ge, by linarith⟩
    · exact ⟨h1, by linarith, hhi.le⟩
  have hBdry2D_cpt : IsCompact parabLensBdry2D :=
    isCompact_parabLens2D.of_isClosed_subset
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
        ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)))))
      hBdry_sub
  have hBdry_cl : IsClosed (f_sh '' parabLensBdry2D) :=
    (hBdry2D_cpt.image_of_continuousOn
      (hf_cd.continuousOn.mono (hBdry_sub.trans hLens_Ush))).isClosed
  -- Classify finite base & torus core hits for every `i : Fin M_st`:
  let A_ret (i : Fin M_st) : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧
    ∀ j₂ : Fin (st i).toThickened.genus,
      punctureRadius (st i).toThickened.genus ≤ ‖u - punctureCenter (st i).toThickened.genus j₂‖}
  let A_trim (i : Fin M_st) : Set (Euc 2) := {u ∈ A_ret i | ‖u‖ ≤ 1 - η_r i}
  let S_base (i : Fin M_st) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ x ∈ A_ret i, f_sh p = (st i).baseMap (euc2ProdToEuc4 (x, 0))}
  let S_tor (i : Fin M_st) (j₂ : Fin (st i).toThickened.genus) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧
      f_sh p = (st i).torusMap j₂ (torusThickMap θ.1 φ.1 0)}
  have hClass := fun i : Fin M_st => v6_stage_core_hits_finite_4d (st i) (hηr0 i)
    hUsh_f_open hLens_Ush hf_cd
    (hf_bdry_miss.mono_right (Set.subset_iUnion (fun k => (st k).toThickened.thickening) i))
    (hf_noRim i) (hf_noSeam i) (hf_base_tr i) (hf_tor_tr i)
  have hBase_in_core : ∀ i p, p ∈ S_base i → f_sh p ∈ (⋃ k : Fin M_st, (st k).toThickened.coreSurface) := by
    intro i p ⟨_, x, hxA, hfx⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [(st i).coreSurface_eq]; left
    let p_h : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hxA.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨handleToEuc4 p_h, ⟨p_h, ⟨hxA.2, rfl⟩, rfl⟩, hfx.symm⟩
  have hTor_in_core : ∀ i j₂ p, p ∈ S_tor i j₂ → f_sh p ∈ (⋃ k : Fin M_st, (st k).toThickened.coreSurface) := by
    intro i j₂ p ⟨_, θ, φ, hq, hft⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [(st i).coreSurface_eq]; right
    exact Set.mem_iUnion.mpr ⟨j₂, torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hq, rfl⟩, hft.symm⟩
  -- Enumerate ALL base hits `Fin N_B` and ALL torus hits `Fin N_T`:
  let S_B_all : Set (Euc 2) := ⋃ i : Fin M_st, S_base i
  let S_T_all : Set (Euc 2) := ⋃ i : Fin M_st, ⋃ j₂ : Fin (st i).toThickened.genus, S_tor i j₂
  have hSB_fin : S_B_all.Finite := Set.finite_iUnion fun i => (hClass i).1
  have hST_fin : S_T_all.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j₂ => ((hClass i).2.2.2.1 j₂).1
  have hSB_disj_ST : Disjoint S_B_all S_T_all := by
    rw [Set.disjoint_left]; intro p hpB hpT
    rcases Set.mem_iUnion.mp hpB with ⟨i₁, hi₁⟩
    rcases Set.mem_iUnion.mp hpT with ⟨i₂, hj₂⟩; rcases Set.mem_iUnion.mp hj₂ with ⟨j₂, hj₂'⟩
    by_cases heq : i₁ = i₂
    · subst heq; exact Set.disjoint_left.mp ((hClass i₁).2.2.2.2.1 j₂) hi₁ hj₂'
    · rcases hi₁ with ⟨_, x, hxA, hfx⟩; rcases hj₂' with ⟨_, θ, φ, hq, hft⟩
      let p_h : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hxA.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact Set.disjoint_left.mp (hSt_pw heq)
        (by rw [(st i₁).thickening_eq]; left
            exact ⟨handleToEuc4 p_h, ⟨p_h, hxA.2, rfl⟩, hfx.symm⟩)
        (by rw [(st i₂).thickening_eq]; right
            exact Set.mem_iUnion.mpr ⟨j₂, torusThickMap θ.1 φ.1 0,
              ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hft.symm⟩)
  let N_B : ℕ := hSB_fin.toFinset.card
  let N_T : ℕ := hST_fin.toFinset.card
  let eB : Fin N_B ≃ hSB_fin.toFinset := hSB_fin.toFinset.equivFin.symm
  let eT : Fin N_T ≃ hST_fin.toFinset := hST_fin.toFinset.equivFin.symm
  let pB : Fin N_B → Euc 2 := fun a => (eB a).1
  let pT : Fin N_T → Euc 2 := fun b => (eT b).1
  have hpB_mem : ∀ a, pB a ∈ S_B_all := fun a => hSB_fin.mem_toFinset.mp (eB a).2
  have hpT_mem : ∀ b, pT b ∈ S_T_all := fun b => hST_fin.mem_toFinset.mp (eT b).2
  -- Unique stage/coord witness for each base hit `a : Fin N_B`:
  have hB_wit : ∀ a : Fin N_B, ∃ (i : Fin M_st) (x : Euc 2),
      x ∈ A_ret i ∧ ‖x‖ < 1 - η_r i ∧
      (∀ j₂, punctureRadius (st i).toThickened.genus < ‖x - punctureCenter (st i).toThickened.genus j₂‖) ∧
      f_sh (pB a) = (st i).baseMap (euc2ProdToEuc4 (x, 0)) := fun a => by
    rcases Set.mem_iUnion.mp (hpB_mem a) with ⟨i, hpS⟩
    rcases hpS with ⟨hpL, x, hxA, hfx⟩
    obtain ⟨hxlt, hxout⟩ := (hClass i).2.2.1 (pB a) ⟨hpL, x, hxA, hfx⟩ x hxA hfx
    exact ⟨i, x, hxA, hxlt, hxout, hfx⟩
  choose iB xB hxB_ret hxB_lt hxB_out hfB_eq using hB_wit
  -- Unique stage/torus/angle witness for each torus hit `b : Fin N_T`:
  have hT_wit : ∀ b : Fin N_T, ∃ (i : Fin M_st) (j₂ : Fin (st i).toThickened.genus)
      (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D ∧
      1 / 16 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
      f_sh (pT b) = (st i).torusMap j₂ (torusThickMap θ.1 φ.1 0) := fun b => by
    rcases Set.mem_iUnion.mp (hpT_mem b) with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨j₂, hpS⟩
    rcases hpS with ⟨hpL, θ, φ, hq, hft⟩
    have hgt := ((hClass i).2.2.2.1 j₂).2.2 (pT b) ⟨hpL, θ, φ, hq, hft⟩ θ φ hq hft
    exact ⟨i, j₂, θ, φ, hq, hgt, hft⟩
  choose iT jT θT φT hqT_mem hqT_gt hfT_eq using hT_wit
  -- Global hit list `Fin (N_B + N_T)`:
  let pAll : Fin (N_B + N_T) → Euc 2 := Fin.addCases pB pT
  have hpB_int : ∀ a : Fin N_B, pB a ∈ parabLensInt2D := fun a => by
    rcases Set.mem_iUnion.mp (hpB_mem a) with ⟨_, hi'⟩
    exact (hClass (iB a)).2.1 ⟨hi'.1, xB a, hxB_ret a, hfB_eq a⟩
  have hpT_int : ∀ b : Fin N_T, pT b ∈ parabLensInt2D := fun b => by
    rcases Set.mem_iUnion.mp (hpT_mem b) with ⟨_, hi'⟩
    rcases Set.mem_iUnion.mp hi' with ⟨_, hj'⟩
    exact ((hClass (iT b)).2.2.2.1 (jT b)).2.1 ⟨hj'.1, θT b, φT b, hqT_mem b, hfT_eq b⟩
  have hpAll_int : ∀ c : Fin (N_B + N_T), pAll c ∈ parabLensInt2D :=
    Fin.addCases (fun a => by simpa [pAll] using hpB_int a) (fun b => by simpa [pAll] using hpT_int b)
  have hpAll_core : ∀ c : Fin (N_B + N_T), f_sh (pAll c) ∈ (⋃ k : Fin M_st, (st k).toThickened.coreSurface) :=
    Fin.addCases
      (fun a => by
        simpa [pAll] using hBase_in_core (iB a) (pB a)
          ⟨parabLensInt2D_subset_parabLens2D (hpB_int a), xB a, hxB_ret a, hfB_eq a⟩)
      (fun b => by
        simpa [pAll] using hTor_in_core (iT b) (jT b) (pT b)
          ⟨parabLensInt2D_subset_parabLens2D (hpT_int b), θT b, φT b, hqT_mem b, hfT_eq b⟩)
  have hpAll_inj : Function.Injective pAll := by
    intro c₁ c₂
    refine Fin.addCases (fun a₁ => Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) c₂)
      (fun b₁ => Fin.addCases (fun a₂ => ?_) (fun b₂ => ?_) c₂) c₁
    · intro h; simp only [pAll, Fin.addCases_left] at h
      exact congrArg (Fin.castAdd N_T) (eB.injective (Subtype.ext h))
    · intro h; simp only [pAll, Fin.addCases_left, Fin.addCases_right] at h
      exact (Set.disjoint_left.mp hSB_disj_ST (hpB_mem a₁) (h ▸ hpT_mem b₂)).elim
    · intro h; simp only [pAll, Fin.addCases_left, Fin.addCases_right] at h
      exact (Set.disjoint_left.mp hSB_disj_ST (h ▸ hpB_mem a₂) (hpT_mem b₁)).elim
    · intro h; simp only [pAll, Fin.addCases_right] at h
      exact congrArg (Fin.natAdd N_B) (eT.injective (Subtype.ext h))
  -- Global per-hit ceiling `r_ceil c > 0` for `parabLensInt2D`, pairwise-disjoint vertical strips, and `K_MB` above:
  have hCeil : ∀ c : Fin (N_B + N_T), ∃ r_c > 0,
      r2bClosedSq (pAll c) r_c ⊆ parabLensInt2D ∧
      (∀ c' : Fin (N_B + N_T), c' ≠ c → 2 * r_c < |pAll c' 0 - pAll c 0|) ∧
      (∀ q ∈ parabLens2D, |q 0 - pAll c 0| ≤ r_c → pAll c 1 ≤ q 1 → f_sh q ∉ K_MB) := by
    intro c
    obtain ⟨r_o, hro0, hro_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D (pAll c) (hpAll_int c)
    obtain ⟨δ_mb, hδmb0, hδmb⟩ := hHits_noMB_above (pAll c) (parabLensInt2D_subset_parabLens2D (hpAll_int c)) (hpAll_core c)
    let S_oth : Finset (Fin (N_B + N_T)) := Finset.univ.erase c
    obtain ⟨d_x, hdx0, hdx⟩ : ∃ d_x > 0, ∀ c' ∈ S_oth, d_x < |pAll c' 0 - pAll c 0| := by
      by_cases hne : S_oth.Nonempty
      · obtain ⟨c₀, hc₀, hmin⟩ := S_oth.exists_min_image (fun c' => |pAll c' 0 - pAll c 0|) hne
        have hc₀_ne : c₀ ≠ c := (Finset.mem_erase.mp hc₀).1
        have hpos : 0 < |pAll c₀ 0 - pAll c 0| := abs_pos.mpr (sub_ne_zero.mpr (hHits_injX (pAll c₀) (pAll c)
          (parabLensInt2D_subset_parabLens2D (hpAll_int c₀))
          (parabLensInt2D_subset_parabLens2D (hpAll_int c))
          (hpAll_core c₀) (hpAll_core c) (fun h => hc₀_ne (hpAll_inj h))))
        exact ⟨|pAll c₀ 0 - pAll c 0| / 2, half_pos hpos, fun c' hc' => lt_of_lt_of_le (half_lt_self hpos) (hmin c' hc')⟩
      · exact ⟨1, zero_lt_one, fun c' hc' => (hne ⟨c', hc'⟩).elim⟩
    let r_c : ℝ := min (min (r_o / 4) (d_x / 3)) δ_mb
    refine ⟨r_c, lt_min (lt_min (by positivity) (by positivity)) hδmb0, ?_, ?_, ?_⟩
    · intro q hq
      apply hro_sub; rw [Metric.mem_ball, dist_eq_norm]
      have hrc_ro : r_c ≤ r_o / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have hsq : ‖q - pAll c‖ ^ 2 < r_o ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have h0 : (q 0 - pAll c 0) ^ 2 ≤ r_c ^ 2 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0 - pAll c 0)]
        have h1 : (q 1 - pAll c 1) ^ 2 ≤ r_c ^ 2 := by rw [← sq_abs]; nlinarith [hq.2, abs_nonneg (q 1 - pAll c 1)]
        have hrc_pos : 0 < r_c := lt_min (lt_min (by positivity) (by positivity)) hδmb0
        nlinarith [hrc_ro, hro0, hrc_pos]
      nlinarith [norm_nonneg (q - pAll c)]
    · intro c' hc'
      have hrc_dx : r_c ≤ d_x / 3 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hdx c' (Finset.mem_erase.mpr ⟨hc', Finset.mem_univ c'⟩)]
    · intro q hq hqx hqy
      exact hδmb q hq (hqx.trans (min_le_right _ _)) hqy
  choose r_ceil hrceil0 hrceil_int hrceil_sep hrceil_mb using hCeil
  -- ===== STEP 1: Pairwise-disjoint base pushout boxes `(δ_u i, ε_base i)` =====
  -- First, for each base hit `a`, extract torus separation `(δ_x_sep a, ε_sep a)` via `v6_stage_base_hit_torus_sep_4d`:
  have hB_torSep : ∀ a : Fin N_B, ∃ δ_x ε_sep : ℝ, 0 < δ_x ∧ 0 < ε_sep ∧
      Metric.ball (xB a) δ_x ⊆ A_trim (iB a) ∧
      Disjoint ((st (iB a)).baseMap '' (euc2ProdToEuc4 ''
        (Metric.ball (xB a) δ_x ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_sep))))
        (⋃ j₂ : Fin (st (iB a)).toThickened.genus, (st (iB a)).torusMap j₂ '' modelPuncturedTorus4D) := by
    intro a
    obtain ⟨δ₁, ε_sep, hδ₁0, hεs0, hdisj⟩ := v6_stage_base_hit_torus_sep_4d (st (iB a)) (hxB_ret a).1 (hxB_out a)
    have hAtrim_open_at : xB a ∈ interior (A_trim (iB a)) := by
      let U : Set (Euc 2) := {u | ‖u‖ < 1 - η_r (iB a)} ∩
        ⋂ j₂ : Fin (st (iB a)).toThickened.genus,
          {u | punctureRadius (st (iB a)).toThickened.genus < ‖u - punctureCenter (st (iB a)).toThickened.genus j₂‖}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_iInter_of_finite fun j₂ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      have hU_sub : U ⊆ A_trim (iB a) := fun u ⟨h1, h2⟩ => by
        have h1' : ‖u‖ < 1 - η_r (iB a) := h1
        exact ⟨⟨by linarith [hηr0 (iB a)], fun j₂ => (Set.mem_iInter.mp h2 j₂).le⟩, h1'.le⟩
      exact interior_maximal hU_sub hU_open ⟨hxB_lt a, Set.mem_iInter.mpr (hxB_out a)⟩
    obtain ⟨δ₂, hδ₂0, hδ₂_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (xB a) hAtrim_open_at
    let δ_x : ℝ := min δ₁ δ₂
    refine ⟨δ_x, ε_sep, lt_min hδ₁0 hδ₂0, hεs0, (Metric.ball_subset_ball (min_le_right _ _)).trans (hδ₂_sub.trans interior_subset),
      hdisj.mono_left (Set.image_mono (Set.image_mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl)))⟩
  choose δxB εsepB hδxB0 hεsepB0 hδxB_trim hδxB_disjTor using hB_torSep
  -- ===== STEP 1A: Model-space base pullbacks & hit homotopies (`r_sq_B`, `mB`, `PHmodB`) BEFORE choosing `(δuB, εB)`! =====
  have hBasePullModel : ∀ a : Fin N_B, ∃ (r_sq m_b : ℝ) (sgn : Bool)
      (a_fn b_fn : Euc 2 → Euc 2) (PH_mod : C(unitInterval × BoundaryS1, Euc 2 × BoundaryS1)),
      0 < r_sq ∧ r_sq ≤ r_ceil (Fin.castAdd N_T a) ∧ 0 < m_b ∧ m_b ≤ 1 / 2 ∧
      (∀ z : BoundaryS1, PH_mod (0, z) = (a_fn (r_sq • bdyV2SqLift z), r2bProjS1 (b_fn (r_sq • bdyV2SqLift z)))) ∧
      (∀ z : BoundaryS1, PH_mod (1, z) = (xB a, if sgn then z else r2bReflS1 z)) ∧
      Set.range PH_mod ⊆ Metric.ball (xB a) (δxB a) ×ˢ Set.univ ∧
      (∀ u ∈ r2bUnitSqBdry,
        a_fn (r_sq • u) ∈ Metric.ball (xB a) (δxB a) ∧
        m_b ≤ ‖b_fn (r_sq • u)‖ ∧ ‖b_fn (r_sq • u)‖ ≤ 1 / 2 ∧
        f_sh (pB a + r_sq • u) = (st (iB a)).baseMap (euc2ProdToEuc4 (a_fn (r_sq • u), b_fn (r_sq • u)))) := by
    intro a
    let i := iB a
    have hpL : pB a ∈ parabLens2D := parabLensInt2D_subset_parabLens2D (hpB_int a)
    have hz₀ : euc2ProdToEuc4 (xB a, 0) ∈ (st i).baseOpenDom :=
      (st i).base_subset_dom ⟨(⟨xB a, mem_closedBall_zero_iff.mpr (hxB_ret a).1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        (hxB_ret a).2, rfl⟩
    have htr := hf_base_tr i (pB a) hpL (xB a) (hxB_lt a).le (hxB_ret a).2 (hfB_eq a)
    obtain ⟨a_fn, b_fn, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
      v6_transverse_local_pullback_4d (st i).isOpen_baseOpenDom hz₀ (st i).contMDiffOn_baseMap
        ((st i).bij_fderiv_baseMap _ hz₀) hUsh_f_open (hLens_Ush hpL) hf_cd (hfB_eq a) htr
        (hδxB0 a) (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨r_tay, sgn, hrt0, hrt_dom, hPull_all⟩ := bdyV2_transverse_pullback_hit_homotopy
      (M := Euc 2 × BoundaryS1) Prod.mk (hδxB0 a) continuous_id.continuousOn
      hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
    let r_sq : ℝ := min r_tay (r_ceil (Fin.castAdd N_T a))
    have hrsq0 : 0 < r_sq := lt_min hrt0 (hrceil0 (Fin.castAdd N_T a))
    obtain ⟨ha_in, hb_ne, PH_mod, hPH0, hPH1, hPH_sub⟩ := hPull_all r_sq hrsq0 (min_le_left _ _)
    have h2r_dom : 2 * r_sq < r_dom :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hrt_dom
    obtain ⟨m_b, hmb0, hmb⟩ := v6_sqBdry_norm_min_pos hrsq0 h2r_dom hb_c hb_ne
    have hu_dom : ∀ u ∈ r2bUnitSqBdry, r_sq • u ∈ Metric.ball (0 : Euc 2) r_dom := fun u hu => by
      have h0 : |u 0| ≤ 1 := (le_max_left _ _).trans_eq hu
      have h1 : |u 1| ≤ 1 := (le_max_right _ _).trans_eq hu
      have hun : ‖u‖ ≤ 2 := by
        have : ‖u‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1)]
        nlinarith [norm_nonneg u]
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrsq0.le]; nlinarith
    have hmb_le_half : m_b ≤ 1 / 2 := by
      let u0 : Euc 2 := WithLp.toLp 2 ![1, 0]
      have hu0 : u0 ∈ r2bUnitSqBdry := by simp [u0, r2bUnitSqBdry]
      exact (hmb u0 hu0).trans (hpull _ (hu_dom u0 hu0)).2.2.2.1
    refine ⟨r_sq, m_b, sgn, a_fn, b_fn, PH_mod, hrsq0, min_le_right _ _, hmb0, hmb_le_half,
      hPH0, hPH1, by simpa using hPH_sub, fun u hu => ?_⟩
    obtain ⟨_, _, ha_u, hb_u, hf_u⟩ := hpull (r_sq • u) (hu_dom u hu)
    exact ⟨ha_u, hmb u hu, hb_u, hf_u⟩
  choose rsqB mB sgnB aB bB PHmodB hrsqB0 hrsqB_ceil hmB0 hmB_half hPHm0 hPHm1 hPHm_sub hPullB_bdry using hBasePullModel
  -- ===== STEP 1B: Fix `F_out_B` and normal clearances `rloB i`, PLUS base-annulus/torus-core separation `(δannB i, εannB i)`! =====
  let F_out_B : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N_B, r2bOpenSq (pB a) (rsqB a)
  have hFoutB_cpt : IsCompact F_out_B := isCompact_parabLens2D.diff (isOpen_iUnion fun a =>
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const))
  have hFoutB_cl : IsClosed (f_sh '' F_out_B) :=
    (hFoutB_cpt.image_of_continuousOn (hf_cd.continuousOn.mono (Set.sdiff_subset.trans hLens_Ush))).isClosed
  have hBaseRlo : ∀ i : Fin M_st, ∃ (r_lo δ_ann ε_ann : ℝ),
      0 < r_lo ∧ r_lo < 1 ∧ 0 < δ_ann ∧ 0 < ε_ann ∧
      (∀ a : Fin N_B, iB a = i → r_lo ≤ mB a) ∧
      (∀ u ∈ A_trim i, ∀ v : Euc 2, ‖v‖ < r_lo → (st i).baseMap (euc2ProdToEuc4 (u, v)) ∉ f_sh '' F_out_B) ∧
      Disjoint ((st i).baseMap '' (euc2ProdToEuc4 ''
        (Metric.cthickening δ_ann (A_trim i) ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_ann})))
        (⋃ j₂ : Fin (st i).toThickened.genus,
          (st i).torusMap j₂ '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)) := by
    intro i
    have hAtrim_cpt : IsCompact (A_trim i) := (v6_stage_Aret_isCompact (st i)).of_isClosed_subset
      ((v6_stage_Aret_isCompact (st i)).isClosed.inter (isClosed_le continuous_norm continuous_const)) fun _ h => h.1
    obtain ⟨r_cl, hrcl0, hrcl1, hrcl⟩ := s32c_exists_normal_clearance_radius (st i).isOpen_baseOpenDom
      (st i).contMDiffOn_baseMap.continuousOn hAtrim_cpt zero_lt_one
      (fun u hu v hv => (st i).base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hu.1.2, rfl⟩)
      hFoutB_cl (fun u hu ⟨q, ⟨hqL, hq_out⟩, hfq⟩ => by
        have hqSB : q ∈ S_B_all := Set.mem_iUnion.mpr ⟨i, hqL, u, hu.1, hfq⟩
        let a : Fin N_B := eB.symm ⟨q, hSB_fin.mem_toFinset.mpr hqSB⟩
        have hpa : pB a = q := congrArg Subtype.val (eB.apply_symm_apply ⟨q, hSB_fin.mem_toFinset.mpr hqSB⟩)
        exact hq_out (Set.mem_iUnion.mpr ⟨a, by rw [hpa]; exact ⟨by simp [hrsqB0 a], by simp [hrsqB0 a]⟩⟩))
    let S_ai : Finset (Fin N_B) := Finset.univ.filter fun a => iB a = i
    obtain ⟨r_lo, hrlo0, hrlo_cl, hrlo_m⟩ : ∃ r_lo > 0, r_lo ≤ r_cl ∧ ∀ a : Fin N_B, iB a = i → r_lo ≤ mB a := by
      by_cases hne : S_ai.Nonempty
      · obtain ⟨a₀, ha₀, hmin⟩ := S_ai.exists_min_image mB hne
        exact ⟨min r_cl (mB a₀), lt_min hrcl0 (hmB0 a₀), min_le_left _ _,
          fun a ha => (min_le_right _ _).trans (hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))⟩
      · exact ⟨r_cl, hrcl0, le_rfl, fun a ha => (hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩).elim⟩
    obtain ⟨δ_ann, ε_ann, hδa0, hεa0, hdisj_ann⟩ :=
      v6_stage_base_annulus_torCore_sep_4d (st i) (hηr0 i) hrlo0 (lt_of_le_of_lt hrlo_cl hrcl1)
    exact ⟨r_lo, δ_ann, ε_ann, hrlo0, lt_of_le_of_lt hrlo_cl hrcl1, hδa0, hεa0, hrlo_m,
      fun u hu v hv => hrcl u hu v (lt_of_lt_of_le hv hrlo_cl), hdisj_ann⟩
  choose rloB δannB εannB hrloB0 hrloB1 hδannB0 hεannB0 hrloB_m hrloB_cl hB_ann_torCore using hBaseRlo
  -- ===== STEP 1C: Pairwise-disjoint base pushout boxes `(δuB i, εB i)` capped by `(δannB i, εannB i, εsepB a)` =====
  let K_Tpts : Set M := (fun b : Fin N_T => f_sh (pT b)) '' Set.univ
  have hKTpts_cl : IsClosed K_Tpts := (Set.finite_univ.image _).isClosed
  have hTrim_avoid_Tpts : ∀ i : Fin M_st,
      Disjoint ((st i).baseMap '' (euc2ProdToEuc4 '' (A_trim i ×ˢ Metric.closedBall (0 : Euc 2) 1))) K_Tpts := by
    intro i; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ ⟨b, _, hbEq⟩
    dsimp only at hbEq; rw [hfT_eq b] at hbEq
    by_cases hi : i = iT b
    · subst hi
      let p_h : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.1.1⟩, ⟨v, hv⟩)
      have hmem : (st (iT b)).baseMap (euc2ProdToEuc4 (u, v)) ∈
          ((st (iT b)).baseMap '' (handleToEuc4 '' puncturedDiscBase (st (iT b)).toThickened.genus (st (iT b)).genus_pos)) ∩
          ((st (iT b)).torusMap (jT b) '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p_h, ⟨p_h, hu.1.2, rfl⟩, rfl⟩,
         ⟨torusThickMap (θT b).1 (φT b).1 0,
          ⟨((θT b, φT b), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hqT_mem b, Set.mem_univ _⟩, rfl⟩, hbEq⟩⟩
      rw [(st (iT b)).base_inter_torus (jT b)] at hmem
      rcases hmem with ⟨_, ⟨q_s, hqs, rfl⟩, hqs_eq⟩
      let e_s : BoundaryS1 := ⟨(punctureRadius (st (iT b)).toThickened.genus)⁻¹ •
        (q_s.1.1 - punctureCenter (st (iT b)).toThickened.genus (jT b)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (punctureRadius_pos (st (iT b)).genus_pos).le),
          show ‖q_s.1.1 - punctureCenter (st (iT b)).toThickened.genus (jT b)‖ = punctureRadius (st (iT b)).toThickened.genus from hqs,
          inv_mul_cancel₀ (punctureRadius_pos (st (iT b)).genus_pos).ne']⟩
      let pat : attachingRegion := ⟨(boundaryS1ToD2 e_s, q_s.2), e_s.2⟩
      have hps_eq : punctureSeamMap (st (iT b)).toThickened.genus (st (iT b)).genus_pos (jT b) pat = q_s := by
        apply Prod.ext
        · apply Subtype.ext; change punctureCenter _ (jT b) + punctureRadius _ • e_s.1 = q_s.1.1
          dsimp only [e_s]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos (st (iT b)).genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      have hgl := (st (iT b)).seam_glue (jT b) pat
      rw [hps_eq] at hgl
      have hEq_tor := (st (iT b)).injOn_torus (jT b)
        ⟨(((st (iT b)).seamParam (jT b) ⟨pat.1.1.1, pat.2⟩).1, pat.1.2),
         ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show _ = (1 / 16 : ℝ) from ((st (iT b)).seamParam (jT b) ⟨pat.1.1.1, pat.2⟩).2], Set.mem_univ _⟩, rfl⟩
        ⟨((θT b, φT b), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hqT_mem b, Set.mem_univ _⟩, rfl⟩
        (hgl.symm.trans (hqs_eq.trans hbEq.symm))
      have hQ1 := r2bTorusUnpack_torusThickMap (θ := ((st (iT b)).seamParam (jT b) ⟨pat.1.1.1, pat.2⟩).1.1)
        (φ := ((st (iT b)).seamParam (jT b) ⟨pat.1.1.1, pat.2⟩).1.2) (v := pat.1.2.1)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp pat.1.2.2)); linarith)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp pat.1.2.2)); linarith)
      have hQ2 := r2bTorusUnpack_torusThickMap (θ := θT b) (φ := φT b) (v := 0) (by simp) (by simp)
      have hθe : ((st (iT b)).seamParam (jT b) ⟨pat.1.1.1, pat.2⟩).1.1.1 = (θT b).1 := by
        have := congrArg r2bTorusUnpackTheta hEq_tor; rwa [hQ1.2.2.1, hQ2.2.2.1] at this
      have hφe : ((st (iT b)).seamParam (jT b) ⟨pat.1.1.1, pat.2⟩).1.2.1 = (φT b).1 := by
        have := congrArg r2bTorusUnpackPhi hEq_tor; rwa [hQ1.2.2.2, hQ2.2.2.2] at this
      have hbd := ((st (iT b)).seamParam (jT b) ⟨pat.1.1.1, pat.2⟩).2
      change ‖_ - torusBaseE0‖ ^ 2 + ‖_ - torusBaseE0‖ ^ 2 = 1 / 16 at hbd
      rw [hθe, hφe] at hbd; linarith [hqT_gt b]
    · let p_h : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.1.1⟩, ⟨v, hv⟩)
      exact Set.disjoint_left.mp (hSt_pw hi)
        (by rw [(st i).thickening_eq]; left
            exact ⟨handleToEuc4 p_h, ⟨p_h, hu.1.2, rfl⟩, rfl⟩)
        (by rw [(st (iT b)).thickening_eq]; right
            exact Set.mem_iUnion.mpr ⟨jT b, torusThickMap (θT b).1 (φT b).1 0,
              ⟨((θT b, φT b), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hqT_mem b, Set.mem_univ _⟩, rfl⟩, hbEq⟩)
  have hBaseCollars : ∀ (m : ℕ) (hm : m ≤ M_st),
      ∃ (δu εb : Fin m → ℝ),
        (∀ i : Fin m, 0 < δu i ∧ δu i < η_r (i.castLE hm) / 2 ∧
          δu i ≤ δannB (i.castLE hm) ∧
          0 < εb i ∧ εb i < 1 / 8 ∧ εb i ≤ εannB (i.castLE hm) ∧
          (∀ a : Fin N_B, iB a = i.castLE hm → εb i ≤ εsepB a)) ∧
        (∀ i : Fin m,
          let k := i.castLE hm
          let N_i := euc2ProdToEuc4 '' (Metric.cthickening (δu i) (A_trim k) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εb i))
          N_i ⊆ (st k).baseOpenDom ∧
          Set.InjOn (st k).baseMap (euc2ProdToEuc4 '' (A_ret k ×ˢ Metric.closedBall (0 : Euc 2) 1) ∪ N_i) ∧
          Disjoint ((st k).baseMap '' N_i)
            (K_avoid ∪ K_bB ∪ K_MB ∪ (f_sh '' parabLensBdry2D) ∪ K_Tpts ∪
              ⋃ (k' : Fin M_st) (_ : k' ≠ k), (st k').toThickened.thickening) ∧
          (st k).baseMap '' N_i ⊆ U_shell) ∧
        Pairwise (fun i₁ i₂ : Fin m =>
          Disjoint
            ((st (i₁.castLE hm)).baseMap '' (euc2ProdToEuc4 ''
              (Metric.cthickening (δu i₁) (A_trim (i₁.castLE hm)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εb i₁))))
            ((st (i₂.castLE hm)).baseMap '' (euc2ProdToEuc4 ''
              (Metric.cthickening (δu i₂) (A_trim (i₂.castLE hm)) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εb i₂))))) := by
    intro m; induction m with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      intro hn_le
      obtain ⟨δu, εb, hpos, hbox, hpw⟩ := ih (Nat.le_of_succ_le hn_le)
      let k_new : Fin M_st := ⟨n, hn_le⟩
      let K_prev : Set M := ⋃ i : Fin n,
        (st (i.castLE (Nat.le_of_succ_le hn_le))).baseMap '' (euc2ProdToEuc4 ''
          (Metric.cthickening (δu i) (A_trim (i.castLE (Nat.le_of_succ_le hn_le))) ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * εb i)))
      have hKprev_cl : IsClosed K_prev := isClosed_iUnion_of_finite fun i => by
        let k := i.castLE (Nat.le_of_succ_le hn_le)
        have hA_cpt : IsCompact (A_trim k) := (v6_stage_Aret_isCompact (st k)).of_isClosed_subset
          ((v6_stage_Aret_isCompact (st k)).isClosed.inter (isClosed_le continuous_norm continuous_const)) fun _ h => h.1
        have hcth_cpt : IsCompact (Metric.cthickening (δu i) (A_trim k)) := hA_cpt.cthickening
        have hNi_cpt : IsCompact (euc2ProdToEuc4 '' (Metric.cthickening (δu i) (A_trim k) ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * εb i))) :=
          (hcth_cpt.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
        exact (hNi_cpt.image_of_continuousOn ((st k).contMDiffOn_baseMap.continuousOn.mono (hbox i).1)).isClosed
      let K_forb : Set M := K_avoid ∪ K_bB ∪ K_MB ∪ (f_sh '' parabLensBdry2D) ∪ K_Tpts ∪
        (⋃ (k' : Fin M_st) (_ : k' ≠ k_new), (st k').toThickened.thickening) ∪ K_prev
      have hKforb_cl : IsClosed K_forb :=
        ((((((hKavoid_cl.union hKbB_cl).union hKMB_cl).union hBdry_cl).union hKTpts_cl).union
          (isClosed_iUnion_of_finite fun k' => isClosed_iUnion_of_finite fun _ => hSt_cl k')).union hKprev_cl)
      have hTrim_avoid : Disjoint ((st k_new).baseMap '' (euc2ProdToEuc4 ''
          ({u : Euc 2 | ‖u‖ ≤ 1 - η_r k_new ∧ ∀ j₂ : Fin (st k_new).toThickened.genus,
            punctureRadius (st k_new).toThickened.genus ≤ ‖u - punctureCenter (st k_new).toThickened.genus j₂‖} ×ˢ
            Metric.closedBall (0 : Euc 2) 1))) K_forb := by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩, rfl⟩ hf
        have hu_lt1 : ‖u‖ < 1 := by linarith [hηr0 k_new]
        have hu_ret : u ∈ A_ret k_new := ⟨hu_lt1.le, hup⟩
        have hy_th : (st k_new).baseMap (euc2ProdToEuc4 (u, v)) ∈ (st k_new).toThickened.thickening := by
          rw [(st k_new).thickening_eq]; left
          let p_h : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
          exact ⟨handleToEuc4 p_h, ⟨p_h, hup, rfl⟩, rfl⟩
        have hy_not_b : (st k_new).baseMap (euc2ProdToEuc4 (u, v)) ∉ Set.range (b k_new).map := by
          rintro ⟨pat, hpat⟩
          let p_h : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩, ⟨v, hv⟩)
          have hEq := (st k_new).injOn_base ⟨p_h, hup, rfl⟩
            ⟨pat.1, fun j₂ => by
              by_contra hlt; push Not at hlt
              have hltq := punctureBall_norm_lt_quarter (st k_new).genus_pos j₂ hlt.le
              linarith [mem_sphere_zero_iff_norm.mp pat.2], rfl⟩
            (hpat.symm.trans ((st k_new).agrees_b pat).symm)
          have hux : u = pat.1.1.1 := by
            simpa [p_h, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
          rw [hux, mem_sphere_zero_iff_norm.mp pat.2] at hu_lt1; exact lt_irrefl 1 hu_lt1
        rcases hf with (((((hA | hbB) | hMB) | hbd) | hTp) | hoth) | hpr
        · exact Set.disjoint_left.mp (hOpen_avoid k_new) ⟨hy_th, hy_not_b⟩ (Or.inl (Or.inl hA))
        · exact Set.disjoint_left.mp (hOpen_avoid k_new) ⟨hy_th, hy_not_b⟩ (Or.inl (Or.inr hbB))
        · exact Set.disjoint_left.mp (hOpen_avoid k_new) ⟨hy_th, hy_not_b⟩ (Or.inr hMB)
        · exact Set.disjoint_left.mp hf_bdry_miss hbd (Set.mem_iUnion.mpr ⟨k_new, hy_th⟩)
        · exact Set.disjoint_left.mp (hTrim_avoid_Tpts k_new) ⟨_, ⟨(u, v), ⟨⟨hu_ret, hu1⟩, hv⟩, rfl⟩, rfl⟩ hTp
        · rcases Set.mem_iUnion.mp hoth with ⟨k', hk'⟩; rcases Set.mem_iUnion.mp hk' with ⟨hne, hyk'⟩
          exact Set.disjoint_left.mp (hSt_pw hne) hyk' hy_th
        · rcases Set.mem_iUnion.mp hpr with ⟨i, hi⟩
          have hne : k_new ≠ i.castLE (Nat.le_of_succ_le hn_le) := fun h => by
            have := congrArg Fin.val h; dsimp [k_new] at this; omega
          exact Set.disjoint_left.mp (hbox i).2.2.1 hi (Or.inr (Set.mem_iUnion.mpr ⟨k_new, Set.mem_iUnion.mpr ⟨hne, hy_th⟩⟩))
      obtain ⟨δ_raw, ε_raw, hδr0, hδr_lt, hεr0, hεr_lt, hsub_raw, hinj_raw, hdisj_raw, hsh_raw⟩ :=
        v6_stage_trim_base_collar_4d (st k_new) (hηr0 k_new) hKforb_cl hUsh_open (hSt_shell k_new) hTrim_avoid
      let δ_new : ℝ := min δ_raw (δannB k_new)
      let S_a : Finset (Fin N_B) := Finset.univ.filter fun a => iB a = k_new
      obtain ⟨ε_new, hεn0, hεn_le_raw, hεn_ann, hεn_sep⟩ : ∃ ε_new > 0, ε_new ≤ ε_raw ∧
          ε_new ≤ εannB k_new ∧ ∀ a : Fin N_B, iB a = k_new → ε_new ≤ εsepB a := by
        let ε₁ := min ε_raw (εannB k_new)
        have hε₁0 : 0 < ε₁ := lt_min hεr0 (hεannB0 k_new)
        by_cases hne : S_a.Nonempty
        · obtain ⟨a₀, ha₀, hmin⟩ := S_a.exists_min_image εsepB hne
          exact ⟨min ε₁ (εsepB a₀), lt_min hε₁0 (hεsepB0 a₀), (min_le_left _ _).trans (min_le_left _ _),
            (min_le_left _ _).trans (min_le_right _ _),
            fun a ha => (min_le_right _ _).trans (hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))⟩
        · exact ⟨ε₁, hε₁0, min_le_left _ _, min_le_right _ _,
            fun a ha => (hne ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩).elim⟩
      have hN_mono : euc2ProdToEuc4 '' (Metric.cthickening δ_new (A_trim k_new) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_new)) ⊆
          euc2ProdToEuc4 '' (Metric.cthickening δ_raw (A_trim k_new) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_raw)) :=
        Set.image_mono (Set.prod_mono (Metric.cthickening_mono (min_le_left _ _) _)
          (Metric.closedBall_subset_closedBall (by linarith)))
      refine ⟨Fin.snoc δu δ_new, Fin.snoc εb ε_new, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact ⟨lt_min hδr0 (hδannB0 k_new), lt_of_le_of_lt (min_le_left _ _) hδr_lt, min_le_right _ _,
            hεn0, lt_of_le_of_lt hεn_le_raw hεr_lt, hεn_ann, hεn_sep⟩
        · simp only [Fin.snoc_castSucc]; exact hpos j
      · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          refine ⟨hN_mono.trans hsub_raw,
            hinj_raw.mono (by
              rintro z (⟨p, hp, rfl⟩ | h2)
              · exact ⟨p, Or.inl hp, rfl⟩
              · rcases hN_mono h2 with ⟨p, hp, rfl⟩
                exact ⟨p, Or.inr hp, rfl⟩),
            (hdisj_raw.mono_left (Set.image_mono hN_mono)).mono_right subset_union_left,
            (Set.image_mono hN_mono).trans hsh_raw⟩
        · simp only [Fin.snoc_castSucc]; exact hbox j
      · intro i₁ i₂ hne
        refine Fin.lastCases (Fin.lastCases (fun h => (h rfl).elim) (fun j₂ _ => ?_) i₂)
          (fun j₁ => Fin.lastCases (fun _ => ?_) (fun j₂ h => ?_) i₂) i₁ hne
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hdisj_raw.mono_left (Set.image_mono hN_mono)).mono_right
            ((Set.subset_iUnion (fun j : Fin n => (st (j.castLE (Nat.le_of_succ_le hn_le))).baseMap ''
              (euc2ProdToEuc4 '' (Metric.cthickening (δu j) (A_trim (j.castLE (Nat.le_of_succ_le hn_le))) ×ˢ
                Metric.closedBall (0 : Euc 2) (1 + 2 * εb j)))) j₂).trans subset_union_right)
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact ((hdisj_raw.mono_left (Set.image_mono hN_mono)).mono_right
            ((Set.subset_iUnion (fun j : Fin n => (st (j.castLE (Nat.le_of_succ_le hn_le))).baseMap ''
              (euc2ProdToEuc4 '' (Metric.cthickening (δu j) (A_trim (j.castLE (Nat.le_of_succ_le hn_le))) ×ˢ
                Metric.closedBall (0 : Euc 2) (1 + 2 * εb j)))) j₁).trans subset_union_right)).symm
        · simp only [Fin.snoc_castSucc]
          exact hpw (fun heq => h (congrArg Fin.castSucc heq))
  obtain ⟨δuB, εB, hB_pos, hB_box, hB_pw⟩ := hBaseCollars M_st le_rfl
  -- ===== STEP 2: Build base corridor caps `GB a` at radius `1 + εB (iB a)` using `PHmodB a` =====
  have hBaseCapBuild : ∀ a : Fin N_B, ∃ G_cap : Euc 2 → M,
      ContinuousOn G_cap r2bUnitSq ∧
      Disjoint (G_cap '' r2bUnitSq) K_bad ∧
      G_cap '' r2bUnitSq ⊆ U_shell ∧
      (∀ u ∈ r2bUnitSq, G_cap u ∈ K_MB → ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_cap (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) ∧
      (∀ u ∈ r2bUnitSqBdry,
        G_cap u = (st (iB a)).baseMap (euc2ProdToEuc4 (aB a (rsqB a • u),
          ((1 + εB (iB a)) / ‖bB a (rsqB a • u)‖) • bB a (rsqB a • u)))) := by
    intro a
    let i := iB a
    have hεi0 : 0 < εB i := (hB_pos i).2.2.2.1
    have hεi_le_sep : εB i ≤ εsepB a := (hB_pos i).2.2.2.2.2.2 a rfl
    have hCol_dom : ∀ u ∈ Metric.ball (xB a) (δxB a), ∀ s : ℝ, 1 < s → s ≤ 1 + εB i → ∀ w : BoundaryS1,
        euc2ProdToEuc4 (u, s • w.1) ∈ (st i).baseOpenDom ∧
        (st i).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_bad ∧
        (st i).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_bB ∧
        (st i).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_MB ∧
        (st i).baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_shell := by
      intro u hu s hs1 hsle w
      have hsw_norm : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hz_Ni : euc2ProdToEuc4 (u, s • w.1) ∈ euc2ProdToEuc4 ''
          (Metric.cthickening (δuB i) (A_trim i) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εB i)) :=
        ⟨(u, s • w.1), ⟨Metric.self_subset_cthickening _ (hδxB_trim a hu),
          mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      have hbox_i := hB_box i
      refine ⟨hbox_i.1 hz_Ni, fun hbad => ?_,
        fun hb => Set.disjoint_left.mp hbox_i.2.2.1 ⟨_, hz_Ni, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))),
        fun hm => Set.disjoint_left.mp hbox_i.2.2.1 ⟨_, hz_Ni, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inr hm)))),
        hbox_i.2.2.2 ⟨_, hz_Ni, rfl⟩⟩
      rcases hbad with hA | hSt
      · exact Set.disjoint_left.mp hbox_i.2.2.1 ⟨_, hz_Ni, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA)))))
      · rcases Set.mem_iUnion.mp hSt with ⟨k', hk'⟩
        by_cases hke : k' = i
        · subst hke
          rw [(st i).thickening_eq] at hk'
          rcases hk' with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
          · have hEq := hbox_i.2.1 (Or.inr hz_Ni)
              (Or.inl ⟨(q.1.1, q.2.1), ⟨⟨mem_closedBall_zero_iff.mp q.1.2, hq_pb⟩, q.2.2⟩, rfl⟩) hqe.symm
            have hv_eq : s • w.1 = q.2.1 := by
              simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
            have hq2 := mem_closedBall_zero_iff.mp q.2.2
            rw [← hv_eq, hsw_norm] at hq2; linarith
          · exact Set.disjoint_left.mp (hδxB_disjTor a)
              ⟨_, ⟨(u, s • w.1), ⟨hu, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩ htor
        · exact Set.disjoint_left.mp hbox_i.2.2.1 ⟨_, hz_Ni, rfl⟩
            (Or.inr (Set.mem_iUnion.mpr ⟨k', Set.mem_iUnion.mpr ⟨hke, hk'⟩⟩))
    obtain ⟨H_all, D_outer, θ₀, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
      bdyV2_lift_stage_base_corridor_radius (st i) hεi0
        (fun s hs1 hsle w => (hCol_dom (xB a) (Metric.mem_ball_self (hδxB0 a)) s hs1 hsle w).1)
        (fun s hs1 hsle w => (hCol_dom (xB a) (Metric.mem_ball_self (hδxB0 a)) s hs1 hsle w).2)
        (hCor_base i (xB a) (by linarith [hxB_lt a, hηr0 i]) (hxB_out a))
    let Ψ_norm : Euc 2 × BoundaryS1 → M := fun q => (st i).baseMap (euc2ProdToEuc4 (q.1, (1 + εB i) • q.2.1))
    have hinner : Continuous (fun q : Euc 2 × BoundaryS1 => euc2ProdToEuc4 (q.1, (1 + εB i) • (q.2 : Euc 2))) := by
      have h1 : Continuous (fun q : Euc 2 × BoundaryS1 => (q.1, (1 + εB i) • (q.2 : Euc 2))) :=
        continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul _)
      exact euc2ProdToEuc4CLM.continuous.comp h1
    have hΨn_c : ContinuousOn Ψ_norm (Metric.ball (xB a) (δxB a) ×ˢ Set.univ) := by
      have hmaps : Set.MapsTo (fun q : Euc 2 × BoundaryS1 => euc2ProdToEuc4 (q.1, (1 + εB i) • (q.2 : Euc 2)))
          (Metric.ball (xB a) (δxB a) ×ˢ Set.univ) (st i).baseOpenDom :=
        fun p hp => (hCol_dom p.1 hp.1 (1 + εB i) (by linarith) le_rfl p.2).1
      exact (st i).contMDiffOn_baseMap.continuousOn.comp hinner.continuousOn hmaps
    let PH : C(unitInterval × BoundaryS1, M) :=
      ⟨fun p => Ψ_norm (PHmodB a p),
       hΨn_c.comp_continuous (PHmodB a).continuous fun p => hPHm_sub a ⟨p, rfl⟩⟩
    let g_col : C(BoundaryS1, M) :=
      ⟨fun z => Ψ_norm (xB a, z),
       hΨn_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨Metric.mem_ball_self (hδxB0 a), trivial⟩⟩
    have hPH_clear : ∀ y ∈ Set.range PH, y ∉ K_bad ∧ y ∉ K_bB ∧ y ∉ K_MB ∧ y ∈ U_shell := by
      rintro _ ⟨p, rfl⟩
      have hm := hPHm_sub a ⟨p, rfl⟩
      exact (hCol_dom (PHmodB a p).1 hm.1 (1 + εB i) (by linarith) le_rfl (PHmodB a p).2).2
    have hg_clear : ∀ y ∈ Set.range g_col, y ∉ K_bad ∧ y ∉ K_bB ∧ y ∉ K_MB ∧ y ∈ U_shell := by
      rintro _ ⟨z, rfl⟩
      exact (hCol_dom (xB a) (Metric.mem_ball_self (hδxB0 a)) (1 + εB i) (by linarith) le_rfl z).2
    obtain ⟨G_cap, hG_c, hG_b, hG_av, hG_sh, hG_vert⟩ :=
      bdyV2_hit_homotopy_to_corridor_cap_sq
        (fun u => Ψ_norm (aB a (rsqB a • u), r2bProjS1 (bB a (rsqB a • u))))
        g_col (sgnB a) PH H_all D_outer hδa0
        (fun z => by change Ψ_norm (PHmodB a (0, z)) = _; rw [hPHm0 a z])
        (fun z => by change Ψ_norm (PHmodB a (1, z)) = _; rw [hPHm1 a z])
        (Set.disjoint_left.mpr fun y hy => (hPH_clear y hy).1)
        (Set.disjoint_left.mpr fun y hy => (hPH_clear y hy).2.1)
        (Set.disjoint_left.mpr fun y hy => (hPH_clear y hy).2.2.1)
        (fun y hy => (hPH_clear y hy).2.2.2)
        (Set.disjoint_left.mpr fun y hy => (hg_clear y hy).1)
        (Set.disjoint_left.mpr fun y hy => (hg_clear y hy).2.1)
        (Set.disjoint_left.mpr fun y hy => (hg_clear y hy).2.2.1)
        (fun y hy => (hg_clear y hy).2.2.2)
        hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
    refine ⟨G_cap, hG_c, hG_av, hG_sh, hG_vert, fun u hu => ?_⟩
    have hbu_ne : bB a (rsqB a • u) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (hmB0 a) (hPullB_bdry a u hu).2.1)
    rw [hG_b u hu]; dsimp only [Ψ_norm]
    congr 2; ext k; simp [r2bProjS1, hbu_ne, smul_smul, div_eq_mul_inv]
  choose GB hGB_c hGB_av hGB_sh hGB_vert hGB_bdry using hBaseCapBuild
  -- ===== STEP 3: Buffer radius `r_buf b` for each torus hit so `f_sh '' closedBall (pT b) (2 * r_buf b)` avoids ALL base `N_full` =====
  let K_allBaseN : Set M := ⋃ i : Fin M_st, (st i).baseMap '' (euc2ProdToEuc4 ''
    (Metric.cthickening (δuB i) (A_trim i) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εB i)))
  have hKallBaseN_cl : IsClosed K_allBaseN := isClosed_iUnion_of_finite fun i => by
    have hA_cpt : IsCompact (A_trim i) := (v6_stage_Aret_isCompact (st i)).of_isClosed_subset
      ((v6_stage_Aret_isCompact (st i)).isClosed.inter (isClosed_le continuous_norm continuous_const)) fun _ h => h.1
    exact (((hA_cpt.cthickening.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      ((st i).contMDiffOn_baseMap.continuousOn.mono (hB_box i).1)).isClosed
  have hT_buf : ∀ b : Fin N_T, ∃ r_buf > 0, r_buf ≤ r_ceil (Fin.natAdd N_B b) ∧
      Disjoint (f_sh '' Metric.closedBall (pT b) (2 * r_buf)) K_allBaseN := by
    intro b
    have hpT_U : pT b ∈ U_sh := hLens_Ush (parabLensInt2D_subset_parabLens2D (hpAll_int (Fin.natAdd N_B b)))
    have hnot : f_sh (pT b) ∉ K_allBaseN := by
      rintro hm; rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hB_box i).2.2.1 hi
        (Or.inl (Or.inr ⟨b, Set.mem_univ _, rfl⟩))
    have hOpen : IsOpen (U_sh ∩ f_sh ⁻¹' K_allBaseNᶜ) :=
      hf_cd.continuousOn.isOpen_inter_preimage hUsh_f_open hKallBaseN_cl.isOpen_compl
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hOpen (pT b) ⟨hpT_U, hnot⟩
    refine ⟨min (δ / 3) (r_ceil (Fin.natAdd N_B b)), lt_min (by positivity) (hrceil0 _), min_le_right _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hK
    have hqB : q ∈ Metric.ball (pT b) δ := Metric.closedBall_subset_ball
      (by linarith [min_le_left (δ / 3) (r_ceil (Fin.natAdd N_B b))]) hq
    exact (hδ_sub hqB).2 hK
  choose rbufT hrbufT0 hrbufT_ceil hrbufT_disj using hT_buf
  -- ===== STEP 4: Run ALL `P_base i` simultaneously → `f_mid := P_all_base ∘ f_sh` =====
  have hBasePushEach : ∀ i : Fin M_st, ∃ P : C(M, M),
      (let B_i := (st i).baseMap '' (euc2ProdToEuc4 ''
        (Metric.cthickening (δuB i) (A_trim i) ×ˢ {v : Euc 2 | rloB i / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * εB i}));
        (∀ x ∉ B_i, P x = x) ∧
        (∀ x ∈ B_i, P x ∈ B_i) ∧
        (∀ u ∈ A_trim i, ∀ v : Euc 2, rloB i ≤ ‖v‖ → ‖v‖ ≤ 1 + εB i →
          P ((st i).baseMap (euc2ProdToEuc4 (u, v))) =
            (st i).baseMap (euc2ProdToEuc4 (u, ((1 + εB i) / ‖v‖) • v))) ∧
        (∀ q ∈ F_out_B, P (f_sh q) ∉ (st i).baseMap ''
          (handleToEuc4 '' puncturedDiscBase (st i).toThickened.genus (st i).genus_pos))) := by
    intro i
    have hAtrim_cpt : IsCompact (A_trim i) := (v6_stage_Aret_isCompact (st i)).of_isClosed_subset
      ((v6_stage_Aret_isCompact (st i)).isClosed.inter (isClosed_le continuous_norm continuous_const)) fun _ h => h.1
    by_cases hAne : (A_trim i).Nonempty
    · have hInj_N : Set.InjOn (st i).baseMap (euc2ProdToEuc4 ''
          (Metric.cthickening (δuB i) (A_trim i) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εB i))) :=
        (hB_box i).2.1.mono subset_union_right
      obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ := r2b_chart_radial_pushout_box
        (st i).isOpen_baseOpenDom (st i).contMDiffOn_baseMap (st i).bij_fderiv_baseMap
        hAtrim_cpt hAne (hB_pos i).1 (hrloB0 i) (hrloB1 i) (hB_pos i).2.2.2.1
        (hB_box i).1 hInj_N
      refine ⟨P, hP_out, ?_, hP_push, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨t, _, htz, hPz⟩ := hP_box z hz
        rw [hPz]; exact ⟨_, htz, rfl⟩
      · intro q hq hmem
        rcases hmem with ⟨_, ⟨⟨⟨u₂, hu₂1⟩, ⟨v₂, hv₂⟩⟩, hup₂, rfl⟩, hEq⟩
        have hu₂_ret : u₂ ∈ A_ret i := ⟨mem_closedBall_zero_iff.mp hu₂1, hup₂⟩
        by_cases hbox_q : f_sh q ∈ (st i).baseMap '' (euc2ProdToEuc4 ''
            (Metric.cthickening (δuB i) (A_trim i) ×ˢ {v : Euc 2 | rloB i / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * εB i}))
        · rcases hbox_q with ⟨_, ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁lo, hv₁hi⟩, rfl⟩, hfq_eq⟩
          obtain ⟨t, ht1, htz, hPz⟩ := hP_box (euc2ProdToEuc4 (u₁, v₁)) ⟨(u₁, v₁), ⟨hu₁, hv₁lo, hv₁hi⟩, rfl⟩
          rw [euc4ToEuc2Prod_euc2ProdToEuc4] at htz hPz
          rw [← hfq_eq, hPz] at hEq
          have hNi_tz : euc2ProdToEuc4 (u₁, t • v₁) ∈ euc2ProdToEuc4 ''
              (Metric.cthickening (δuB i) (A_trim i) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εB i)) := by
            rcases htz with ⟨⟨u', v'⟩, ⟨hu', _, hv'hi⟩, hE'⟩
            exact ⟨(u', v'), ⟨hu', mem_closedBall_zero_iff.mpr hv'hi⟩, hE'⟩
          have hzeq := (hB_box i).2.1 (Or.inr hNi_tz) (Or.inl ⟨(u₂, v₂), ⟨hu₂_ret, hv₂⟩, rfl⟩) hEq.symm
          have hu_eq : u₁ = u₂ := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hzeq
          have hv_eq : t • v₁ = v₂ := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hzeq
          subst hu_eq
          by_cases hu_tr : u₁ ∈ A_trim i
          · refine hP_clear (f_sh q) (fun hlo => ?_) ⟨_, ⟨(u₁, v₂), ⟨hu_tr, hv₂⟩, rfl⟩, hEq.trans (by rw [← hfq_eq, hPz])⟩
            rcases hlo with ⟨_, ⟨⟨u₃, v₃⟩, ⟨hu₃, hv₃⟩, rfl⟩, hE3⟩
            exact hrloB_cl i u₃ hu₃ v₃ hv₃ ⟨q, hq, hE3⟩
          · have hgt : 1 - η_r i < ‖u₁‖ := by
              by_contra hle; push Not at hle; exact hu_tr ⟨hu₂_ret, hle⟩
            have hv₁_gt1 : 1 < ‖v₁‖ := by
              by_contra hle1; push Not at hle1
              exact Set.disjoint_left.mp (hf_noRim i) ⟨q, hq.1, rfl⟩
                ⟨_, ⟨(u₁, v₁), ⟨⟨hu₂_ret.1, hu₂_ret.2, by linarith [hηr0 i]⟩, mem_closedBall_zero_iff.mpr hle1⟩, rfl⟩, hfq_eq⟩
            have htv : ‖v₂‖ = t * ‖v₁‖ := by
              rw [← hv_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
            nlinarith [mem_closedBall_zero_iff.mp hv₂]
        · rw [hP_out _ hbox_q] at hEq
          by_cases hu_tr : u₂ ∈ A_trim i
          · have hv₂_ge : rloB i ≤ ‖v₂‖ := by
              by_contra hlt; push Not at hlt
              exact hrloB_cl i u₂ hu_tr v₂ hlt ⟨q, hq, hEq⟩
            exact hbox_q ⟨_, ⟨(u₂, v₂), ⟨Metric.self_subset_cthickening _ hu_tr,
              by linarith [hrloB0 i], (mem_closedBall_zero_iff.mp hv₂).trans (by linarith [(hB_pos i).2.2.2.1])⟩, rfl⟩, hEq⟩
          · have hgt : 1 - η_r i < ‖u₂‖ := by
              by_contra hle; push Not at hle; exact hu_tr ⟨hu₂_ret, hle⟩
            exact Set.disjoint_left.mp (hf_noRim i) ⟨q, hq.1, rfl⟩
              ⟨_, ⟨(u₂, v₂), ⟨⟨hu₂_ret.1, hu₂_ret.2, by linarith [hηr0 i]⟩, hv₂⟩, rfl⟩, hEq⟩
    · refine ⟨ContinuousMap.id M, fun _ _ => rfl, fun _ h => h, fun u hu => (hAne ⟨u, hu⟩).elim, fun q hq hmem => ?_⟩
      rcases hmem with ⟨_, ⟨⟨⟨u₂, hu₂1⟩, ⟨v₂, hv₂⟩⟩, hup₂, rfl⟩, hEq⟩
      have hgt : 1 - η_r i < ‖u₂‖ := by
        by_contra hle; push Not at hle; exact hAne ⟨u₂, ⟨mem_closedBall_zero_iff.mp hu₂1, hup₂⟩, hle⟩
      exact Set.disjoint_left.mp (hf_noRim i) ⟨q, hq.1, rfl⟩
        ⟨_, ⟨(u₂, v₂), ⟨⟨mem_closedBall_zero_iff.mp hu₂1, hup₂, by linarith [hηr0 i]⟩, hv₂⟩, rfl⟩, hEq⟩
  choose PB hPB_out hPB_in hPB_push hPB_clear using hBasePushEach
  let B_boxB (i : Fin M_st) : Set M := (st i).baseMap '' (euc2ProdToEuc4 ''
    (Metric.cthickening (δuB i) (A_trim i) ×ˢ {v : Euc 2 | rloB i / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * εB i}))
  have hBboxB_disj_torCore : ∀ i : Fin M_st, Disjoint (B_boxB i)
      (⋃ j₂ : Fin (st i).toThickened.genus,
        (st i).torusMap j₂ '' ((fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) '' torusPunctured2D)) := fun i =>
    (hB_ann_torCore i).mono_left (Set.image_mono (Set.image_mono (Set.prod_mono
      (Metric.cthickening_mono (hB_pos i).2.2.1 _)
      (fun _ hv => ⟨hv.1, hv.2.trans (by linarith [(hB_pos i).2.2.2.2.2.1])⟩))))
  have hBboxB_sub_N : ∀ i, B_boxB i ⊆ (st i).baseMap '' (euc2ProdToEuc4 ''
      (Metric.cthickening (δuB i) (A_trim i) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εB i))) := fun i =>
    Set.image_mono (Set.image_mono (Set.prod_mono subset_rfl fun _ hv => mem_closedBall_zero_iff.mpr hv.2))
  obtain ⟨P_allB, hPallB_in, hPallB_out⟩ := v6_compose_disjoint_support_maps PB B_boxB
    (fun i₁ i₂ hne => (hB_pw hne).mono (hBboxB_sub_N i₁) (hBboxB_sub_N i₂)) hPB_out hPB_in
  let f_mid : Euc 2 → M := fun q => P_allB (f_sh q)
  have hfmid_cont : ContinuousOn f_mid parabLens2D :=
    P_allB.continuous.continuousOn.comp (hf_cd.continuousOn.mono hLens_Ush) (fun _ _ => trivial)
  have hfmid_bdry : ∀ q ∈ parabLensBdry2D, f_mid q = f_sh q := fun q hq =>
    hPallB_out (f_sh q) fun i hi => Set.disjoint_left.mp (hB_box i).2.2.1 (hBboxB_sub_N i hi)
      (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩)))
  have hfmid_avoid : Disjoint (f_mid '' parabLens2D) (K_avoid ∪ K_bB) := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hbad
    by_cases hex : ∃ i : Fin M_st, f_sh q ∈ B_boxB i
    · rcases hex with ⟨i, hi⟩
      rw [show f_mid q = PB i (f_sh q) from hPallB_in i _ hi] at hbad
      have hPin := hBboxB_sub_N i (hPB_in i _ hi)
      rcases hbad with hA | hbB
      · exact Set.disjoint_left.mp (hB_box i).2.2.1 hPin (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA)))))
      · exact Set.disjoint_left.mp (hB_box i).2.2.1 hPin (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hbB)))))
    · push Not at hex
      rw [show f_mid q = f_sh q from hPallB_out _ hex] at hbad
      exact Set.disjoint_left.mp hf_avoid ⟨q, hq, rfl⟩ hbad
  have hfmid_shell : f_mid '' parabLens2D ⊆ U_shell := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases hex : ∃ i : Fin M_st, f_sh q ∈ B_boxB i
    · rcases hex with ⟨i, hi⟩
      rw [show f_mid q = PB i (f_sh q) from hPallB_in i _ hi]
      exact (hB_box i).2.2.2 (hBboxB_sub_N i (hPB_in i _ hi))
    · push Not at hex
      rw [show f_mid q = f_sh q from hPallB_out _ hex]
      exact hf_shell ⟨q, hq, rfl⟩
  have hfmid_noMB : ∀ q : Euc 2, f_sh q ∉ K_MB → f_mid q ∉ K_MB := fun q hnot hMB => by
    by_cases hex : ∃ i : Fin M_st, f_sh q ∈ B_boxB i
    · rcases hex with ⟨i, hi⟩
      rw [show f_mid q = PB i (f_sh q) from hPallB_in i _ hi] at hMB
      exact Set.disjoint_left.mp (hB_box i).2.2.1 (hBboxB_sub_N i (hPB_in i _ hi)) (Or.inl (Or.inl (Or.inl (Or.inr hMB))))
    · push Not at hex; rw [show f_mid q = f_sh q from hPallB_out _ hex] at hMB; exact hnot hMB
  have hfmid_base_clear : ∀ i : Fin M_st, Disjoint (f_mid '' F_out_B)
      ((st i).baseMap '' (handleToEuc4 '' puncturedDiscBase (st i).toThickened.genus (st i).genus_pos)) := by
    intro i; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hm
    by_cases hex : ∃ k : Fin M_st, f_sh q ∈ B_boxB k
    · rcases hex with ⟨k, hk⟩
      rw [show f_mid q = PB k (f_sh q) from hPallB_in k _ hk] at hm
      by_cases hki : k = i
      · subst hki; exact hPB_clear k q hq hm
      · have hy_th : PB k (f_sh q) ∈ (st i).toThickened.thickening := by rw [(st i).thickening_eq]; exact Or.inl hm
        exact Set.disjoint_left.mp (hB_box k).2.2.1 (hBboxB_sub_N k (hPB_in k _ hk))
          (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Ne.symm hki, hy_th⟩⟩))
    · push Not at hex
      rw [show f_mid q = f_sh q from hPallB_out _ hex] at hm
      have hEq : PB i (f_sh q) = f_sh q := hPB_out i _ (hex i)
      exact hPB_clear i q hq (hEq.symm ▸ hm)
  have hfmid_eq_GB : ∀ (a : Fin N_B) (u : Euc 2), u ∈ r2bUnitSqBdry →
      f_mid (pB a + rsqB a • u) = GB a u := by
    intro a u hu
    obtain ⟨ha_ball, hmb_le, hb_half, hf_eq⟩ := hPullB_bdry a u hu
    have hG_eq := hGB_bdry a u hu
    have hmem_Bi : f_sh (pB a + rsqB a • u) ∈ B_boxB (iB a) := by
      rw [hf_eq]
      exact ⟨_, ⟨(aB a (rsqB a • u), bB a (rsqB a • u)),
        ⟨Metric.self_subset_cthickening _ (hδxB_trim a ha_ball),
         by linarith [hrloB_m (iB a) a rfl, hrloB0 (iB a)], by linarith [(hB_pos (iB a)).2.2.2.1]⟩, rfl⟩, rfl⟩
    rw [show f_mid (pB a + rsqB a • u) = PB (iB a) (f_sh (pB a + rsqB a • u)) from hPallB_in (iB a) _ hmem_Bi,
      hf_eq, hPB_push (iB a) _ (hδxB_trim a ha_ball) _ ((hrloB_m (iB a) a rfl).trans hmb_le)
        (by linarith [(hB_pos (iB a)).2.2.2.1]), hG_eq]
  have hfmid_eq_fsh_torBuf : ∀ (b : Fin N_T) (q : Euc 2), q ∈ Metric.closedBall (pT b) (2 * rbufT b) →
      f_mid q = f_sh q := fun b q hq =>
    hPallB_out (f_sh q) fun i hi => Set.disjoint_left.mp (hrbufT_disj b) ⟨q, hq, rfl⟩
      (Set.mem_iUnion.mpr ⟨i, hBboxB_sub_N i hi⟩)
  -- ===== STEP 5: Torus seam margins & pairwise-disjoint torus pushout boxes =====
  -- Index all tori across all stages by `TorIdx := Σ i : Fin M_st, Fin (st i).toThickened.genus`:
  let TorIdx := Σ i : Fin M_st, Fin (st i).toThickened.genus
  let eTor : Fin (Fintype.card TorIdx) ≃ TorIdx := (Fintype.equivFin TorIdx).symm
  let N_tor : ℕ := Fintype.card TorIdx
  have hTorCast : ∀ (p q : TorIdx), p = q →
      ∀ (P : (i : Fin M_st) → Fin (st i).toThickened.genus → Prop), P p.1 p.2 → P q.1 q.2 := by
    rintro _ _ rfl _ h; exact h
  have hFoutB_mid_cpt : IsCompact (f_mid '' F_out_B) :=
    hFoutB_cpt.image_of_continuousOn (hfmid_cont.mono Set.sdiff_subset)
  have hTorSeam : ∀ t : Fin N_tor, ∃ η_Q > 0,
      ∀ y ∈ f_mid '' F_out_B, ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
        (θ, φ) ∈ torusPunctured2D →
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q →
        y ≠ (st (eTor t).1).torusMap (eTor t).2 (torusThickMap θ.1 φ.1 v.1) := fun t =>
    v6_torus_seam_margin_of_compact (st (eTor t).1) (eTor t).2 hFoutB_mid_cpt (hfmid_base_clear (eTor t).1)
  choose ηQ hηQ0 hηQ_avoid using hTorSeam
  -- Shrink `ηQ t` so EVERY torus hit `b` on `t` satisfies `1/16 + ηQ t < Q(θT b, φT b)`:
  have hηQ_hit_gap : ∀ t : Fin N_tor, ∃ η_t > 0, η_t ≤ ηQ t ∧
      ∀ b : Fin N_T, (⟨iT b, jT b⟩ : TorIdx) = eTor t →
        1 / 16 + η_t < ‖(θT b).1 - torusBaseE0‖ ^ 2 + ‖(φT b).1 - torusBaseE0‖ ^ 2 := by
    intro t
    let S_bt : Finset (Fin N_T) := Finset.univ.filter fun b => (⟨iT b, jT b⟩ : TorIdx) = eTor t
    by_cases hne : S_bt.Nonempty
    · obtain ⟨b₀, hb₀, hmin⟩ := S_bt.exists_min_image
        (fun b => ‖(θT b).1 - torusBaseE0‖ ^ 2 + ‖(φT b).1 - torusBaseE0‖ ^ 2 - 1 / 16) hne
      have hpos : 0 < ‖(θT b₀).1 - torusBaseE0‖ ^ 2 + ‖(φT b₀).1 - torusBaseE0‖ ^ 2 - 1 / 16 := sub_pos.mpr (hqT_gt b₀)
      refine ⟨min (ηQ t) ((‖(θT b₀).1 - torusBaseE0‖ ^ 2 + ‖(φT b₀).1 - torusBaseE0‖ ^ 2 - 1 / 16) / 2),
        lt_min (hηQ0 t) (half_pos hpos), min_le_left _ _, fun b hb => ?_⟩
      have hm := hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
      have hle : min (ηQ t) _ ≤ (‖(θT b₀).1 - torusBaseE0‖ ^ 2 + ‖(φT b₀).1 - torusBaseE0‖ ^ 2 - 1 / 16) / 2 := min_le_right _ _
      linarith
    · exact ⟨ηQ t, hηQ0 t, le_rfl, fun b hb => (hne ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩).elim⟩
  choose ηQt hηQt0 hηQt_le hηQt_hit using hηQ_hit_gap
  -- Closed union of base cap square boundaries (disjoint from ALL tori!):
  let K_BsqBdry : Set M := ⋃ a : Fin N_B, f_mid '' ((fun u => pB a + rsqB a • u) '' r2bUnitSqBdry)
  have hKBsqBdry_cl : IsClosed K_BsqBdry := isClosed_iUnion_of_finite fun a => by
    have hBdry_cpt : IsCompact r2bUnitSqBdry := by
      have hcl : IsClosed r2bUnitSqBdry := isClosed_eq
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)) continuous_const
      exact (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset hcl fun u hu => by
        rw [mem_closedBall_zero_iff]
        have h0 : |u 0| ≤ 1 := (le_max_left _ _).trans_eq hu
        have h1 : |u 1| ≤ 1 := (le_max_right _ _).trans_eq hu
        have : ‖u‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1)]
        nlinarith [norm_nonneg u]
    have hImg_cpt : IsCompact ((fun u => pB a + rsqB a • u) '' r2bUnitSqBdry) :=
      hBdry_cpt.image (continuous_const.add (continuous_const_smul (rsqB a)))
    have hImg_sub : (fun u => pB a + rsqB a • u) '' r2bUnitSqBdry ⊆ parabLens2D := by
      rintro _ ⟨u, hu, rfl⟩
      refine parabLensInt2D_subset_parabLens2D (hrceil_int (Fin.castAdd N_T a) ?_)
      simp only [r2bClosedSq, Set.mem_setOf_eq, pAll, Fin.addCases_left]
      constructor
      · change |pB a 0 + rsqB a * u 0 - pB a 0| ≤ r_ceil (Fin.castAdd N_T a)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqB0 a)]
        calc rsqB a * |u 0| ≤ rsqB a * 1 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans_eq hu) (hrsqB0 a).le
          _ ≤ r_ceil (Fin.castAdd N_T a) := by linarith [hrsqB_ceil a]
      · change |pB a 1 + rsqB a * u 1 - pB a 1| ≤ r_ceil (Fin.castAdd N_T a)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqB0 a)]
        calc rsqB a * |u 1| ≤ rsqB a * 1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans_eq hu) (hrsqB0 a).le
          _ ≤ r_ceil (Fin.castAdd N_T a) := by linarith [hrsqB_ceil a]
    exact (hImg_cpt.image_of_continuousOn (hfmid_cont.mono hImg_sub)).isClosed
  have hKBsqBdry_disj_allSt : Disjoint K_BsqBdry K_allSt := by
    rw [Set.disjoint_left]; rintro _ hm hSt
    rcases Set.mem_iUnion.mp hm with ⟨a, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [hfmid_eq_GB a u hu] at hSt
    exact Set.disjoint_left.mp (hGB_av a) ⟨u, ⟨(le_max_left _ _).trans_eq hu, (le_max_right _ _).trans_eq hu⟩, rfl⟩ (Or.inr hSt)
  -- Closed union of ALL bases:
  let K_allBase : Set M := ⋃ i : Fin M_st, (st i).baseMap ''
    (handleToEuc4 '' puncturedDiscBase (st i).toThickened.genus (st i).genus_pos)
  have hKallBase_cl : IsClosed K_allBase := isClosed_iUnion_of_finite fun i => by
    have hEq : handleToEuc4 '' puncturedDiscBase (st i).toThickened.genus (st i).genus_pos =
        euc2ProdToEuc4 '' (A_ret i ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
      ext z; constructor
      · rintro ⟨⟨⟨u, hu1⟩, ⟨v, hv⟩⟩, hup, rfl⟩
        exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu1, hup⟩, hv⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
        exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    have hK_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase (st i).toThickened.genus (st i).genus_pos) := by
      rw [hEq]
      exact ((v6_stage_Aret_isCompact (st i)).prod (isCompact_closedBall (0 : Euc 2) 1)).image
        euc2ProdToEuc4CLM.continuous
    exact (hK_cpt.image_of_continuousOn ((st i).contMDiffOn_baseMap.continuousOn.mono (st i).base_subset_dom)).isClosed
  -- Inductively pick pairwise-disjoint `εT t` for `t = 0, ..., N_tor - 1`:
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hTorCollars : ∀ (m : ℕ) (hm : m ≤ N_tor),
      ∃ ε_t : Fin m → ℝ,
        (∀ t : Fin m, 0 < ε_t t ∧ ε_t t < 1 / 8) ∧
        (∀ t : Fin m,
          let idx := t.castLE hm
          let i := (eTor idx).1; let j₂ := (eTor idx).2
          let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
            {q | 1 / 16 + ηQt idx / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
          mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t)) ⊆ (st i).torusOpenDom j₂ ∧
          Set.InjOn ((st i).torusMap j₂)
            (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t))) ∧
          Disjoint ((st i).torusMap j₂ '' (mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t))))
            (K_avoid ∪ K_bB ∪ K_MB ∪ (f_sh '' parabLensBdry2D) ∪ K_BsqBdry ∪ K_allBase ∪
              ⋃ (idx' : Fin N_tor) (_ : idx' ≠ idx), (st (eTor idx').1).torusMap (eTor idx').2 '' modelPuncturedTorus4D) ∧
          (st i).torusMap j₂ '' (mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t))) ⊆ U_shell) ∧
        Pairwise (fun t₁ t₂ : Fin m =>
          let idx₁ := t₁.castLE hm; let idx₂ := t₂.castLE hm
          let Q₁ : Set (BoundaryS1 × BoundaryS1) :=
            {q | 1 / 16 + ηQt idx₁ / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
          let Q₂ : Set (BoundaryS1 × BoundaryS1) :=
            {q | 1 / 16 + ηQt idx₂ / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
          Disjoint
            ((st (eTor idx₁).1).torusMap (eTor idx₁).2 '' (mkT '' (Q₁ ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t₁))))
            ((st (eTor idx₂).1).torusMap (eTor idx₂).2 '' (mkT '' (Q₂ ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t₂))))) := by
    intro m; induction m with
    | zero => intro _; exact ⟨Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
    | succ n ih =>
      intro hn_le
      obtain ⟨ε_t, hpos, hbox, hpw⟩ := ih (Nat.le_of_succ_le hn_le)
      let idx_new : Fin N_tor := ⟨n, hn_le⟩
      let i_new := (eTor idx_new).1; let j_new := (eTor idx_new).2
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
      let K_prev : Set M := ⋃ t : Fin n,
        let idx := t.castLE (Nat.le_of_succ_le hn_le)
        let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
          {q | 1 / 16 + ηQt idx / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
        (st (eTor idx).1).torusMap (eTor idx).2 '' (mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t)))
      have hKprev_cl : IsClosed K_prev := isClosed_iUnion_of_finite fun t => by
        let idx := t.castLE (Nat.le_of_succ_le hn_le)
        let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
          {q | 1 / 16 + ηQt idx / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
        have hQ_cpt : IsCompact Q_tr := (isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
        have hDom_sub : mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t t)) ⊆
            (st (eTor idx).1).torusOpenDom (eTor idx).2 :=
          (Set.image_mono (Set.prod_mono (fun q hq => by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + ηQt idx / 2 ≤ _ from hq, hηQt0 idx]) subset_rfl)).trans (hbox t).1
        exact (((hQ_cpt.prod (isCompact_closedBall _ _)).image hmkT_c).image_of_continuousOn
          (((st (eTor idx).1).contMDiffOn_torusMap (eTor idx).2).continuousOn.mono hDom_sub)).isClosed
      let K_forb : Set M := K_avoid ∪ K_bB ∪ K_MB ∪ (f_sh '' parabLensBdry2D) ∪ K_BsqBdry ∪ K_allBase ∪
        (⋃ (idx' : Fin N_tor) (_ : idx' ≠ idx_new), (st (eTor idx').1).torusMap (eTor idx').2 '' modelPuncturedTorus4D) ∪ K_prev
      have hKforb_cl : IsClosed K_forb :=
        (((((((hKavoid_cl.union hKbB_cl).union hKMB_cl).union hBdry_cl).union hKBsqBdry_cl).union hKallBase_cl).union
          (isClosed_iUnion_of_finite fun idx' => isClosed_iUnion_of_finite fun _ =>
            (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
              (((st (eTor idx').1).contMDiffOn_torusMap (eTor idx').2).continuousOn.mono
                ((st (eTor idx').1).torus_subset_dom (eTor idx').2))).isClosed)).union hKprev_cl)
      have hTrim_av : ∀ θ φ : BoundaryS1,
          1 / 16 + ηQt idx_new / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
          ∀ v : ClosedD2, (st i_new).torusMap j_new (torusThickMap θ.1 φ.1 v.1) ∉ K_forb := by
        intro θ φ hQ v hmem
        have hq_mem : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith [hηQt0 idx_new]
        have hq_gt : 1 / 16 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by linarith [hηQt0 idx_new]
        have hy_tor : (st i_new).torusMap j_new (torusThickMap θ.1 φ.1 v.1) ∈
            (st i_new).torusMap j_new '' modelPuncturedTorus4D :=
          ⟨_, ⟨((θ, φ), v), ⟨hq_mem, Set.mem_univ _⟩, rfl⟩, rfl⟩
        have hy_th : (st i_new).torusMap j_new (torusThickMap θ.1 φ.1 v.1) ∈ (st i_new).toThickened.thickening := by
          rw [(st i_new).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j_new, hy_tor⟩)
        have hy_not_base : (st i_new).torusMap j_new (torusThickMap θ.1 φ.1 v.1) ∉
            (st i_new).baseMap '' (handleToEuc4 '' puncturedDiscBase (st i_new).toThickened.genus (st i_new).genus_pos) := by
          intro hB
          have hmem' : (st i_new).torusMap j_new (torusThickMap θ.1 φ.1 v.1) ∈
              ((st i_new).baseMap '' (handleToEuc4 '' puncturedDiscBase (st i_new).toThickened.genus (st i_new).genus_pos)) ∩
              ((st i_new).torusMap j_new '' modelPuncturedTorus4D) := ⟨hB, hy_tor⟩
          rw [(st i_new).base_inter_torus j_new] at hmem'
          rcases hmem' with ⟨_, ⟨q_s, hqs, rfl⟩, hqs_eq⟩
          let e_s : BoundaryS1 := ⟨(punctureRadius (st i_new).toThickened.genus)⁻¹ •
            (q_s.1.1 - punctureCenter (st i_new).toThickened.genus j_new), by
            rw [mem_sphere_zero_iff_norm, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (punctureRadius_pos (st i_new).genus_pos).le),
              show ‖q_s.1.1 - punctureCenter (st i_new).toThickened.genus j_new‖ = punctureRadius (st i_new).toThickened.genus from hqs,
              inv_mul_cancel₀ (punctureRadius_pos (st i_new).genus_pos).ne']⟩
          let pat : attachingRegion := ⟨(boundaryS1ToD2 e_s, q_s.2), e_s.2⟩
          have hps_eq : punctureSeamMap (st i_new).toThickened.genus (st i_new).genus_pos j_new pat = q_s := by
            apply Prod.ext
            · apply Subtype.ext; change punctureCenter _ j_new + punctureRadius _ • e_s.1 = q_s.1.1
              dsimp only [e_s]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos (st i_new).genus_pos).ne', one_smul, add_sub_cancel]
            · rfl
          have hgl := (st i_new).seam_glue j_new pat
          rw [hps_eq] at hgl
          have hEq_t := (st i_new).injOn_torus j_new
            ⟨(((st i_new).seamParam j_new ⟨pat.1.1.1, pat.2⟩).1, pat.1.2),
             ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show _ = (1 / 16 : ℝ) from ((st i_new).seamParam j_new ⟨pat.1.1.1, pat.2⟩).2], Set.mem_univ _⟩, rfl⟩
            ⟨((θ, φ), v), ⟨hq_mem, Set.mem_univ _⟩, rfl⟩
            (hgl.symm.trans hqs_eq)
          have hU1 := r2bTorusUnpack_torusThickMap (θ := ((st i_new).seamParam j_new ⟨pat.1.1.1, pat.2⟩).1.1)
            (φ := ((st i_new).seamParam j_new ⟨pat.1.1.1, pat.2⟩).1.2) (v := pat.1.2.1)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp pat.1.2.2)); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp pat.1.2.2)); linarith)
          have hU2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v.1)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp v.2)); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp v.2)); linarith)
          have hθe : ((st i_new).seamParam j_new ⟨pat.1.1.1, pat.2⟩).1.1.1 = θ.1 := by
            have := congrArg r2bTorusUnpackTheta hEq_t; rwa [hU1.2.2.1, hU2.2.2.1] at this
          have hφe : ((st i_new).seamParam j_new ⟨pat.1.1.1, pat.2⟩).1.2.1 = φ.1 := by
            have := congrArg r2bTorusUnpackPhi hEq_t; rwa [hU1.2.2.2, hU2.2.2.2] at this
          have hbd := ((st i_new).seamParam j_new ⟨pat.1.1.1, pat.2⟩).2
          change ‖_ - torusBaseE0‖ ^ 2 + ‖_ - torusBaseE0‖ ^ 2 = 1 / 16 at hbd
          rw [hθe, hφe] at hbd; linarith
        have hy_not_b : (st i_new).torusMap j_new (torusThickMap θ.1 φ.1 v.1) ∉ Set.range (b i_new).map := by
          rintro ⟨pat, hpat⟩
          refine hy_not_base ⟨handleToEuc4 pat.1, ⟨pat.1, fun j₃ => ?_, rfl⟩, ((st i_new).agrees_b pat).trans hpat⟩
          by_contra hlt; push Not at hlt
          have hltq := punctureBall_norm_lt_quarter (st i_new).genus_pos j₃ hlt.le
          linarith [mem_sphere_zero_iff_norm.mp pat.2]
        rcases hmem with ((((((hA | hbB) | hMB) | hbd) | hBsq) | hBase) | hoth) | hpr
        · exact Set.disjoint_left.mp (hOpen_avoid i_new) ⟨hy_th, hy_not_b⟩ (Or.inl (Or.inl hA))
        · exact Set.disjoint_left.mp (hOpen_avoid i_new) ⟨hy_th, hy_not_b⟩ (Or.inl (Or.inr hbB))
        · exact Set.disjoint_left.mp (hOpen_avoid i_new) ⟨hy_th, hy_not_b⟩ (Or.inr hMB)
        · exact Set.disjoint_left.mp hf_bdry_miss hbd (Set.mem_iUnion.mpr ⟨i_new, hy_th⟩)
        · exact Set.disjoint_left.mp hKBsqBdry_disj_allSt hBsq (Set.mem_iUnion.mpr ⟨i_new, hy_th⟩)
        · rcases Set.mem_iUnion.mp hBase with ⟨k, hk⟩
          by_cases hki : k = i_new
          · subst hki; exact hy_not_base hk
          · exact Set.disjoint_left.mp (hSt_pw hki) (by rw [(st k).thickening_eq]; exact Or.inl hk) hy_th
        · rcases Set.mem_iUnion.mp hoth with ⟨idx', hidx'⟩; rcases Set.mem_iUnion.mp hidx' with ⟨hne, hy'⟩
          by_cases hi : (eTor idx').1 = i_new
          · have hjne : (eTor idx').2 ≠ j_new.cast (by rw [hi]) := fun h => hne (eTor.injective (by
              cases h1 : eTor idx' with | mk i₁ j₁ =>
              cases h2 : eTor idx_new with | mk i₂ j₂ =>
              rw [h1] at hi h; dsimp only [i_new, j_new] at hi h; rw [h2] at hi h
              subst hi; congr 1; exact Fin.ext (congrArg Fin.val h)))
            have htor_pw := (st (eTor idx').1).torus_pw_disjoint hjne
            have hy_tor' : (st i_new).torusMap j_new (torusThickMap θ.1 φ.1 v.1) ∈
                (st (eTor idx').1).torusMap (j_new.cast (by rw [hi])) '' modelPuncturedTorus4D := by
              cases hi; exact hy_tor
            exact Set.disjoint_left.mp htor_pw hy' hy_tor'
          · exact Set.disjoint_left.mp (hSt_pw hi)
              (by rw [(st (eTor idx').1).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨(eTor idx').2, hy'⟩)) hy_th
        · rcases Set.mem_iUnion.mp hpr with ⟨t, ht⟩
          have hne : idx_new ≠ t.castLE (Nat.le_of_succ_le hn_le) := fun h => by
            have := congrArg Fin.val h; dsimp [idx_new] at this; omega
          exact Set.disjoint_left.mp (hbox t).2.2.1 ht
            (Or.inr (Set.mem_iUnion.mpr ⟨idx_new, Set.mem_iUnion.mpr ⟨hne, hy_tor⟩⟩))
      obtain ⟨ε_new, hεn0, hεn_lt, hdom_n, hinj_n, hdisj_n, hsh_n⟩ :=
        v6_stage_trim_torus_collar_4d (st i_new) j_new (hηQt0 idx_new) hKforb_cl hUsh_open
          (fun y hy => hSt_shell i_new (by rw [(st i_new).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j_new, hy⟩)))
          hTrim_av
      refine ⟨Fin.snoc ε_t ε_new, ?_, ?_, ?_⟩
      · intro t; refine Fin.lastCases ?_ (fun j => ?_) t
        · simp only [Fin.snoc_last]; exact ⟨hεn0, hεn_lt⟩
        · simp only [Fin.snoc_castSucc]; exact hpos j
      · intro t; refine Fin.lastCases ?_ (fun j => ?_) t
        · simp only [Fin.snoc_last]
          exact ⟨hdom_n, hinj_n, hdisj_n.mono_right subset_union_left, hsh_n⟩
        · simp only [Fin.snoc_castSucc]; exact hbox j
      · intro t₁ t₂ hne
        refine Fin.lastCases (Fin.lastCases (fun h => (h rfl).elim) (fun j₂ _ => ?_) t₂)
          (fun j₁ => Fin.lastCases (fun _ => ?_) (fun j₂ h => ?_) t₂) t₁ hne
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hdisj_n.mono_right ((Set.subset_iUnion (fun t : Fin n => _) j₂).trans subset_union_right)
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hdisj_n.mono_right ((Set.subset_iUnion (fun t : Fin n => _) j₁).trans subset_union_right)).symm
        · simp only [Fin.snoc_castSucc]; exact hpw (fun heq => h (congrArg Fin.castSucc heq))
  obtain ⟨εT, hT_pos, hT_box, hT_pw⟩ := hTorCollars N_tor le_rfl
  -- ===== STEP 6: For each torus hit `b : Fin N_T`, build pullback, square radius `r_sq_T b ≤ rbufT b`, cap `G_T b` =====
  let tOf : Fin N_T → Fin N_tor := fun b => eTor.symm ⟨iT b, jT b⟩
  have heTor_tOf : ∀ b, eTor (tOf b) = ⟨iT b, jT b⟩ := fun b => eTor.apply_symm_apply _
  have hTorCapBuild : ∀ b : Fin N_T, ∃ (r_sq m_t : ℝ) (a_fn b_fn : Euc 2 → Euc 2) (G_cap : Euc 2 → M),
      0 < r_sq ∧ r_sq ≤ rbufT b ∧ 0 < m_t ∧ m_t ≤ 1 / 2 ∧
      ContinuousOn G_cap r2bUnitSq ∧
      Disjoint (G_cap '' r2bUnitSq) K_bad ∧
      G_cap '' r2bUnitSq ⊆ U_shell ∧
      (∀ u ∈ r2bUnitSq, G_cap u ∈ K_MB → ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_cap (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) ∧
      (∀ u ∈ r2bUnitSqBdry,
        1 / 16 + ηQt (tOf b) ≤ ‖(s32cRotS1 (a_fn (r_sq • u) 0) (θT b)).1 - torusBaseE0‖ ^ 2 +
          ‖(s32cRotS1 (a_fn (r_sq • u) 1) (φT b)).1 - torusBaseE0‖ ^ 2 ∧
        m_t ≤ ‖b_fn (r_sq • u)‖ ∧ ‖b_fn (r_sq • u)‖ ≤ 1 / 2 ∧
        f_sh (pT b + r_sq • u) = (st (iT b)).torusMap (jT b)
          (torusThickMap (s32cRotS1 (a_fn (r_sq • u) 0) (θT b)).1
            (s32cRotS1 (a_fn (r_sq • u) 1) (φT b)).1 (b_fn (r_sq • u))) ∧
        G_cap u = (st (iT b)).torusMap (jT b)
          (torusThickMap (s32cRotS1 (a_fn (r_sq • u) 0) (θT b)).1
            (s32cRotS1 (a_fn (r_sq • u) 1) (φT b)).1
            (((1 + εT (tOf b)) / ‖b_fn (r_sq • u)‖) • b_fn (r_sq • u)))) := by
    intro b
    let t := tOf b
    let i := iT b; let j₂ := jT b
    have ht_eq : eTor t = ⟨i, j₂⟩ := heTor_tOf b
    have hεt0 : 0 < εT t := (hT_pos t).1
    have hQ_gt : 1 / 16 + ηQt t < ‖(θT b).1 - torusBaseE0‖ ^ 2 + ‖(φT b).1 - torusBaseE0‖ ^ 2 :=
      hηQt_hit t b ht_eq.symm
    -- Pick `δ_u > 0` so `u ∈ ball 0 δ_u → 1/16 + ηQt t ≤ Q(rot u₀ θT b, rot u₁ φT b)`:
    have hRotQ_c : Continuous (fun u : Euc 2 =>
        ‖(s32cRotS1 (u 0) (θT b)).1 - torusBaseE0‖ ^ 2 + ‖(s32cRotS1 (u 1) (φT b)).1 - torusBaseE0‖ ^ 2) := by
      have hrot : ∀ (θ : BoundaryS1) (k : Fin 2), Continuous (fun u : Euc 2 => (s32cRotS1 (u k) θ).1) := fun θ k =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun idx => by
          have huk : Continuous (fun u : Euc 2 => u k) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
          fin_cases idx
          · exact ((Real.continuous_cos.comp huk).mul continuous_const).sub ((Real.continuous_sin.comp huk).mul continuous_const)
          · exact ((Real.continuous_sin.comp huk).mul continuous_const).add ((Real.continuous_cos.comp huk).mul continuous_const)
      exact (((hrot (θT b) 0).sub continuous_const).norm.pow 2).add (((hrot (φT b) 1).sub continuous_const).norm.pow 2)
    have hRot0 : 1 / 16 + ηQt t <
        ‖(s32cRotS1 ((0 : Euc 2) 0) (θT b)).1 - torusBaseE0‖ ^ 2 +
        ‖(s32cRotS1 ((0 : Euc 2) 1) (φT b)).1 - torusBaseE0‖ ^ 2 := by
      simpa [s32cRotS1, rotAngle2D_zero] using hQ_gt
    obtain ⟨δ_u, hδu0, hδu_Q⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hRotQ_c) 0 hRot0
    -- Collar clearance on `ball 0 δ_u × {1 < s ≤ 1 + εT t}`:
    have hCol_dom : ∀ u ∈ Metric.ball (0 : Euc 2) δ_u, ∀ s : ℝ, 1 < s → s ≤ 1 + εT t → ∀ w : BoundaryS1,
        torusThickMap (s32cRotS1 (u 0) (θT b)).1 (s32cRotS1 (u 1) (φT b)).1 (s • w.1) ∈ (st i).torusOpenDom j₂ ∧
        (st i).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) (θT b)).1 (s32cRotS1 (u 1) (φT b)).1 (s • w.1)) ∉ K_bad ∧
        (st i).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) (θT b)).1 (s32cRotS1 (u 1) (φT b)).1 (s • w.1)) ∉ K_bB ∧
        (st i).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) (θT b)).1 (s32cRotS1 (u 1) (φT b)).1 (s • w.1)) ∉ K_MB ∧
        (st i).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) (θT b)).1 (s32cRotS1 (u 1) (φT b)).1 (s • w.1)) ∈ U_shell := by
      intro u hu s hs1 hsle w
      let θu := s32cRotS1 (u 0) (θT b); let φu := s32cRotS1 (u 1) (φT b)
      have hQu : 1 / 16 + ηQt t < ‖θu.1 - torusBaseE0‖ ^ 2 + ‖φu.1 - torusBaseE0‖ ^ 2 := hδu_Q hu
      have hQtr : 1 / 16 + ηQt t / 2 ≤ ‖θu.1 - torusBaseE0‖ ^ 2 + ‖φu.1 - torusBaseE0‖ ^ 2 := by linarith [hηQt0 t]
      have hQp : (θu, φu) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith [hηQt0 t]
      have hsw_n : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hbox_t := hT_box t
      -- Transport `hbox_t` across `ht_eq : eTor t = ⟨i, j₂⟩`:
      have hz_dom : mkT ((θu, φu), s • w.1) ∈ (st i).torusOpenDom j₂ :=
        hTorCast (eTor t) ⟨i, j₂⟩ ht_eq (fun i' j' => mkT ((θu, φu), s • w.1) ∈ (st i').torusOpenDom j')
          (hbox_t.1 ⟨((θu, φu), s • w.1), ⟨hQp, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩)
      have hdisj_t : (st i).torusMap j₂ (mkT ((θu, φu), s • w.1)) ∉
          (K_avoid ∪ K_bB ∪ K_MB ∪ (f_sh '' parabLensBdry2D) ∪ K_BsqBdry ∪ K_allBase ∪
            ⋃ (idx' : Fin N_tor) (_ : idx' ≠ t), (st (eTor idx').1).torusMap (eTor idx').2 '' modelPuncturedTorus4D) :=
        hTorCast (eTor t) ⟨i, j₂⟩ ht_eq
          (fun i' j' => (st i').torusMap j' (mkT ((θu, φu), s • w.1)) ∉
            (K_avoid ∪ K_bB ∪ K_MB ∪ (f_sh '' parabLensBdry2D) ∪ K_BsqBdry ∪ K_allBase ∪
              ⋃ (idx' : Fin N_tor) (_ : idx' ≠ t), (st (eTor idx').1).torusMap (eTor idx').2 '' modelPuncturedTorus4D))
          (Set.disjoint_left.mp hbox_t.2.2.1
            ⟨_, ⟨((θu, φu), s • w.1), ⟨hQtr, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩)
      have hsh_t : (st i).torusMap j₂ (mkT ((θu, φu), s • w.1)) ∈ U_shell :=
        hTorCast (eTor t) ⟨i, j₂⟩ ht_eq (fun i' j' => (st i').torusMap j' (mkT ((θu, φu), s • w.1)) ∈ U_shell)
          (hbox_t.2.2.2 ⟨_, ⟨((θu, φu), s • w.1), ⟨hQtr, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩)
      refine ⟨hz_dom, fun hbad => ?_,
        fun hb => hdisj_t (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb)))))),
        fun hm => hdisj_t (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))), hsh_t⟩
      rcases hbad with hA | hSt
      · exact hdisj_t (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA))))))
      · rcases Set.mem_iUnion.mp hSt with ⟨k', hk'⟩
        rw [(st k').thickening_eq] at hk'
        rcases hk' with hB | hTor
        · exact hdisj_t (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k', hB⟩)))
        · rcases Set.mem_iUnion.mp hTor with ⟨j', hj'⟩
          let idx' : Fin N_tor := eTor.symm ⟨k', j'⟩
          by_cases he : idx' = t
          · have hkj : (⟨k', j'⟩ : TorIdx) = ⟨i, j₂⟩ := by
              rw [← ht_eq, ← he]; exact eTor.apply_symm_apply _
            have hk_eq : k' = i := congrArg Sigma.fst hkj
            subst hk_eq
            have hj_eq : j' = j₂ := eq_of_heq (Sigma.mk.inj_iff.mp hkj).2
            subst hj_eq
            rcases hj' with ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hE2⟩
            have hinj_t : Set.InjOn ((st i).torusMap j₂)
                (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εT t))) :=
              hTorCast (eTor t) ⟨i, j₂⟩ ht_eq
                (fun i' j' => Set.InjOn ((st i').torusMap j')
                  (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * εT t))))
                hbox_t.2.1
            have hze := hinj_t
              ⟨((θu, φu), s • w.1), ⟨hQp, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
              ⟨((θ₂, φ₂), v₂.1), ⟨hq₂, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v₂.2])⟩, rfl⟩
              hE2.symm
            have hU1 := (r2bTorusUnpack_torusThickMap (θ := θu) (φ := φu) (v := s • w.1)
              (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (show ‖s • w.1‖ ≤ 1 + 2 * εT t by linarith)); linarith [(hT_pos t).2])
              (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (show ‖s • w.1‖ ≤ 1 + 2 * εT t by linarith)); linarith [(hT_pos t).2])).2.1
            have hU2 := (r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂) (v := v₂.1)
              (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp v₂.2)); linarith)
              (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp v₂.2)); linarith)).2.1
            have hveq : s • w.1 = v₂.1 := by have := congrArg r2bTorusUnpackV hze; rwa [hU1, hU2] at this
            linarith [hsw_n ▸ hveq ▸ mem_closedBall_zero_iff.mp v₂.2]
          · refine hdisj_t (Or.inr (Set.mem_iUnion.mpr ⟨idx', Set.mem_iUnion.mpr ⟨he, ?_⟩⟩))
            exact hTorCast ⟨k', j'⟩ (eTor idx') (eTor.apply_symm_apply _).symm
              (fun i' j' => (st i).torusMap j₂ (mkT ((θu, φu), s • w.1)) ∈ (st i').torusMap j' '' modelPuncturedTorus4D) hj'
    -- Lift torus corridor cap at `(θT b, φT b)` to radius `1 + εT t`:
    obtain ⟨H_all, D_outer, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
      bdyV2_lift_stage_torus_corridor_radius (st i) j₂ hεt0
        (fun s hs1 hsle w => by
          have := (hCol_dom 0 (Metric.mem_ball_self hδu0) s hs1 hsle w).1
          simpa [s32cRotS1, rotAngle2D_zero] using this)
        (fun s hs1 hsle w => by
          have := (hCol_dom 0 (Metric.mem_ball_self hδu0) s hs1 hsle w).2
          simpa [s32cRotS1, rotAngle2D_zero] using this)
        (hCor_tor i j₂ (θT b) (φT b) (hqT_mem b))
    -- Pullback `f_sh` at `pT b`:
    have hpL : pT b ∈ parabLens2D := parabLensInt2D_subset_parabLens2D (hpT_int b)
    have htr := hf_tor_tr i j₂ (pT b) hpL (θT b) (φT b) (hqT_mem b) (hfT_eq b)
    have h0_dom : torusThickMap (θT b).1 (φT b).1 0 ∈ (st i).torusOpenDom j₂ :=
      (st i).torus_subset_dom j₂ ⟨((θT b, φT b), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hqT_mem b, Set.mem_univ _⟩, rfl⟩
    obtain ⟨a_fn, b_fn, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hpull⟩ :=
      v6_torus_transverse_local_pullback_4d (st i).isOpen_torusOpenDom (st i).contMDiffOn_torusMap
        (st i).bij_fderiv_torusMap h0_dom hUsh_f_open (hLens_Ush hpL) hf_cd (hfT_eq b) htr
        hδu0 (show (0 : ℝ) < 1 / 2 by norm_num)
    let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z =>
      (st i).torusMap j₂ (torusThickMap (s32cRotS1 (u 0) (θT b)).1 (s32cRotS1 (u 1) (φT b)).1 ((1 + εT t) • z.1))
    have hΨn_c : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2)
        (Metric.ball (0 : Euc 2) δ_u ×ˢ Set.univ) := by
      have hrot : ∀ (θ : BoundaryS1) (k : Fin 2), Continuous (fun u : Euc 2 => (s32cRotS1 (u k) θ).1) := fun θ k =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun idx => by
          have huk : Continuous (fun u : Euc 2 => u k) := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
          fin_cases idx
          · exact ((Real.continuous_cos.comp huk).mul continuous_const).sub ((Real.continuous_sin.comp huk).mul continuous_const)
          · exact ((Real.continuous_sin.comp huk).mul continuous_const).add ((Real.continuous_cos.comp huk).mul continuous_const)
      have hinner : Continuous (fun p : Euc 2 × BoundaryS1 =>
          torusThickMap (s32cRotS1 (p.1 0) (θT b)).1 (s32cRotS1 (p.1 1) (φT b)).1 ((1 + εT t) • (p.2 : Euc 2))) :=
        s32c_torusThickMap_continuous.comp ((((hrot (θT b) 0).comp continuous_fst).prodMk
          ((hrot (φT b) 1).comp continuous_fst)).prodMk
          ((continuous_subtype_val.comp continuous_snd).const_smul _))
      have hmaps : Set.MapsTo (fun p : Euc 2 × BoundaryS1 =>
          torusThickMap (s32cRotS1 (p.1 0) (θT b)).1 (s32cRotS1 (p.1 1) (φT b)).1 ((1 + εT t) • (p.2 : Euc 2)))
          (Metric.ball (0 : Euc 2) δ_u ×ˢ Set.univ) ((st i).torusOpenDom j₂) :=
        fun p hp => (hCol_dom p.1 hp.1 (1 + εT t) (by linarith) le_rfl p.2).1
      exact ((st i).contMDiffOn_torusMap j₂).continuousOn.comp hinner.continuousOn hmaps
    obtain ⟨r_tay, hrt0, hrt_dom, hCap_all⟩ := bdyV2_transverse_pullback_corridor_cap_sq
      Ψ_norm hδu0 hΨn_c
      (fun u hu z => (hCol_dom u hu (1 + εT t) (by linarith) le_rfl z).2)
      hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij
      H_all D_outer hδa0 (fun z => by rw [hH0 z]; simp [Ψ_norm, s32cRotS1, rotAngle2D_zero])
      hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
    let r_sq : ℝ := min r_tay (rbufT b)
    have hrsq0 : 0 < r_sq := lt_min hrt0 (hrbufT0 b)
    obtain ⟨ha_in, hb_ne, G_cap, hG_c, hG_b, hG_av, hG_sh, hG_vert⟩ :=
      hCap_all r_sq hrsq0 (min_le_left _ _)
    obtain ⟨m_t, hmt0, hmt⟩ := v6_sqBdry_norm_min_pos hrsq0
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hrt_dom) hb_c hb_ne
    have hu_dom : ∀ u ∈ r2bUnitSqBdry, r_sq • u ∈ Metric.ball (0 : Euc 2) r_dom := fun u hu => by
      have h0 : |u 0| ≤ 1 := (le_max_left _ _).trans_eq hu
      have h1 : |u 1| ≤ 1 := (le_max_right _ _).trans_eq hu
      have hun : ‖u‖ ≤ 2 := by
        have : ‖u‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1)]
        nlinarith [norm_nonneg u]
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrsq0.le]
      have : 2 * r_sq < r_dom := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hrt_dom
      nlinarith
    have hmt_le_half : m_t ≤ 1 / 2 := by
      let u0 : Euc 2 := WithLp.toLp 2 ![1, 0]
      have hu0 : u0 ∈ r2bUnitSqBdry := by simp [u0, r2bUnitSqBdry]
      exact (hmt u0 hu0).trans (hpull _ (hu_dom u0 hu0)).2.2.1
    refine ⟨r_sq, m_t, a_fn, b_fn, G_cap, hrsq0, min_le_right _ _, hmt0, hmt_le_half,
      hG_c, hG_av, hG_sh, hG_vert, fun u hu => ?_⟩
    obtain ⟨_, ha_u, hb_u, hf_u⟩ := hpull (r_sq • u) (hu_dom u hu)
    have hbu_ne : b_fn (r_sq • u) ≠ 0 := hb_ne u ⟨(le_max_left _ _).trans_eq hu, (le_max_right _ _).trans_eq hu⟩
      (fun h0 => by subst h0; simp [r2bUnitSqBdry] at hu)
    refine ⟨(hδu_Q ha_u).le, hmt u hu, hb_u, hf_u, ?_⟩
    rw [hG_b u hu]; dsimp only [Ψ_norm]
    congr 2; ext k; simp [r2bProjS1, hbu_ne, smul_smul, div_eq_mul_inv]
  choose rsqT mT aT bT GT hrsqT0 hrsqT_buf hmT0 hmT_half hGT_c hGT_av hGT_sh hGT_vert hGT_bdry using hTorCapBuild
  -- ===== STEP 7: Run ALL `P_tor t` simultaneously → `f_pushed := P_all_tor ∘ f_mid` =====
  let rsqAll : Fin (N_B + N_T) → ℝ := Fin.addCases rsqB rsqT
  let GAll : Fin (N_B + N_T) → Euc 2 → M := Fin.addCases GB GT
  let F_out : Set (Euc 2) := parabLens2D \ ⋃ c : Fin (N_B + N_T), r2bOpenSq (pAll c) (rsqAll c)
  have hFout_sub_B : F_out ⊆ F_out_B := fun q ⟨hqL, hq_out⟩ =>
    ⟨hqL, fun hm => by
      rcases Set.mem_iUnion.mp hm with ⟨a, ha⟩
      exact hq_out (Set.mem_iUnion.mpr ⟨Fin.castAdd N_T a, by simpa [pAll, rsqAll] using ha⟩)⟩
  have hFout_cpt : IsCompact F_out := isCompact_parabLens2D.diff (isOpen_iUnion fun c =>
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const))
  have hFout_mid_cl : IsClosed (f_mid '' F_out) :=
    (hFout_cpt.image_of_continuousOn (hfmid_cont.mono Set.sdiff_subset)).isClosed
  have hTorPushEach : ∀ t : Fin N_tor, ∃ (r_lo : ℝ) (P : C(M, M)),
      0 < r_lo ∧ r_lo < 1 ∧ (∀ b : Fin N_T, tOf b = t → r_lo ≤ mT b) ∧
      (let i := (eTor t).1; let j₂ := (eTor t).2
       let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
         {q | 1 / 16 + ηQt t / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
       let B_t := (st i).torusMap j₂ '' (mkT '' (Q_tr ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * εT t}));
       (∀ x ∉ B_t, P x = x) ∧
       (∀ x ∈ B_t, P x ∈ B_t) ∧
       (∀ θ φ : BoundaryS1, 1 / 16 + ηQt t ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
         ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + εT t →
         P ((st i).torusMap j₂ (torusThickMap θ.1 φ.1 v)) =
           (st i).torusMap j₂ (torusThickMap θ.1 φ.1 (((1 + εT t) / ‖v‖) • v))) ∧
       (∀ q ∈ F_out, P (f_mid q) ∉ (st i).torusMap j₂ '' modelPuncturedTorus4D)) := by
    intro t
    let i := (eTor t).1; let j₂ := (eTor t).2
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
    -- Extract positive normal clearance `r_cl` of `f_mid '' F_out` from `torusCore(i, j₂)`:
    have hFout_noTorCore : ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        (st i).torusMap j₂ (torusThickMap θ.1 φ.1 0) ∉ f_mid '' F_out := by
      rintro θ φ hq ⟨q, hqF, hfq⟩
      by_cases hQ : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * ηQ t
      · exact hηQ_avoid t (f_mid q) ⟨q, hFout_sub_B hqF, rfl⟩ θ φ ⟨0, mem_closedBall_self zero_le_one⟩ hq hQ hfq
      · -- `f_mid q` hits `torusCore(i, j₂)` strictly off seam, so `f_mid q = f_sh q`:
        have hnotB : ∀ k : Fin M_st, f_sh q ∉ B_boxB k := fun k hk => by
          rw [show f_mid q = PB k (f_sh q) from hPallB_in k _ hk] at hfq
          have hPin := hBboxB_sub_N k (hPB_in k _ hk)
          by_cases hki : k = i
          · subst hki
            exact Set.disjoint_left.mp (hBboxB_disj_torCore i) (hPB_in i _ hk)
              (Set.mem_iUnion.mpr ⟨j₂, _, ⟨(θ, φ), hq, rfl⟩, hfq.symm⟩)
          · exact Set.disjoint_left.mp (hB_box k).2.2.1 hPin
              (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Ne.symm hki, by
                rw [(st i).thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _,
                  ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hfq.symm⟩)⟩⟩))
        have hf_eq : f_mid q = f_sh q := hPallB_out _ hnotB
        rw [hf_eq] at hfq
        have hqST : q ∈ S_T_all := Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j₂, hqF.1, θ, φ, hq, hfq⟩⟩
        let b : Fin N_T := eT.symm ⟨q, hST_fin.mem_toFinset.mpr hqST⟩
        have hpb : pT b = q := congrArg Subtype.val (eT.apply_symm_apply ⟨q, hST_fin.mem_toFinset.mpr hqST⟩)
        exact hqF.2 (Set.mem_iUnion.mpr ⟨Fin.natAdd N_B b, by
          simp only [pAll, rsqAll, Fin.addCases_right, hpb]
          exact ⟨by simp [hrsqT0 b], by simp [hrsqT0 b]⟩⟩)
    -- Extract `r_cl` from compactness of `torusPunctured2D`:
    let K_t0 : Set Euc4 := mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))
    have hKt0_cpt : IsCompact K_t0 := (v0_isCompact_torusPunctured2D.prod isCompact_singleton).image hmkT_c
    let U_cl : Set Euc4 := (st i).torusOpenDom j₂ ∩ (st i).torusMap j₂ ⁻¹' (f_mid '' F_out)ᶜ
    have hUcl_open : IsOpen U_cl :=
      ((st i).contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage ((st i).isOpen_torusOpenDom j₂) hFout_mid_cl.isOpen_compl
    obtain ⟨r_u, hru0, hru_sub⟩ := hKt0_cpt.exists_thickening_subset_open hUcl_open (by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at hv; subst v
      exact ⟨(st i).torus_subset_dom j₂ ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩,
        hFout_noTorCore θ φ hq⟩)
    let r_cl : ℝ := min (r_u / 2) (1 / 2)
    have hrcl0 : 0 < r_cl := lt_min (by positivity) (by norm_num)
    have hrcl : ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ < r_cl →
        (st i).torusMap j₂ (torusThickMap θ.1 φ.1 v) ∉ f_mid '' F_out := by
      intro θ φ hq v hv
      have hsub_eq : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 0 =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ.1, ((1 / 4 : ℝ) * v 1) • φ.1) := by
        ext k; fin_cases k <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
      have hsq := s24c_euc2Prod_dist_le (((1 / 4 : ℝ) * v 0) • θ.1) (((1 / 4 : ℝ) * v 1) • φ.1) 0 0
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by ext k; fin_cases k <;> simp [euc2ProdToEuc4]
      rw [h00, dist_zero_right, dist_zero_right, dist_zero_right] at hsq
      have h0 : ‖((1 / 4 : ℝ) * v 0) • θ.1‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
        rw [norm_smul, norm_eq_one_of_boundaryS1 θ, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0) (by norm_num)
      have h1 : ‖((1 / 4 : ℝ) * v 1) • φ.1‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
        rw [norm_smul, norm_eq_one_of_boundaryS1 φ, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1) (by norm_num)
      have hdz : dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 0) < r_u := by
        rw [dist_eq_norm, hsub_eq]; linarith [min_le_left (r_u / 2) (1 / 2 : ℝ)]
      exact (hru_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, hdz⟩)).2
    let S_bt : Finset (Fin N_T) := Finset.univ.filter fun b => tOf b = t
    obtain ⟨r_lo, hrlo0, hrlo_cl, hrlo_m⟩ : ∃ r_lo > 0, r_lo ≤ r_cl ∧ ∀ b : Fin N_T, tOf b = t → r_lo ≤ mT b := by
      by_cases hne : S_bt.Nonempty
      · obtain ⟨b₀, hb₀, hmin⟩ := S_bt.exists_min_image mT hne
        exact ⟨min r_cl (mT b₀), lt_min hrcl0 (hmT0 b₀), min_le_left _ _,
          fun b hb => (min_le_right _ _).trans (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩))⟩
      · exact ⟨r_cl, hrcl0, le_rfl, fun b hb => (hne ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩).elim⟩
    obtain ⟨P, hP_out, hP_push, hP_box, hP_clear⟩ := r2b_torus_radial_pushout_box
      ((st i).isOpen_torusOpenDom j₂) ((st i).contMDiffOn_torusMap j₂) ((st i).bij_fderiv_torusMap j₂)
      (hηQt0 t) hrlo0 (lt_of_le_of_lt hrlo_cl (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
      (hT_pos t).1 ((hT_pos t).2.trans (by norm_num)) (hT_box t).1 (hT_box t).2.1
    refine ⟨r_lo, P, hrlo0, lt_of_le_of_lt hrlo_cl (lt_of_le_of_lt (min_le_right _ _) (by norm_num)), hrlo_m,
      hP_out, ?_, hP_push, fun q hq => hP_clear (f_mid q) fun θ φ v hor hqp hEq => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, t', _, htz, hPz⟩ := hP_box z hz
      rw [hPz]; exact ⟨_, htz, rfl⟩
    · rcases hor with hQ | hv
      · exact hηQ_avoid t (f_mid q) ⟨q, hFout_sub_B hq, rfl⟩ θ φ v hqp (by linarith [hηQt_le t, hηQt0 t]) hEq
      · exact hrcl θ φ hqp v.1 (lt_of_lt_of_le hv hrlo_cl) ⟨q, hq, hEq⟩
  choose rloT PT hrloT0 hrloT1 hrloT_m hPT_out hPT_in hPT_push hPT_clear using hTorPushEach
  let B_boxT (t : Fin N_tor) : Set M := (st (eTor t).1).torusMap (eTor t).2 ''
    (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + ηQt t / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      {v : Euc 2 | rloT t / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * εT t}))
  have hBboxT_sub_N : ∀ t, B_boxT t ⊆ (st (eTor t).1).torusMap (eTor t).2 ''
      (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + ηQt t / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * εT t))) := fun t =>
    Set.image_mono (Set.image_mono (Set.prod_mono subset_rfl fun _ hv => mem_closedBall_zero_iff.mpr hv.2))
  obtain ⟨P_allT, hPallT_in, hPallT_out⟩ := v6_compose_disjoint_support_maps PT B_boxT
    (fun t₁ t₂ hne => (hT_pw hne).mono (hBboxT_sub_N t₁) (hBboxT_sub_N t₂)) hPT_out hPT_in
  let f_pushed : Euc 2 → M := fun q => P_allT (f_mid q)
  have hfp_cont : ContinuousOn f_pushed parabLens2D :=
    P_allT.continuous.continuousOn.comp hfmid_cont (fun _ _ => trivial)
  have hfp_bdry : ∀ q ∈ parabLensBdry2D, f_pushed q = f_sh q := fun q hq => by
    change P_allT (f_mid q) = f_sh q
    rw [hfmid_bdry q hq]
    exact hPallT_out (f_sh q) fun t ht => Set.disjoint_left.mp (hT_box t).2.2.1 (hBboxT_sub_N t ht)
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have hfp_avoid : Disjoint (f_pushed '' parabLens2D) (K_avoid ∪ K_bB) := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hbad
    by_cases hex : ∃ t : Fin N_tor, f_mid q ∈ B_boxT t
    · rcases hex with ⟨t, ht⟩
      rw [show f_pushed q = PT t (f_mid q) from hPallT_in t _ ht] at hbad
      have hPin := hBboxT_sub_N t (hPT_in t _ ht)
      rcases hbad with hA | hbB
      · exact Set.disjoint_left.mp (hT_box t).2.2.1 hPin (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA))))))
      · exact Set.disjoint_left.mp (hT_box t).2.2.1 hPin (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hbB))))))
    · push Not at hex
      rw [show f_pushed q = f_mid q from hPallT_out _ hex] at hbad
      exact Set.disjoint_left.mp hfmid_avoid ⟨q, hq, rfl⟩ hbad
  have hfp_shell : f_pushed '' parabLens2D ⊆ U_shell := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases hex : ∃ t : Fin N_tor, f_mid q ∈ B_boxT t
    · rcases hex with ⟨t, ht⟩
      rw [show f_pushed q = PT t (f_mid q) from hPallT_in t _ ht]
      exact (hT_box t).2.2.2 (hBboxT_sub_N t (hPT_in t _ ht))
    · push Not at hex
      rw [show f_pushed q = f_mid q from hPallT_out _ hex]
      exact hfmid_shell ⟨q, hq, rfl⟩
  have hfp_noMB : ∀ q : Euc 2, f_sh q ∉ K_MB → f_pushed q ∉ K_MB := fun q hnot hMB => by
    by_cases hex : ∃ t : Fin N_tor, f_mid q ∈ B_boxT t
    · rcases hex with ⟨t, ht⟩
      rw [show f_pushed q = PT t (f_mid q) from hPallT_in t _ ht] at hMB
      exact Set.disjoint_left.mp (hT_box t).2.2.1 (hBboxT_sub_N t (hPT_in t _ ht))
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hMB)))))
    · push Not at hex
      rw [show f_pushed q = f_mid q from hPallT_out _ hex] at hMB
      exact hfmid_noMB q hnot hMB
  have hfp_Fout_clear : Disjoint (f_pushed '' F_out) K_allSt := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hSt
    rcases Set.mem_iUnion.mp hSt with ⟨i, hi⟩
    rw [(st i).thickening_eq] at hi
    rcases hi with hBase | hTor
    · by_cases hex : ∃ t : Fin N_tor, f_mid q ∈ B_boxT t
      · rcases hex with ⟨t, ht⟩
        rw [show f_pushed q = PT t (f_mid q) from hPallT_in t _ ht] at hBase
        exact Set.disjoint_left.mp (hT_box t).2.2.1 (hBboxT_sub_N t (hPT_in t _ ht))
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hBase⟩)))
      · push Not at hex
        rw [show f_pushed q = f_mid q from hPallT_out _ hex] at hBase
        exact Set.disjoint_left.mp (hfmid_base_clear i) ⟨q, hFout_sub_B hq, rfl⟩ hBase
    · rcases Set.mem_iUnion.mp hTor with ⟨j₂, hj₂⟩
      let t₀ : Fin N_tor := eTor.symm ⟨i, j₂⟩
      have ht₀_eq : eTor t₀ = ⟨i, j₂⟩ := eTor.apply_symm_apply _
      by_cases hex : ∃ t : Fin N_tor, f_mid q ∈ B_boxT t
      · rcases hex with ⟨t, ht⟩
        rw [show f_pushed q = PT t (f_mid q) from hPallT_in t _ ht] at hj₂
        by_cases htt : t = t₀
        · rw [htt] at hj₂
          exact hTorCast (eTor t₀) ⟨i, j₂⟩ ht₀_eq
            (fun i' j' => PT t₀ (f_mid q) ∉ (st i').torusMap j' '' modelPuncturedTorus4D)
            (hPT_clear t₀ q hq) hj₂
        · refine Set.disjoint_left.mp (hT_box t).2.2.1 (hBboxT_sub_N t (hPT_in t _ ht))
            (Or.inr (Set.mem_iUnion.mpr ⟨t₀, Set.mem_iUnion.mpr ⟨Ne.symm htt, ?_⟩⟩))
          exact hTorCast ⟨i, j₂⟩ (eTor t₀) ht₀_eq.symm
            (fun i' j' => PT t (f_mid q) ∈ (st i').torusMap j' '' modelPuncturedTorus4D) hj₂
      · push Not at hex
        rw [show f_pushed q = f_mid q from hPallT_out _ hex] at hj₂
        have hc := hPT_clear t₀ q hq
        rw [hPT_out t₀ _ (hex t₀)] at hc
        exact hTorCast (eTor t₀) ⟨i, j₂⟩ ht₀_eq
          (fun i' j' => f_mid q ∉ (st i').torusMap j' '' modelPuncturedTorus4D) hc hj₂
  -- Exact boundary match `GAll c u = f_pushed (pAll c + rsqAll c • u)` on `u ∈ r2bUnitSqBdry`!
  have hGAll_bdry : ∀ (c : Fin (N_B + N_T)) (u : Euc 2), u ∈ r2bUnitSqBdry →
      GAll c u = f_pushed (pAll c + rsqAll c • u) := by
    intro c u hu
    refine Fin.addCases (fun a => ?_) (fun b => ?_) c
    · simp only [GAll, pAll, rsqAll, Fin.addCases_left]
      have hmid_eq := hfmid_eq_GB a u hu
      have hnotT : ∀ t : Fin N_tor, f_mid (pB a + rsqB a • u) ∉ B_boxT t := fun t ht =>
        Set.disjoint_left.mp (hT_box t).2.2.1 (hBboxT_sub_N t ht)
          (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, _, ⟨u, hu, rfl⟩, rfl⟩))))
      exact hmid_eq.symm.trans (hPallT_out _ hnotT).symm
    · simp only [GAll, pAll, rsqAll, Fin.addCases_right]
      obtain ⟨hQu, hmt_le, hb_half, hf_eq, hG_eq⟩ := hGT_bdry b u hu
      have hq_in_buf : pT b + rsqT b • u ∈ Metric.closedBall (pT b) (2 * rbufT b) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrsqT0 b).le]
        have h0 : |u 0| ≤ 1 := (le_max_left _ _).trans_eq hu
        have h1 : |u 1| ≤ 1 := (le_max_right _ _).trans_eq hu
        have hun : ‖u‖ ≤ 2 := by
          have : ‖u‖ ^ 2 ≤ 4 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
            nlinarith [sq_abs (u 0), sq_abs (u 1), abs_nonneg (u 0), abs_nonneg (u 1)]
          nlinarith [norm_nonneg u]
        nlinarith [hrsqT_buf b]
      have hmid_eq : f_mid (pT b + rsqT b • u) = f_sh (pT b + rsqT b • u) :=
        hfmid_eq_fsh_torBuf b _ hq_in_buf
      let t := tOf b
      have ht_eq : eTor t = ⟨iT b, jT b⟩ := heTor_tOf b
      have hmem_Bt : f_mid (pT b + rsqT b • u) ∈ B_boxT t := by
        rw [hmid_eq, hf_eq]
        have h1 : (st (iT b)).torusMap (jT b)
            (torusThickMap (s32cRotS1 (aT b (rsqT b • u) 0) (θT b)).1
              (s32cRotS1 (aT b (rsqT b • u) 1) (φT b)).1 (bT b (rsqT b • u))) ∈
            (st (iT b)).torusMap (jT b) '' (mkT ''
              ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + ηQt t / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
                {v : Euc 2 | rloT t / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * εT t})) :=
          ⟨_, ⟨((s32cRotS1 (aT b (rsqT b • u) 0) (θT b), s32cRotS1 (aT b (rsqT b • u) 1) (φT b)), bT b (rsqT b • u)),
            ⟨by linarith [hηQt0 t], by linarith [hrloT_m t b rfl, hrloT0 t], by linarith [(hT_pos t).1]⟩, rfl⟩, rfl⟩
        exact hTorCast ⟨iT b, jT b⟩ (eTor t) ht_eq.symm
          (fun i' j' => (st (iT b)).torusMap (jT b)
              (torusThickMap (s32cRotS1 (aT b (rsqT b • u) 0) (θT b)).1
                (s32cRotS1 (aT b (rsqT b • u) 1) (φT b)).1 (bT b (rsqT b • u))) ∈
            (st i').torusMap j' '' (mkT ''
              ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + ηQt t / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
                {v : Euc 2 | rloT t / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * εT t}))) h1
      change GT b u = P_allT (f_mid (pT b + rsqT b • u))
      rw [hPallT_in t _ hmem_Bt, hmid_eq, hf_eq, hG_eq]
      have hpush := hPT_push t (s32cRotS1 (aT b (rsqT b • u) 0) (θT b))
        (s32cRotS1 (aT b (rsqT b • u) 1) (φT b)) hQu (bT b (rsqT b • u))
        ((hrloT_m t b rfl).trans hmt_le) (by linarith [(hT_pos t).1])
      exact (hTorCast (eTor t) ⟨iT b, jT b⟩ ht_eq
        (fun i' j' => PT t ((st i').torusMap j' (torusThickMap (s32cRotS1 (aT b (rsqT b • u) 0) (θT b)).1
            (s32cRotS1 (aT b (rsqT b • u) 1) (φT b)).1 (bT b (rsqT b • u)))) =
          (st i').torusMap j' (torusThickMap (s32cRotS1 (aT b (rsqT b • u) 0) (θT b)).1
            (s32cRotS1 (aT b (rsqT b • u) 1) (φT b)).1
            (((1 + εT t) / ‖bT b (rsqT b • u)‖) • bT b (rsqT b • u)))) hpush).symm
  -- ===== STEP 8: Call `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor` ONCE! =====
  have hrsqAll0 : ∀ c, 0 < rsqAll c := Fin.addCases hrsqB0 hrsqT0
  have hrsqAll_le : ∀ c, rsqAll c ≤ r_ceil c :=
    Fin.addCases hrsqB_ceil (fun b => (hrsqT_buf b).trans (hrbufT_ceil b))
  obtain ⟨f_core, hfc_cont, _, hfc_bdry, hfc_img, hfc_vert⟩ :=
    v0_parabLens_sq_cut_and_cap_vert_corridor hfp_cont hrsqAll0
      (fun c => (fun q hq => hrceil_int c ⟨hq.1.trans (hrsqAll_le c), hq.2.trans (hrsqAll_le c)⟩))
      (fun c₁ c₂ hne => by
        rw [Set.disjoint_left]; rintro x ⟨h1l, h1r⟩ ⟨h2l, h2r⟩
        have hsep1 := hrceil_sep c₁ c₂ hne.symm
        have hsep2 := hrceil_sep c₂ c₁ hne
        have h1 : |x - pAll c₁ 0| ≤ r_ceil c₁ := abs_le.mpr ⟨by linarith [hrsqAll_le c₁], by linarith [hrsqAll_le c₁]⟩
        have h2 : |x - pAll c₂ 0| ≤ r_ceil c₂ := abs_le.mpr ⟨by linarith [hrsqAll_le c₂], by linarith [hrsqAll_le c₂]⟩
        have htri : |pAll c₂ 0 - pAll c₁ 0| ≤ |x - pAll c₁ 0| + |x - pAll c₂ 0| := by
          have := abs_sub_le (pAll c₂ 0) x (pAll c₁ 0); rw [abs_sub_comm x (pAll c₂ 0)] at this; linarith
        rw [abs_sub_comm (pAll c₁ 0) (pAll c₂ 0)] at hsep2
        linarith)
      (fun q hq _ => fun hb => Set.disjoint_left.mp hfp_avoid ⟨q, hq, rfl⟩ (Or.inr hb))
      (fun c q hq hqx hqy => hfp_noMB q (hrceil_mb c q hq (hqx.trans (hrsqAll_le c)) (by linarith [hrsqAll0 c])))
      GAll (Fin.addCases hGB_c hGT_c) hGAll_bdry (Fin.addCases hGB_vert hGT_vert)
  refine ⟨f_core, hfc_cont, fun p hp => (hfc_bdry p hp).trans (hfp_bdry p hp), ?_, ?_, hfc_vert⟩
  · refine Set.disjoint_left.mpr fun y hy hbad => ?_
    rcases hfc_img hy with ⟨q, hqF, rfl⟩ | hyG
    · rcases hbad with hA | hSt
      · exact Set.disjoint_left.mp hfp_avoid ⟨q, hqF.1, rfl⟩ (Or.inl hA)
      · exact Set.disjoint_left.mp hfp_Fout_clear ⟨q, hqF, rfl⟩ hSt
    · rcases Set.mem_iUnion.mp hyG with ⟨c, hc⟩
      exact Fin.addCases (fun a hc => Set.disjoint_left.mp (hGB_av a) hc hbad)
        (fun b hc => Set.disjoint_left.mp (hGT_av b) hc hbad) c hc
  · refine hfc_img.trans (Set.union_subset ?_ (Set.iUnion_subset fun c => Fin.addCases hGB_sh hGT_sh c))
    exact (Set.image_mono Set.sdiff_subset).trans hfp_shell

end MultiStageGBCorridorEngine

#print axioms v6_compose_disjoint_support_maps
#print axioms v6_stage_base_hit_torus_sep_4d
#print axioms v6_stage_base_annulus_torCore_sep_4d
#print axioms v6_sqBdry_norm_min_pos
#print axioms v6_torus_seam_margin_of_compact
#print axioms v6_pass2B_stage_family_pushout_corridor_4d

end Poincare4DModern.Core
