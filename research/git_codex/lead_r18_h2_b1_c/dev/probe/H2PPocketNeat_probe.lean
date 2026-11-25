import H2PPocketChart
/-! Smooth regular defining function (`NeatFrontier`) on `A \ openPocket` obtained by
blending the original defining function `N.ρ` with `N.c + (u - 1)` across `2 ≤ u ≤ 4`. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology
section PocketNeat
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
structure PocketInTail (R : OriginalRealization U) (A : Set (W U)) (s : H1.Handle.Side) (lo hi : ℕ) where
  closedPocket : Set (W U)
  openPocket : Set (W U)
  hemiPocket : Set (W U)
  closed_isCompact : IsCompact closedPocket
  open_isOpen : IsOpen openPocket
  hemi_isCompact : IsCompact hemiPocket
  open_sub_closed : openPocket ⊆ closedPocket
  hemi_sub_closed : hemiPocket ⊆ closedPocket
  hemi_eq_diff : closedPocket \ openPocket = hemiPocket
  in_interior : closedPocket ⊆ interior A
  in_band : closedPocket ⊆ H1.band R lo hi
  off_otherSide : Disjoint closedPocket (sideSet U (otherSide s))
  embHomeo : Half5 ≃ₜ closedPocket
  emb_hemi_iff : ∀ q : Half5, (embHomeo q).val ∈ hemiPocket ↔ q.val ∈ Hemi4
  emb_open_iff : ∀ q : Half5, (embHomeo q).val ∈ openPocket ↔ q.val ∈ Half5Open
  emb_side_iff : ∀ q : Half5, (embHomeo q).val ∈ sideSet U s ↔ q.val.2 = 0
  neatNew : H1.NeatFrontier U (A \ openPocket)
  frontier_eq : frontier (A \ openPocket) = frontier A ∪ hemiPocket
  frontier_disjoint : Disjoint (frontier A) hemiPocket
theorem exists_pocketInTail (R : OriginalRealization U) {A : Set (W U)}
    (N : H1.NeatFrontier U A) (s : H1.Handle.Side) {lo hi : ℕ}
    (hz₀ : (interior A ∩ H1.band R lo hi ∩ sideSet U s).Nonempty) :
    Nonempty (PocketInTail R A s lo hi) := by
  classical
  obtain ⟨C⟩ := exists_rawChartPocket R s hz₀
  let e := chartAt Euclidean4 C.p₀
  have hu_cont : ContinuousOn C.u C.G := C.hu_sm.continuousOn
  have hmem_CB4 (x : W U) : x ∈ C.closedBall4 ↔ x ∈ C.G ∧ C.u x ≤ 4 := by rw [C.cb4_def]; rfl
  have hmem_CP (x : W U) : x ∈ C.closedPocket ↔ x ∈ C.G ∧ C.u x ≤ 1 := by rw [C.cp_def]; rfl
  have hmem_OP (x : W U) : x ∈ C.openPocket ↔ x ∈ C.G ∧ C.u x < 1 := by rw [C.op_def]; rfl
  have hmem_HP (x : W U) : x ∈ C.hemiPocket ↔ x ∈ C.G ∧ C.u x = 1 := by rw [C.hp_def]; rfl
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := (⊤ : ℕ∞))
    (isClosed_Ici (a := (4 : ℝ))) (isClosed_Iic (a := (2 : ℝ)))
    (disjoint_left.2 fun t ht4 ht2 => by change (4 : ℝ) ≤ t at ht4; change t ≤ 2 at ht2; linarith)
  have hχ_zero (t : ℝ) (ht : 4 ≤ t) : χ t = 0 := ((mem_nhdsSet_iff_forall.mp hχ0) t ht).self_of_nhds
  have hχ_one (t : ℝ) (ht : t ≤ 2) : χ t = 1 := ((mem_nhdsSet_iff_forall.mp hχ1) t ht).self_of_nhds
  let ρ' : W U → ℝ := fun x => if x ∈ C.G then (1 - χ (C.u x)) * N.ρ x + χ (C.u x) * (N.c + (C.u x - 1)) else N.ρ x
  have hρ'_off_CB4 (x : W U) (hx : x ∉ C.closedBall4) : ρ' x = N.ρ x := by
    dsimp only [ρ']; by_cases hxG : x ∈ C.G
    · rw [if_pos hxG, hχ_zero (C.u x) (not_le.1 fun hle => hx ((hmem_CB4 x).2 ⟨hxG, hle⟩)).le]; ring
    · exact if_neg hxG
  have hρ'_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ' := fun x => by
    by_cases hxG : x ∈ C.G
    · exact ((((contMDiffOn_const.sub (χ.contMDiff.comp_contMDiffOn C.hu_sm)).mul N.smooth.contMDiffOn).add
        ((χ.contMDiff.comp_contMDiffOn C.hu_sm).mul (contMDiffOn_const.add (C.hu_sm.sub contMDiffOn_const)))).contMDiffAt
        (C.hG_open.mem_nhds hxG)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (C.hG_open.mem_nhds hxG) fun y hy => by dsimp only [ρ']; exact if_pos hy)
    · exact N.smooth.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => hxG ((hmem_CB4 x).1 h).1) hρ'_off_CB4)
  have hN_int (y : W U) (hy : y ∈ C.closedBall4) : N.c < N.ρ y :=
    lt_of_le_of_ne ((Set.ext_iff.mp N.eq y).1 (interior_subset (C.hCB4_OG hy).1)) fun heq =>
      (show y ∈ frontier A by rw [H1.neatLevelTarget_holds U A N]; exact heq.symm).2 (C.hCB4_OG hy).1
  have hnew_eq : A \ C.openPocket = {x | N.c ≤ ρ' x} := Set.ext fun x =>
    ⟨fun ⟨hxA, hnop⟩ => by
      change N.c ≤ ρ' x; by_cases hxCB : x ∈ C.closedBall4
      · have hxG := ((hmem_CB4 x).1 hxCB).1; have hu1 : 1 ≤ C.u x := not_lt.1 fun hlt => hnop ((hmem_OP x).2 ⟨hxG, hlt⟩)
        dsimp only [ρ']; rw [if_pos hxG]; have h1 := mul_nonneg (sub_nonneg.2 (hχ (C.u x)).2) (hN_int x hxCB).le
        have h2 := mul_nonneg (hχ (C.u x)).1 (sub_nonneg.2 hu1); linarith
      · rw [hρ'_off_CB4 x hxCB]; exact (Set.ext_iff.mp N.eq x).1 hxA,
     fun hge => by
      change N.c ≤ ρ' x at hge; by_cases hxCB : x ∈ C.closedBall4
      · refine ⟨interior_subset (C.hCB4_OG hxCB).1, fun hop => ?_⟩
        have hu1 := ((hmem_OP x).1 hop).2; dsimp only [ρ'] at hge
        rw [if_pos ((hmem_CB4 x).1 hxCB).1, hχ_one (C.u x) (hu1.le.trans (by norm_num))] at hge; linarith
      · rw [hρ'_off_CB4 x hxCB] at hge
        exact ⟨(Set.ext_iff.mp N.eq x).2 hge, fun hop => by
          have hp' := (hmem_OP x).1 hop; exact hxCB ((hmem_CB4 x).2 ⟨hp'.1, hp'.2.le.trans (by norm_num)⟩)⟩⟩
  have hlevel_iff (x : W U) : ρ' x = N.c ↔ N.ρ x = N.c ∨ x ∈ C.hemiPocket :=
    ⟨fun heq => by
      by_cases hxCB : x ∈ C.closedBall4
      · have hxG := ((hmem_CB4 x).1 hxCB).1; right; refine (hmem_HP x).2 ⟨hxG, ?_⟩
        dsimp only [ρ'] at heq; rw [if_pos hxG] at heq
        by_cases hu2 : C.u x ≤ 2
        · rw [hχ_one (C.u x) hu2] at heq; linarith
        · have hu2' : 2 < C.u x := not_le.1 hu2; by_cases ht0 : χ (C.u x) = 0
          · rw [ht0] at heq; linarith [hN_int x hxCB]
          · have hpos1 := mul_nonneg (sub_nonneg.2 (hχ (C.u x)).2) (hN_int x hxCB).le
            have hpos2 := mul_pos (lt_of_le_of_ne (hχ (C.u x)).1 (Ne.symm ht0)) (show 0 < C.u x - 1 by linarith); linarith
      · left; rwa [hρ'_off_CB4 x hxCB] at heq,
     fun h => h.elim (fun hN0 => by rw [hρ'_off_CB4 x fun hc => (hN_int x hc).ne' hN0, hN0])
      (fun hhm => by
        have hp' := (hmem_HP x).1 hhm
        dsimp only [ρ']; rw [if_pos hp'.1, hχ_one (C.u x) (hp'.2.le.trans (by norm_num)), hp'.2]; ring)⟩
  let g : W U → ℝ := fun y => N.c + (C.u y - 1)
  have hρ'_eq_g (x : W U) (hx : x ∈ C.hemiPocket) : ρ' =ᶠ[𝓝 x] g := by
    have hp' := (hmem_HP x).1 hx
    refine Filter.eventually_of_mem ((hu_cont.isOpen_inter_preimage C.hG_open isOpen_Iio).mem_nhds
      ⟨hp'.1, by change C.u x < 2; rw [hp'.2]; norm_num⟩) fun y hy => ?_
    dsimp only [ρ', g]; rw [if_pos hy.1, hχ_one (C.u y) (le_of_lt hy.2)]; ring
  have hd_quad : HasDerivAt (fun τ : ℝ => N.c + (2 * τ + τ ^ 2)) 2 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_mul 2).add ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add N.c using 1; ring
  have hbot_reg_hemi {p : P} (hp : bottom (U : Set P) p ∈ C.hemiPocket) :
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ, Euclidean4) (fun q : P => ρ' (bottom (U : Set P) q)) p := by
    have hp' := (hmem_HP _).1 hp; cases hs : s
    · subst hs
      have hv0 : vdist U .bottom (bottom (U : Set P) p) = 0 := rfl; have hsq : C.r ^ 2 ≠ 0 := pow_ne_zero 2 C.hr.ne'
      have hnorm : ‖e p - C.c₀‖ ^ 2 = C.r ^ 2 := by
        have hu1 := hp'.2; rw [C.u_def, hv0] at hu1
        change (C.r ^ 2)⁻¹ * (‖e p - C.c₀‖ ^ 2 + 0 ^ 2) = 1 at hu1; nlinarith [mul_inv_cancel₀ hsq]
      let v := e p - C.c₀; have hp_src : p ∈ e.source := C.g_src _ hp'.1; have hpe_t := e.map_source hp_src
      let γP : ℝ → P := fun τ => if e p + τ • v ∈ e.target then e.symm (e p + τ • v) else p
      have hγP0 : γP 0 = p := by dsimp [γP]; rw [zero_smul, add_zero, if_pos hpe_t, e.left_inv hp_src]
      have hev_t : ∀ᶠ τ in 𝓝 (0 : ℝ), e p + τ • v ∈ e.target :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (e.open_target.mem_nhds (by simpa using hpe_t))
      have hγP_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ γP 0 :=
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euclidean4)) (x := C.p₀)).contMDiffAt
          (e.open_target.mem_nhds (by simpa using hpe_t))).comp 0
          ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)).congr_of_eventuallyEq
          (hev_t.mono fun τ hτ => by dsimp [γP]; exact if_pos hτ)
      have hbot_γ : ContinuousAt (fun τ : ℝ => bottom (U : Set P) (γP τ)) 0 :=
        ((bottom (U : Set P)).continuous.continuousAt).comp hγP_sm.continuousAt
      have hev_g := hbot_γ.eventually (show ∀ᶠ y in 𝓝 (bottom (U : Set P) (γP 0)), ρ' y = g y from hγP0.symm ▸ hρ'_eq_g _ hp)
      have hev_fn : ((fun q : P => ρ' (bottom (U : Set P) q)) ∘ γP) =ᶠ[𝓝 (0 : ℝ)] fun τ => N.c + (2 * τ + τ ^ 2) := by
        filter_upwards [hev_t, hev_g, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ hgτ hτn
        change ρ' (bottom (U : Set P) (γP τ)) = _; rw [hgτ]; dsimp only [g, γP]; rw [C.u_def, if_pos hτ]
        have hv_q : vdist U .bottom (bottom (U : Set P) (e.symm (e p + τ • v))) = 0 := rfl
        have hvec : e (bottom (U : Set P) (e.symm (e p + τ • v))).val.1 - C.c₀ = (1 + τ) • v := by
          change e (e.symm (e p + τ • v)) - C.c₀ = (1 + τ) • v; rw [e.right_inv hτ]; dsimp [v]; rw [add_smul, one_smul]; abel
        rw [hv_q, hvec, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hnorm]
        have hmul : (C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) = (1 + τ) ^ 2 := by
          rw [zero_pow two_ne_zero, add_zero, mul_comm ((1 + τ) ^ 2), ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
        change N.c + ((C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) - 1) = _; rw [hmul]; ring
      exact not_critical_of_curve (hρ'_sm.contMDiffAt.comp p (bottom_smooth_map p)) hγP0 hγP_sm
        (hd_quad.congr_of_eventuallyEq hev_fn) (by norm_num)
    · subst hs; have hvlt := C.g_vdist _ hp'.1; change 1 - 0 < (1 : ℝ) / 2 at hvlt; linarith
  have htop_reg_hemi {u_pt : U} (hu_pt : top (U : Set P) u_pt ∈ C.hemiPocket) :
      ¬ Morse.IsCriticalPointAt 𝓘(ℝ, Euclidean4) (fun q : U => ρ' (top (U : Set P) q)) u_pt := by
    have hp' := (hmem_HP _).1 hu_pt
    cases hs : s
    · subst hs; have hvlt := C.g_vdist _ hp'.1; change (1 : ℝ) < 1 / 2 at hvlt; linarith
    · subst hs
      have hv0 : vdist U .top (top (U : Set P) u_pt) = 0 := sub_self 1
      have hsq : C.r ^ 2 ≠ 0 := pow_ne_zero 2 C.hr.ne'
      have hnorm : ‖e u_pt.val - C.c₀‖ ^ 2 = C.r ^ 2 := by
        have hu1 := hp'.2; rw [C.u_def, hv0] at hu1
        change (C.r ^ 2)⁻¹ * (‖e u_pt.val - C.c₀‖ ^ 2 + 0 ^ 2) = 1 at hu1; nlinarith [mul_inv_cancel₀ hsq]
      let v := e u_pt.val - C.c₀
      have hue_VE : e u_pt.val ∈ C.V_E := (C.g_top_VE rfl _ hp'.1).1
      have hu_src : u_pt.val ∈ e.source := C.g_src _ hp'.1
      let γU : ℝ → U := fun τ =>
        if h : e u_pt.val + τ • v ∈ C.V_E then ⟨e.symm (e u_pt.val + τ • v), C.v_symm_U rfl _ h⟩ else u_pt
      have h0_VE : e u_pt.val + (0 : ℝ) • v ∈ C.V_E := by simpa using hue_VE
      have hγU0 : γU 0 = u_pt := (dif_pos h0_VE).trans (Subtype.ext (by
        change e.symm (e u_pt.val + (0 : ℝ) • v) = u_pt.val; rw [zero_smul, add_zero, e.left_inv hu_src]))
      have hev_VE : ∀ᶠ τ in 𝓝 (0 : ℝ), e u_pt.val + τ • v ∈ C.V_E :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (C.hVE_open.mem_nhds (by simpa using hue_VE))
      have hγU_val_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ (fun τ => (γU τ).val) 0 :=
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euclidean4)) (x := C.p₀)).contMDiffAt
          (e.open_target.mem_nhds (by simpa using C.v_sub hue_VE))).comp 0
          ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt)).congr_of_eventuallyEq
          (hev_VE.mono fun τ hτ => by change (γU τ).val = e.symm (e u_pt.val + τ • v); rw [show γU τ = _ from dif_pos hτ])
      have hγU_sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Euclidean4) ∞ γU 0 :=
        contMDiffAt_to_opens (V := U) (IsInducing.subtypeVal.continuousAt_iff.2 hγU_val_sm.continuousAt) hγU_val_sm
      have htop_γ : ContinuousAt (fun τ : ℝ => top (U : Set P) (γU τ)) 0 :=
        ((top (U : Set P)).continuous.continuousAt).comp hγU_sm.continuousAt
      have hev_g := htop_γ.eventually (show ∀ᶠ y in 𝓝 (top (U : Set P) (γU 0)), ρ' y = g y from hγU0.symm ▸ hρ'_eq_g _ hu_pt)
      have hev_fn : ((fun q : U => ρ' (top (U : Set P) q)) ∘ γU) =ᶠ[𝓝 (0 : ℝ)] fun τ => N.c + (2 * τ + τ ^ 2) := by
        filter_upwards [hev_VE, hev_g, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ hgτ hτn
        change ρ' (top (U : Set P) (γU τ)) = _; rw [hgτ]; dsimp only [g, γU]; rw [C.u_def, dif_pos hτ]
        have hv_q : vdist U .top (top (U : Set P) ⟨e.symm (e u_pt.val + τ • v), C.v_symm_U rfl _ hτ⟩) = 0 := sub_self 1
        have hvec : e (top (U : Set P) ⟨e.symm (e u_pt.val + τ • v), C.v_symm_U rfl _ hτ⟩).val.1 - C.c₀ = (1 + τ) • v := by
          change e (e.symm (e u_pt.val + τ • v)) - C.c₀ = (1 + τ) • v
          rw [e.right_inv (C.v_sub hτ)]; dsimp [v]; rw [add_smul, one_smul]; abel
        rw [hv_q, hvec, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, hnorm]
        have hmul : (C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) = (1 + τ) ^ 2 := by
          rw [zero_pow two_ne_zero, add_zero, mul_comm ((1 + τ) ^ 2), ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
        change N.c + ((C.r ^ 2)⁻¹ * ((1 + τ) ^ 2 * C.r ^ 2 + 0 ^ 2) - 1) = _; rw [hmul]; ring
      exact not_critical_of_curve (hρ'_sm.contMDiffAt.comp u_pt (top_smooth_map u_pt)) hγU0 hγU_sm
        (hd_quad.congr_of_eventuallyEq hev_fn) (by norm_num)
  have hamb_reg_hemi {x : W U} (hx : x ∈ C.hemiPocket) : ¬ Morse.IsCriticalPointAt nativeModel ρ' x := by
    have hp' := (hmem_HP x).1 hx
    by_cases hv0 : vdist U s x = 0
    · cases hs : s
      · subst hs; have hx_bot : bottom (U : Set P) x.val.1 = x := Subtype.ext (Prod.ext rfl (Subtype.ext hv0.symm))
        rw [← hx_bot] at hx ⊢
        intro hcrit; apply hbot_reg_hemi hx
        change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (ρ' ∘ fun q : P => bottom (U : Set P) q) x.val.1 = 0
        rw [mfderiv_comp (I := 𝓘(ℝ, Euclidean4)) (I' := nativeModel) (I'' := 𝓘(ℝ)) x.val.1
          (hρ'_sm.contMDiffAt.mdifferentiableAt (by simp))
          ((bottom_smooth_map x.val.1).mdifferentiableAt (by simp)),
          show mfderiv nativeModel 𝓘(ℝ) ρ' (bottom (U : Set P) x.val.1) = 0 from hcrit, ContinuousLinearMap.zero_comp]
      · subst hs; have hlev1 : level U x = 1 := by change 1 - level U x = 0 at hv0; linarith
        let u_pt : U := ⟨x.val.1, (C.g_top_VE rfl x hp'.1).2⟩
        have hx_top : top (U : Set P) u_pt = x := Subtype.ext (Prod.ext rfl (Subtype.ext hlev1.symm))
        rw [← hx_top] at hx ⊢
        intro hcrit; apply htop_reg_hemi hx
        change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (ρ' ∘ fun q : U => top (U : Set P) q) u_pt = 0
        rw [mfderiv_comp (I := 𝓘(ℝ, Euclidean4)) (I' := nativeModel) (I'' := 𝓘(ℝ)) u_pt
          (hρ'_sm.contMDiffAt.mdifferentiableAt (by simp))
          ((top_smooth_map u_pt).mdifferentiableAt (by simp)),
          show mfderiv nativeModel 𝓘(ℝ) ρ' (top (U : Set P) u_pt) = 0 from hcrit, ContinuousLinearMap.zero_comp]
    · have hv_pos : 0 < vdist U s x := lt_of_le_of_ne (vdist_nonneg s x) (Ne.symm hv0)
      have hv_lt : vdist U s x < 1 / 2 := C.g_vdist x hp'.1
      have ha₀ : level U x ∈ Ioo (0 : ℝ) 1 := by
        cases s
        · exact ⟨hv_pos, hv_lt.trans (by norm_num)⟩
        · change 0 < 1 - level U x at hv_pos; change 1 - level U x < 1 / 2 at hv_lt; exact ⟨by linarith, by linarith⟩
      let a₀ := level U x; let δ := min (a₀ / 2) ((1 - a₀) / 2)
      have hδ : 0 < δ := lt_min (by linarith [ha₀.1]) (by linarith [ha₀.2])
      let hfun : ℝ → ℝ := fun τ => a₀ + δ * τ / (1 + τ ^ 2)
      have hh_in (τ : ℝ) : hfun τ ∈ Ioo (0 : ℝ) 1 := by
        have habs : |τ| ≤ (1 + τ ^ 2) / 2 := by nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
        have hd_pos : 0 < 1 + τ ^ 2 := by positivity
        have hdiv : |δ * τ / (1 + τ ^ 2)| ≤ δ / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; nlinarith
        rw [abs_le] at hdiv
        have h1 : δ ≤ a₀ / 2 := min_le_left _ _; have h2 : δ ≤ (1 - a₀) / 2 := min_le_right _ _
        exact ⟨by dsimp [hfun]; linarith, by dsimp [hfun]; linarith⟩
      have hh_sm : ContDiff ℝ ∞ hfun := contDiff_const.add ((contDiff_const.mul contDiff_id).div
        (contDiff_const.add (contDiff_id.pow 2)) fun τ => by positivity)
      let hI : ℝ → unitInterval := fun τ => ⟨hfun τ, (hh_in τ).1.le, (hh_in τ).2.le⟩
      have hhI_sm : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ hI :=
        contMDiff_iff_comp_subtypeVal_Icc.2 ⟨hh_sm.continuous.subtype_mk fun τ => ⟨(hh_in τ).1.le, (hh_in τ).2.le⟩, hh_sm.contMDiff⟩
      let γW : ℝ → W U := fun τ => ⟨(x.val.1, hI τ), Or.inl (hh_in τ).2⟩
      have hγW0 : γW 0 = x := Subtype.ext (Prod.ext rfl (Subtype.ext (by change a₀ + δ * 0 / (1 + 0 ^ 2) = level U x; dsimp [a₀]; ring)))
      have hγW_sm : ContMDiffAt 𝓘(ℝ) nativeModel ∞ γW 0 :=
        contMDiffAt_to_opens (V := CappedBoundary.cappedOpen U)
          (((continuous_const.prodMk hhI_sm.continuous).subtype_mk fun τ => Or.inl (hh_in τ).2).continuousAt)
          (contMDiffAt_const.prodMk (hhI_sm 0))
      have hh_deriv : HasDerivAt hfun δ 0 := by
        have hd1 : HasDerivAt (fun τ : ℝ => δ * τ) δ 0 := by convert (hasDerivAt_id (0 : ℝ)).const_mul δ using 1; ring
        have hd2 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) 0 0 := by convert ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1 using 1; ring
        convert (hd1.div hd2 (by norm_num)).const_add a₀ using 1; ring
      have hev_g : (ρ' ∘ γW) =ᶠ[𝓝 (0 : ℝ)] (g ∘ γW) :=
        hγW_sm.continuousAt.eventually (show ∀ᶠ y in 𝓝 (γW 0), ρ' y = g y from hγW0.symm ▸ hρ'_eq_g x hx)
      let σ : ℝ := H1.Handle.Side.casesOn s 1 (-1)
      have hσ_ne : σ ≠ 0 := by cases s <;> norm_num [σ]
      have hv_deriv : HasDerivAt (fun τ => vdist U s (γW τ)) (σ * δ) 0 := by
        cases s with
        | bottom => change HasDerivAt hfun (1 * δ) 0; convert hh_deriv using 1; ring
        | top => change HasDerivAt (fun τ => 1 - hfun τ) (-1 * δ) 0; convert hh_deriv.const_sub 1 using 1; ring
      have hg_eq : (g ∘ γW) = fun τ => N.c + ((C.r ^ 2)⁻¹ * (‖e x.val.1 - C.c₀‖ ^ 2 + (vdist U s (γW τ)) ^ 2) - 1) :=
        funext fun τ => by dsimp [g]; rw [C.u_def]; rfl
      have hd_g : HasDerivAt (g ∘ γW) ((C.r ^ 2)⁻¹ * (2 * vdist U s x * (σ * δ))) 0 := by
        rw [hg_eq]
        have hd_sq : HasDerivAt (fun τ => (vdist U s (γW τ)) ^ 2) (2 * vdist U s (γW 0) * (σ * δ)) 0 := by
          convert hv_deriv.pow 2 using 1; push_cast; ring
        rw [hγW0] at hd_sq
        convert (((hd_sq.const_add (‖e x.val.1 - C.c₀‖ ^ 2)).const_mul (C.r ^ 2)⁻¹).sub_const 1).const_add N.c using 1; ring
      exact not_critical_of_curve hρ'_sm.contMDiffAt hγW0 hγW_sm (hd_g.congr_of_eventuallyEq hev_g)
        (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 C.hr.ne'))
          (mul_ne_zero (mul_ne_zero two_ne_zero hv_pos.ne') (mul_ne_zero hσ_ne hδ.ne')))
  let neatNew : H1.NeatFrontier U (A \ C.openPocket) :=
    { ρ := ρ', c := N.c, smooth := hρ'_sm, eq := hnew_eq
      regular := fun x hx => (hlevel_iff x).1 hx |>.elim
        (fun hN0 hc => N.regular x hN0 ((H1I1.critical_congr nativeModel (Filter.eventually_of_mem
          (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => (hN_int x h).ne' hN0) hρ'_off_CB4)).1 hc)) hamb_reg_hemi
      bottom_regular := fun p hp => (hlevel_iff _).1 hp |>.elim
        (fun hN0 hc => N.bottom_regular p hN0 ((H1I1.critical_congr 𝓘(ℝ, Euclidean4)
          (((bottom (U : Set P)).continuous.tendsto p).eventually
            (Filter.eventually_of_mem (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => (hN_int _ h).ne' hN0)
              hρ'_off_CB4))).1 hc)) hbot_reg_hemi
      top_regular := fun u_pt hu_pt => (hlevel_iff _).1 hu_pt |>.elim
        (fun hN0 hc => N.top_regular u_pt hN0 ((H1I1.critical_congr 𝓘(ℝ, Euclidean4)
          (((top (U : Set P)).continuous.tendsto u_pt).eventually
            (Filter.eventually_of_mem (C.hCB4_comp.isClosed.isOpen_compl.mem_nhds fun h => (hN_int _ h).ne' hN0)
              hρ'_off_CB4))).1 hc)) htop_reg_hemi }
  have hcp_cb4 : C.closedPocket ⊆ C.closedBall4 := fun x hx => by
    have h := (hmem_CP x).1 hx; exact (hmem_CB4 x).2 ⟨h.1, h.2.trans (by norm_num)⟩
  refine ⟨⟨C.closedPocket, C.openPocket, C.hemiPocket, C.closed_isCompact, C.open_isOpen, C.hemi_isCompact,
    fun x hx => by have h := (hmem_OP x).1 hx; exact (hmem_CP x).2 ⟨h.1, h.2.le⟩,
    fun x hx => by have h := (hmem_HP x).1 hx; exact (hmem_CP x).2 ⟨h.1, h.2.le⟩,
    Set.ext fun x => ⟨fun ⟨hcp, hnop⟩ => by
      have hc := (hmem_CP x).1 hcp
      exact (hmem_HP x).2 ⟨hc.1, le_antisymm hc.2 (not_lt.1 fun hlt => hnop ((hmem_OP x).2 ⟨hc.1, hlt⟩))⟩,
      fun hhp => by
      have hh := (hmem_HP x).1 hhp
      exact ⟨(hmem_CP x).2 ⟨hh.1, hh.2.le⟩, fun hop => hh.2.not_lt ((hmem_OP x).1 hop).2⟩⟩,
    fun x hx => (C.hCB4_OG (hcp_cb4 hx)).1, fun x hx => (C.hCB4_OG (hcp_cb4 hx)).2,
    C.off_otherSide, C.embHomeo, C.emb_hemi_iff, C.emb_open_iff, C.emb_side_iff, neatNew,
    by rw [H1.neatLevelTarget_holds U _ neatNew, H1.neatLevelTarget_holds U A N]; exact Set.ext hlevel_iff,
    disjoint_left.2 fun x hxA hhm => hxA.2 (C.hCB4_OG (hcp_cb4 (by
      have hh := (hmem_HP x).1 hhm; exact (hmem_CP x).2 ⟨hh.1, hh.2.le⟩))).1⟩⟩

end PocketNeat
end Poincare4D.H2N
