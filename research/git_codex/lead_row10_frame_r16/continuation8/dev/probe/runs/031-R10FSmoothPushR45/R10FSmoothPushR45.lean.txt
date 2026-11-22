import R10FEngulfingR44
import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy

/-!
# T4 (Part 1) — Smooth Compactly-Supported 4D Tube-Stretch & Chart-Box Engulfing

Proves the smooth 4-dimensional ball-expansion engine on any smooth 4-manifold `W`:
1. `exists_supported_stretch_E4`: compactly supported smooth diffeomorphism of `E₄`
   stretching `tubeBox a r = [0, a] × D³(r)` onto `tubeBox b r = [0, b] × D³(r)`
   inside any open neighborhood `O ⊇ tubeBox b r`.
2. `extendPartialChartDiffeomorph_4D`: extends any compactly supported diffeomorphism
   of `E₄` supported inside `e.target` across an arbitrary `PartialDiffeomorph`
   `e : W → E₄` to a global smooth diffeomorphism `W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W`.
3. `smooth_ball_engulf_tube_step`: expands an open set `B ⊆ W` across a
   chart-straightened tube `e.symm '' tubeBox b r` while fixing `(e.symm '' O)ᶜ`.
4. `tube_engulfing_E4_nonvacuous`: non-vacuous concrete Euclidean demonstration.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function Filter
open scoped Manifold ContDiff Classical

namespace Poincare4D.R10F.R45

open R42 R43 R44

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "H4" => EuclideanHalfSpace 4
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

section EuclideanTubeStretch

/-- Compact 4D tube `[0, L] × D³(r)` inside `E₄` (simultaneously models thickened
1D segments `[0, L] × {0}` and thickened 2D strips `[0, L] × [-r, r] × {0, 0}`). -/
def tubeBox (L r : ℝ) : Set E₄ :=
  {x : E₄ | x 0 ∈ Icc 0 L ∧ (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≤ r ^ 2}

theorem isClosed_tubeBox (L r : ℝ) : IsClosed (tubeBox L r) := by
  have hc (i : Fin 4) : Continuous fun x : E₄ => x i :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  refine (isClosed_Icc.preimage (hc 0)).inter ?_
  exact isClosed_le ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)) continuous_const

theorem isCompact_tubeBox (L r : ℝ) : IsCompact (tubeBox L r) := by
  let R := Real.sqrt (L ^ 2 + r ^ 2)
  refine (isCompact_closedBall (0 : E₄) R).of_isClosed_subset (isClosed_tubeBox L r) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hx0 : (x 0) ^ 2 ≤ L ^ 2 := by nlinarith [hx.1.1, hx.1.2]
  have hsq : ∑ i : Fin 4, (x i) ^ 2 ≤ L ^ 2 + r ^ 2 := by
    rw [Fin.sum_univ_four]; linarith [hx.2]
  have hnorm : ‖x‖ = Real.sqrt (∑ i : Fin 4, (x i) ^ 2) := by
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact Real.sqrt_le_sqrt hsq

private abbrev coord0 : E₄ →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)

private def stretchMap (t : ℝ) (x : E₄) : E₄ :=
  x + ((Real.exp t - 1) * coord0 x) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)

private theorem stretchMap_apply_zero (t : ℝ) (x : E₄) :
    stretchMap t x 0 = Real.exp t * x 0 := by
  simp only [stretchMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coord0,
    EuclideanSpace.proj]
  change x 0 + (Real.exp t - 1) * x 0 * (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = _
  have hs : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 1 := by simp
  rw [hs]; ring

private theorem stretchMap_apply_ne (t : ℝ) (x : E₄) {i : Fin 4} (hi : i ≠ 0) :
    stretchMap t x i = x i := by
  simp only [stretchMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) i = 0 := by simp [hi]
  rw [hs, mul_zero, add_zero]

private theorem stretchMap_inv (t : ℝ) (x : E₄) :
    stretchMap (-t) (stretchMap t x) = x := by
  ext i
  by_cases hi : i = 0
  · subst hi
    rw [stretchMap_apply_zero, stretchMap_apply_zero, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]
  · rw [stretchMap_apply_ne _ _ hi, stretchMap_apply_ne _ _ hi]

private theorem contDiff_stretchPair :
    ContDiff ℝ ∞ (fun z : ℝ × E₄ => (z.1, stretchMap z.1 z.2)) := by
  refine contDiff_fst.prodMk (contDiff_snd.add ?_)
  exact (((Real.contDiff_exp.comp contDiff_fst).sub contDiff_const).mul
    (coord0.contDiff.comp contDiff_snd)).smul contDiff_const

private def stretchFlow : (ℝ × E₄) ≃ₘ[ℝ] (ℝ × E₄) where
  toFun z := (z.1, stretchMap z.1 z.2)
  invFun z := (z.1, stretchMap (-z.1) z.2)
  left_inv z := Prod.ext rfl (stretchMap_inv z.1 z.2)
  right_inv z := Prod.ext rfl (by simpa only [neg_neg] using stretchMap_inv (-z.1) z.2)
  contMDiff_toFun := contDiff_stretchPair.contMDiff
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℝ × E₄) 𝓘(ℝ, ℝ × E₄) ∞ (fun z : ℝ × E₄ => (z.1, stretchMap (-z.1) z.2))
    have hneg : ContDiff ℝ ∞ (fun z : ℝ × E₄ => (-z.1, z.2)) :=
      (contDiff_fst.neg).prodMk contDiff_snd
    have heq : (fun z : ℝ × E₄ => (z.1, stretchMap (-z.1) z.2)) =
        (fun z : ℝ × E₄ => (-z.1, z.2)) ∘ (fun z : ℝ × E₄ => (z.1, stretchMap z.1 z.2)) ∘
        (fun z : ℝ × E₄ => (-z.1, z.2)) := by
      ext z <;> simp
    rw [heq]
    exact (hneg.comp (contDiff_stretchPair.comp hneg)).contMDiff

/-- Compactly supported smooth diffeomorphism of `E₄` stretching `tubeBox a r` onto
`tubeBox b r` (`0 < a ≤ b`) inside ANY open neighborhood `O` of `tubeBox b r`. -/
theorem exists_supported_stretch_E4 {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {O : Set E₄} (hO : IsOpen O) (hsub : tubeBox b r ⊆ O) :
    ∃ (f : E₄ ≃ₘ[ℝ] E₄) (S : Set E₄),
      IsCompact S ∧ S ⊆ O ∧ tubeBox b r ⊆ f '' tubeBox a r ∧
      EqOn f id Sᶜ ∧ EqOn f.symm id Sᶜ := by
  have hb : 0 < b := ha.trans_le hab
  let T := Real.log (b / a)
  have hT : 0 ≤ T := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hexpT : Real.exp T = b / a := Real.exp_log (div_pos hb ha)
  have htrace :
      stretchFlow.toPartialDiffeomorph '' (Icc (0 : ℝ) T ×ˢ tubeBox a r) ⊆ univ ×ˢ O := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change stretchMap t x ∈ O
    refine hsub ⟨⟨?_, ?_⟩, ?_⟩
    · rw [stretchMap_apply_zero]; exact mul_nonneg (Real.exp_pos t).le hx.1.1
    · rw [stretchMap_apply_zero]
      have hexp_le : Real.exp t ≤ b / a := hexpT ▸ Real.exp_le_exp.mpr ht.2
      calc Real.exp t * x 0 ≤ (b / a) * a :=
            mul_le_mul hexp_le hx.1.2 hx.1.1 (div_pos hb ha).le
        _ = b := div_mul_cancel₀ b ha.ne'
    · rw [stretchMap_apply_ne t x (by decide : (1 : Fin 4) ≠ 0),
        stretchMap_apply_ne t x (by decide : (2 : Fin 4) ≠ 0),
        stretchMap_apply_ne t x (by decide : (3 : Fin 4) ≠ 0)]
      exact hx.2
  obtain ⟨V, _, hKV, _, Φ, _, _, _, hΦ, S, hS, hSO, hΦS⟩ :=
    stretchFlow.toPartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers
      (fun _ _ => rfl) (isCompact_tubeBox a r) (fun _ _ => mem_univ _) hO htrace
  refine ⟨Φ T, S, hS, hSO, ?_, (hΦS T).1, (hΦS T).2⟩
  intro y hy
  let x := stretchMap (-T) y
  have hx_mem : x ∈ tubeBox a r := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [stretchMap_apply_zero]; exact mul_nonneg (Real.exp_pos _).le hy.1.1
    · rw [stretchMap_apply_zero, Real.exp_neg, hexpT, inv_div]
      calc (a / b) * y 0 ≤ (a / b) * b :=
            mul_le_mul_of_nonneg_left hy.1.2 (div_pos ha hb).le
        _ = a := div_mul_cancel₀ a hb.ne'
    · rw [stretchMap_apply_ne (-T) y (by decide : (1 : Fin 4) ≠ 0),
        stretchMap_apply_ne (-T) y (by decide : (2 : Fin 4) ≠ 0),
        stretchMap_apply_ne (-T) y (by decide : (3 : Fin 4) ≠ 0)]
      exact hy.2
  refine ⟨x, hx_mem, ?_⟩
  have hact := hΦ T ⟨hT, le_rfl⟩ x (hKV hx_mem)
  have h0 : stretchMap 0 x = x := by
    ext i; by_cases hi : i = 0
    · subst hi; rw [stretchMap_apply_zero, Real.exp_zero, one_mul]
    · rw [stretchMap_apply_ne 0 x hi]
  change Φ T (stretchMap 0 x) = stretchMap T x at hact
  rw [h0] at hact; rw [hact]
  simpa only [x, neg_neg] using stretchMap_inv (-T) y

end EuclideanTubeStretch

section ChartSupportedExtension

/-- Extend ANY compactly supported smooth diffeomorphism `f : E₄ ≃ₘ[ℝ] E₄` (supported
inside `S ⊆ e.target`) across an arbitrary `PartialDiffeomorph` `e : W → E₄` to a
global smooth diffeomorphism `W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W` fixing `(e.symm '' S)ᶜ`. -/
theorem extendPartialChartDiffeomorph_4D {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H4 W] (e : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E₄) W E₄ ∞)
    (f : E₄ ≃ₘ[ℝ] E₄) {S : Set E₄} (hS : IsCompact S) (hSt : S ⊆ e.target)
    (hfix : EqOn f id Sᶜ) (hfix_symm : EqOn f.symm id Sᶜ) :
    ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      (∀ x ∈ e.source, Φ x = e.symm (f (e x))) ∧
      EqOn Φ id (e.symm '' S)ᶜ ∧ EqOn Φ.symm id (e.symm '' S)ᶜ := by
  have hf_maps : MapsTo f e.target e.target :=
    mapsTo_of_fixes_compl f.injective (fun z hz => hfix (fun h => hz (hSt h)))
  have hfs_maps : MapsTo f.symm e.target e.target :=
    mapsTo_of_fixes_compl f.symm.injective (fun z hz => hfix_symm (fun h => hz (hSt h)))
  let K : Set W := e.symm '' S
  have hK_closed : IsClosed K :=
    (hS.image_of_continuousOn (e.contMDiffOn_invFun.continuousOn.mono hSt)).isClosed
  have hK_src : K ⊆ e.source := by rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hSt hz)
  let toF (x : W) : W := if x ∈ e.source then e.symm (f (e x)) else x
  let invF (x : W) : W := if x ∈ e.source then e.symm (f.symm (e x)) else x
  have hto_off : EqOn toF id Kᶜ := fun x hx => by
    by_cases hs : x ∈ e.source
    · dsimp only [toF]; rw [ite_eq_left hs]
      rw [hfix (fun hmem => hx ⟨e x, hmem, e.left_inv hs⟩), id_eq]; exact e.left_inv hs
    · dsimp only [toF]; rw [ite_eq_right hs]; rfl
  have hinv_off : EqOn invF id Kᶜ := fun x hx => by
    by_cases hs : x ∈ e.source
    · dsimp only [invF]; rw [ite_eq_left hs]
      rw [hfix_symm (fun hmem => hx ⟨e x, hmem, e.left_inv hs⟩), id_eq]; exact e.left_inv hs
    · dsimp only [invF]; rw [ite_eq_right hs]; rfl
  have hto_sm : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ toF := fun x => by
    by_cases hs : x ∈ e.source
    · have hev : toF =ᶠ[𝓝 x] (fun y => e.symm (f (e y))) := by
        filter_upwards [e.open_source.mem_nhds hs] with y hy; dsimp only [toF]; rw [ite_eq_left hy]
      exact ((e.contMDiffOn_invFun.contMDiffAt
        (e.open_target.mem_nhds (hf_maps (e.map_source hs)))).comp x
          (f.contMDiff.contMDiffAt.comp x
            (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hs)))).congr_of_eventuallyEq hev
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (by filter_upwards [hK_closed.isOpen_compl.mem_nhds (fun h => hs (hK_src h))] with y hy
            exact hto_off hy)
  have hinv_sm : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ invF := fun x => by
    by_cases hs : x ∈ e.source
    · have hev : invF =ᶠ[𝓝 x] (fun y => e.symm (f.symm (e y))) := by
        filter_upwards [e.open_source.mem_nhds hs] with y hy; dsimp only [invF]; rw [ite_eq_left hy]
      exact ((e.contMDiffOn_invFun.contMDiffAt
        (e.open_target.mem_nhds (hfs_maps (e.map_source hs)))).comp x
          (f.symm.contMDiff.contMDiffAt.comp x
            (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hs)))).congr_of_eventuallyEq hev
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (by filter_upwards [hK_closed.isOpen_compl.mem_nhds (fun h => hs (hK_src h))] with y hy
            exact hinv_off hy)
  let Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        dsimp only [toF, invF]
        by_cases hs : x ∈ e.source
        · have hy : e.symm (f (e x)) ∈ e.source := e.map_target (hf_maps (e.map_source hs))
          rw [ite_eq_left hs, ite_eq_left hy]
          have hr : e (e.symm (f (e x))) = f (e x) := e.right_inv (hf_maps (e.map_source hs))
          rw [show e.symm (f.symm (e (e.symm (f (e x))))) = e.symm (f.symm (f (e x))) from
            congrArg (fun u => e.symm (f.symm u)) hr, f.symm_apply_apply]
          exact e.left_inv hs
        · rw [ite_eq_right hs, ite_eq_right hs]
      right_inv := fun x => by
        dsimp only [toF, invF]
        by_cases hs : x ∈ e.source
        · have hy : e.symm (f.symm (e x)) ∈ e.source := e.map_target (hfs_maps (e.map_source hs))
          rw [ite_eq_left hs, ite_eq_left hy]
          have hr : e (e.symm (f.symm (e x))) = f.symm (e x) := e.right_inv (hfs_maps (e.map_source hs))
          rw [show e.symm (f (e (e.symm (f.symm (e x))))) = e.symm (f (f.symm (e x))) from
            congrArg (fun u => e.symm (f u)) hr, f.apply_symm_apply]
          exact e.left_inv hs
        · rw [ite_eq_right hs, ite_eq_right hs]
      contMDiff_toFun := hto_sm
      contMDiff_invFun := hinv_sm }
  exact ⟨Φ, fun x hs => ite_eq_left hs, hto_off, hinv_off⟩

/-- One smooth 4D tube-engulfing step on ANY smooth 4-manifold `W`: stretches a plug
`e.symm '' tubeBox a r ⊆ B` along a chart-straightened tube `e.symm '' tubeBox b r`
by a smooth ambient diffeomorphism `Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W` supported inside `e.symm '' O`. -/
theorem smooth_ball_engulf_tube_step {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H4 W] (e : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E₄) W E₄ ∞)
    {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) {O : Set E₄} (hO : IsOpen O)
    (hsub : tubeBox b r ⊆ O) (hOt : O ⊆ e.target)
    {B : Set W} (hplug : e.symm '' tubeBox a r ⊆ B) :
    ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      EqOn Φ id (e.symm '' O)ᶜ ∧ EqOn Φ.symm id (e.symm '' O)ᶜ ∧
      e.symm '' tubeBox b r ⊆ Φ '' B := by
  obtain ⟨f, S, hS, hSO, hstretch, hfix, hfix_symm⟩ :=
    exists_supported_stretch_E4 ha hab hO hsub
  obtain ⟨Φ, hΦ_on, hΦ_off, hΦs_off⟩ :=
    extendPartialChartDiffeomorph_4D e f hS (hSO.trans hOt) hfix hfix_symm
  have hSsub : e.symm '' S ⊆ e.symm '' O := image_mono hSO
  refine ⟨Φ, fun x hx => hΦ_off (fun h => hx (hSsub h)),
    fun x hx => hΦs_off (fun h => hx (hSsub h)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hstretch hy
  have hz_t : z ∈ e.target := hOt (hsub ⟨⟨hz.1.1, hz.1.2.trans hab⟩, hz.2⟩)
  have hsrc : e.symm z ∈ e.source := e.map_target hz_t
  refine ⟨e.symm z, hplug ⟨z, hz, rfl⟩, ?_⟩
  rw [hΦ_on _ hsrc]
  exact congrArg (fun u => e.symm (f u)) (e.right_inv hz_t)

/-- Non-vacuous concrete Euclidean demonstration: stretches `[0, 1/2] × D³(1/2)` inside
`unitOpen E₄` to engulf the long tube `[0, 5] × D³(1/2)` by a compactly supported
smooth diffeomorphism of `E₄`. -/
theorem tube_engulfing_E4_nonvacuous :
    ∃ f : E₄ ≃ₘ[ℝ] E₄, tubeBox 5 (1 / 2) ⊆ f '' (unitOpen E₄ : Set E₄) := by
  obtain ⟨f, _, _, _, hstr, _, _⟩ :=
    exists_supported_stretch_E4 (a := 1 / 2) (b := 5) (r := 1 / 2)
      (by norm_num) (by norm_num) isOpen_univ (subset_univ _)
  refine ⟨f, hstr.trans (image_mono fun x hx => ?_)⟩
  change x ∈ ball (0 : E₄) 1; rw [mem_ball_zero_iff]
  have hx0 : (x 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hx.1.1, hx.1.2]
  have hsq : ∑ i : Fin 4, (x i) ^ 2 < 1 := by rw [Fin.sum_univ_four]; nlinarith [hx.2]
  have hnorm : ‖x‖ = Real.sqrt (∑ i : Fin 4, (x i) ^ 2) := by
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hsq)

end ChartSupportedExtension

end Poincare4D.R10F.R45
