import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03A_SurfaceWindingObstruction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Obstruction 8 — Module 03B: Surface-Stage Obstruction Against `SwarmRound2ExactCoreUpdateData`
(`BKKPR15_16Stage4_SwarmTorusV5Close_03B_SurfaceStageObstruction4D`)

Upgrades Module `03A`'s punctured-torus angle lift to arbitrary positive-genus surface stages
`SmoothModelSurfaceStage4D b` and literal `SwarmV5.SwarmRound2ExactCoreUpdateData`:

1. **`v5c_surfaceStage_extends_to_closedD2`**:
   For ANY `S : SmoothModelSurfaceStage4D b` in ANY 4-manifold `M` and ANY continuous `f : M → ℂ`
   nonvanishing on `S.toThickened.coreSurface`, cones each boundary angle lift `θ_j ∘ S.seamParam j`
   across the `g` pairwise-disjoint puncture discs `B(punctureCenter g j, punctureRadius g)`,
   extending `u ↦ f(b.map(u, 0)) / ‖·‖` continuously to `ClosedD2 → S¹ ⊂ ℂ \ {0}`!
2. **`v5c_surfaceStage_not_twoSlit_winding`**:
   No `SmoothModelSurfaceStage4D b` avoiding `{x | f x = 0}` can bound a 2-slit-plane winding-`±1`
   loop under `f`.
3. **`v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`**:
   Direct unconditional `IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)` whenever two B-cap
   outer `w 1 = 0` slabs `Slab(k₁) ∪ Slab(k₂)` cover `{x | L x = 0}` for a continuous linking map
   `L : M → ℂ` whose pullback along the attaching circle `basisA` of `(S1.T k₃)` at puncture `j`
   is a 2-slit-plane winding-`±1` loop in `ℂ \ {0}`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter BigOperators
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SurfaceStageObstruction

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

private lemma v5c_punctureBalls_disjoint {g : ℕ} (hg : 1 ≤ g) {i j : Fin g} (hij : i ≠ j) :
    Disjoint {x : ClosedD2 | ‖(x : Euc 2) - punctureCenter g i‖ ≤ punctureRadius g}
      {x : ClosedD2 | ‖(x : Euc 2) - punctureCenter g j‖ ≤ punctureRadius g} := by
  rw [Set.disjoint_left]; intro x hxi hxj
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
    have hne : (i.1 : ℤ) - (j.1 : ℤ) ≠ 0 := sub_ne_zero.mpr fun h => hij (Fin.ext (Int.ofNat.inj h))
    exact_mod_cast Int.one_le_abs hne
  have hcdist : 1 / (4 * (g : ℝ)) ≤ ‖punctureCenter g i - punctureCenter g j‖ := by
    have hc0 : |(punctureCenter g i - punctureCenter g j) 0| ≤ ‖punctureCenter g i - punctureCenter g j‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
    have heq : (punctureCenter g i - punctureCenter g j) 0 =
        ((i.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
      simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]
      field_simp [hg_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (g : ℝ))] at hc0
    exact (div_le_div_of_nonneg_right hdiff (by positivity)).trans hc0
  have htri : ‖punctureCenter g i - punctureCenter g j‖ ≤
      ‖(x : Euc 2) - punctureCenter g i‖ + ‖(x : Euc 2) - punctureCenter g j‖ := by
    have h1 := dist_triangle (punctureCenter g i) (x : Euc 2) (punctureCenter g j)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (punctureCenter g i) (x : Euc 2)] at h1
    exact h1
  have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
  have hsum : punctureRadius g + punctureRadius g = 1 / (8 * (g : ℝ)) := by
    rw [hrad]; field_simp [hg_pos.ne']; ring
  have hcmp : 1 / (8 * (g : ℝ)) < 1 / (4 * (g : ℝ)) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hxi' : ‖(x : Euc 2) - punctureCenter g i‖ ≤ punctureRadius g := hxi
  have hxj' : ‖(x : Euc 2) - punctureCenter g j‖ ≤ punctureRadius g := hxj
  linarith

private lemma v5c_continuousOn_cone_disc {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : BoundaryS1 → ℝ} (hφ : Continuous φ) :
    let D : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2) - c‖ ≤ ρ}
    let cone : ClosedD2 → ℂ := fun x =>
      if h : (x : Euc 2) = c then 1
      else Complex.exp ((((‖(x : Euc 2) - c‖ / ρ) *
        φ ⟨(‖(x : Euc 2) - c‖)⁻¹ • ((x : Euc 2) - c),
          mem_sphere_zero_iff_norm.mpr (by
            have hn : 0 < ‖(x : Euc 2) - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩ : ℝ) : ℂ) * Complex.I)
    ContinuousOn cone D := by
  intro D cone x _
  by_cases hxc : (x : Euc 2) = c
  · have hcone_x : cone x = 1 := by dsimp only [cone]; simp only [hxc, ↓reduceDIte]
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    obtain ⟨uM, -, huM⟩ := isCompact_univ.exists_isMaxOn
      ⟨⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩, trivial⟩ hφ.abs.continuousOn
    set B : ℝ := |φ uM| + 1
    have hB_pos : 0 < B := by positivity
    let ang : ClosedD2 → ℝ := fun y =>
      if h : (y : Euc 2) = c then 0
      else (‖(y : Euc 2) - c‖ / ρ) *
        φ ⟨(‖(y : Euc 2) - c‖)⁻¹ • ((y : Euc 2) - c),
          mem_sphere_zero_iff_norm.mpr (by
            have hn : 0 < ‖(y : Euc 2) - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩
    have harg_zero : Tendsto ang (𝓝[D] x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hsub_t : Tendsto (fun y : ClosedD2 => ‖(y : Euc 2) - c‖) (𝓝[D] x) (𝓝 0) := by
        have hc : Continuous (fun y : ClosedD2 => ‖(y : Euc 2) - c‖) :=
          (continuous_subtype_val.sub continuous_const).norm
        have h0 : ‖(x : Euc 2) - c‖ = 0 := by rw [hxc, sub_self, norm_zero]
        exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      filter_upwards [hsub_t (Iio_mem_nhds (by positivity : (0 : ℝ) < ε * ρ / B))] with y hy
      rw [Real.dist_eq, sub_zero]; dsimp only [ang]
      split_ifs with hyc
      · simpa using hε
      · rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hρ.le)]
        have hφ_le : ∀ u : BoundaryS1, |φ u| ≤ B := fun u => by
          have hle : |φ u| ≤ |φ uM| := huM (Set.mem_univ u)
          dsimp only [B]; linarith
        have hlt : ‖(y : Euc 2) - c‖ < ε * ρ / B := hy
        have h2 : ‖(y : Euc 2) - c‖ / ρ * B < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hρ]
          have := (lt_div_iff₀ hB_pos).mp hlt; linarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hφ_le _) (div_nonneg (norm_nonneg _) hρ.le)) h2
    have hexp_t : Tendsto (fun y : ClosedD2 => Complex.exp ((ang y : ℂ) * Complex.I)) (𝓝[D] x) (𝓝 1) := by
      have hc : Continuous (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      have h0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
      exact h0 ▸ (hc.tendsto 0).comp harg_zero
    rw [ContinuousWithinAt, hcone_x]
    exact hexp_t.congr fun y => by
      dsimp only [cone, ang]; split_ifs <;> simp
  · have hopen_ne : IsOpen {y : ClosedD2 | (y : Euc 2) ≠ c} :=
      isOpen_ne.preimage continuous_subtype_val
    let dirMap : ClosedD2 → BoundaryS1 := fun y =>
      if h : (y : Euc 2) = c then ⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
      else ⟨(‖(y : Euc 2) - c‖)⁻¹ • ((y : Euc 2) - c),
        mem_sphere_zero_iff_norm.mpr (by
          have hn : 0 < ‖(y : Euc 2) - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩
    have hdir_at : ContinuousAt dirMap x := by
      rw [ContinuousAt, tendsto_subtype_rng]
      have hd : ContinuousAt (fun z : ClosedD2 => (‖(z : Euc 2) - c‖)⁻¹ • ((z : Euc 2) - c)) x :=
        (((continuous_subtype_val.sub continuous_const).norm).continuousAt.inv₀
          (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxc))).smul
          (continuous_subtype_val.sub continuous_const).continuousAt
      have hev : (fun z : ClosedD2 => (dirMap z : Euc 2)) =ᶠ[𝓝 x]
          fun z : ClosedD2 => (‖(z : Euc 2) - c‖)⁻¹ • ((z : Euc 2) - c) :=
        Filter.eventually_of_mem (hopen_ne.mem_nhds hxc) fun z hz => by
          dsimp only [dirMap]; exact congrArg Subtype.val (dite_eq_right fun h => absurd h hz)
      have hval : (dirMap x : Euc 2) = (‖(x : Euc 2) - c‖)⁻¹ • ((x : Euc 2) - c) := by
        dsimp only [dirMap]; exact congrArg Subtype.val (dite_eq_right fun h => absurd h hxc)
      rw [hval]
      exact hd.tendsto.congr' hev.symm
    have hnorm_c : ContinuousAt (fun y : ClosedD2 => ‖(y : Euc 2) - c‖) x :=
      ((continuous_subtype_val.sub continuous_const).norm).continuousAt
    have harg_c : ContinuousAt (fun y : ClosedD2 => (‖(y : Euc 2) - c‖ / ρ) * φ (dirMap y)) x :=
      (hnorm_c.div_const ρ).mul (hφ.continuousAt.comp hdir_at)
    have hexp_c : ContinuousAt (fun y : ClosedD2 =>
        Complex.exp (((((‖(y : Euc 2) - c‖ / ρ) * φ (dirMap y)) : ℝ) : ℂ) * Complex.I)) x :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt.comp harg_c
    have hev_cone : (fun y : ClosedD2 =>
        Complex.exp (((((‖(y : Euc 2) - c‖ / ρ) * φ (dirMap y)) : ℝ) : ℂ) * Complex.I)) =ᶠ[𝓝 x] cone :=
      Filter.eventually_of_mem (hopen_ne.mem_nhds hxc) fun y hy => by
        dsimp only [cone, dirMap]
        rw [dite_eq_right fun h => absurd h hy, dite_eq_right fun h => absurd h hy]
    exact (hexp_c.congr_of_eventuallyEq hev_cone.symm).continuousWithinAt

/-- **Surface-Stage Boundary Extension to `ClosedD2` (`v5c_surfaceStage_extends_to_closedD2`)**:
For ANY `S : SmoothModelSurfaceStage4D b` and ANY continuous `f : M → ℂ` nonvanishing on
`S.toThickened.coreSurface`, the normalized boundary map `u ↦ f (b.map ⟨(u, 0), u.2⟩) / ‖·‖`
extends to a continuous unit-circle map `U : ClosedD2 → ℂ` (`∀ x, ‖U x‖ = 1`). -/
theorem v5c_surfaceStage_extends_to_closedD2
    {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    {f : M → ℂ} (hf_cont : Continuous f)
    (hf_ne : ∀ x ∈ S.toThickened.coreSurface, f x ≠ 0) :
    ∃ U : ClosedD2 → ℂ, Continuous U ∧ (∀ x : ClosedD2, ‖U x‖ = 1) ∧
      ∀ u : BoundaryS1,
        U (boundaryS1ToD2 u) =
          f (b.map ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩) /
            (‖f (b.map ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩)‖ : ℂ) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hρ_pos : 0 < punctureRadius g := punctureRadius_pos hg
  have hcore_sub_tor (j : Fin g) : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
  have htor_lift (j : Fin g) :
      ∃ θ : BoundaryS1 × BoundaryS1 → ℝ, ContinuousOn θ torusPuncturedBdry ∧
        ∀ q ∈ torusPuncturedBdry,
          Complex.exp ((θ q : ℂ) * Complex.I) =
            f (S.torusMap j (torusThickMap q.1.1 q.2.1 0)) /
              (‖f (S.torusMap j (torusThickMap q.1.1 q.2.1 0))‖ : ℂ) := by
    refine v5c_torusPuncturedBdry_angle_lift
      (hf_cont.comp_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono
        ((hcore_sub_tor j).trans (S.torus_subset_dom j)))) fun z hz => ?_
    refine hf_ne _ ?_
    rw [S.coreSurface_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨z, hz, rfl⟩⟩)
  choose θ hθ_cont hθ_exp using htor_lift
  let φ (j : Fin g) (u : BoundaryS1) : ℝ := θ j (S.seamParam j u).1
  have hφ_cont (j : Fin g) : Continuous (φ j) :=
    (hθ_cont j).comp_continuous (continuous_subtype_val.comp (S.seamParam j).continuous)
      fun u => (S.seamParam j u).2
  let D (j : Fin g) : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2) - punctureCenter g j‖ ≤ punctureRadius g}
  let Base : Set ClosedD2 := {x : ClosedD2 | ∀ j : Fin g, punctureRadius g ≤ ‖(x : Euc 2) - punctureCenter g j‖}
  let cone (j : Fin g) (x : ClosedD2) : ℂ :=
    if h : (x : Euc 2) = punctureCenter g j then 1
    else Complex.exp ((((‖(x : Euc 2) - punctureCenter g j‖ / punctureRadius g) *
      φ j ⟨(‖(x : Euc 2) - punctureCenter g j‖)⁻¹ • ((x : Euc 2) - punctureCenter g j),
        mem_sphere_zero_iff_norm.mpr (by
          have hn : 0 < ‖(x : Euc 2) - punctureCenter g j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩ : ℝ) : ℂ) * Complex.I)
  let Ubase (x : ClosedD2) : ℂ :=
    let y := S.baseMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))
    f y / (‖f y‖ : ℂ)
  let U : ClosedD2 → ℂ := fun x =>
    if h : ∃ j : Fin g, x ∈ D j then cone (Classical.choose h) x else Ubase x
  have hU_on_D (j : Fin g) : ∀ x ∈ D j, U x = cone j x := fun x hx => by
    dsimp only [U]
    have hex : ∃ i : Fin g, x ∈ D i := ⟨j, hx⟩
    simp only [hex, ↓reduceDIte]
    have heq : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (v5c_punctureBalls_disjoint hg hne) (Classical.choose_spec hex) hx
    rw [heq]
  have hcone_eq_base (j : Fin g) (x : ClosedD2) (hx : ‖(x : Euc 2) - punctureCenter g j‖ = punctureRadius g) :
      cone j x = Ubase x := by
    have hne : (x : Euc 2) ≠ punctureCenter g j := fun h => by
      rw [h, sub_self, norm_zero] at hx; linarith
    let u : BoundaryS1 := ⟨(‖(x : Euc 2) - punctureCenter g j‖)⁻¹ • ((x : Euc 2) - punctureCenter g j),
      mem_sphere_zero_iff_norm.mpr (by
        have hn : 0 < ‖(x : Euc 2) - punctureCenter g j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩
    have hdiv1 : ‖(x : Euc 2) - punctureCenter g j‖ / punctureRadius g = 1 := by
      rw [hx, div_self hρ_pos.ne']
    have hcone_val : cone j x = Complex.exp ((φ j u : ℂ) * Complex.I) := by
      dsimp only [cone]; rw [dite_eq_right fun h => absurd h hne, hdiv1, one_mul]
    rw [hcone_val]
    have hexp := hθ_exp j (S.seamParam j u).1 (S.seamParam j u).2
    dsimp only [φ]; rw [hexp]
    let p_att : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
    have hseam := S.seam_glue j p_att
    have hpt_eq : punctureSeamMap g hg j p_att = (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change punctureCenter g j + punctureRadius g • ((‖(x : Euc 2) - punctureCenter g j‖)⁻¹ •
        ((x : Euc 2) - punctureCenter g j)) = (x : Euc 2)
      rw [hx, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]
    have hseam' : S.baseMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        S.torusMap j (torusThickMap (S.seamParam j u).1.1.1 (S.seamParam j u).1.2.1 0) := by
      rw [← hpt_eq]
      exact hseam
    dsimp only [Ubase]; rw [hseam']
  have hU_on_Base : ∀ x ∈ Base, U x = Ubase x := fun x hx => by
    dsimp only [U]; split_ifs with hex
    · set j := Classical.choose hex
      have hjD : x ∈ D j := Classical.choose_spec hex
      exact hcone_eq_base j x (le_antisymm hjD (hx j))
    · rfl
  have hBase_ne : ∀ x ∈ Base, f (S.baseMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) ≠ 0 :=
    fun x hx => hf_ne _ (by
      rw [S.coreSurface_eq]; left
      exact ⟨handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hx, rfl⟩, rfl⟩, rfl⟩)
  have hU_cont_Base : ContinuousOn U Base := by
    have hmap : ContinuousOn (fun x : ClosedD2 =>
        S.baseMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) Base :=
      S.contMDiffOn_baseMap.continuousOn.comp
        (isEmbedding_handleToEuc4.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun x hx => S.base_subset_dom ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx, rfl⟩
    have hfB : ContinuousOn (fun x : ClosedD2 =>
        f (S.baseMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)))) Base :=
      hf_cont.comp_continuousOn hmap
    exact (hfB.div (Complex.continuous_ofReal.comp_continuousOn hfB.norm)
      fun x hx => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hBase_ne x hx))).congr hU_on_Base
  have hU_cont_D (j : Fin g) : ContinuousOn U (D j) :=
    (v5c_continuousOn_cone_disc hρ_pos (hφ_cont j)).congr (hU_on_D j)
  have hBase_cl : IsClosed Base := by
    have hEq : Base = ⋂ j : Fin g, {x : ClosedD2 | punctureRadius g ≤ ‖(x : Euc 2) - punctureCenter g j‖} := by
      ext x; simp [Base]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have hD_cl (j : Fin g) : IsClosed (D j) :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hfin_cont : ∀ s : Finset (Fin g), ContinuousOn U (Base ∪ ⋃ j ∈ s, D j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using hU_cont_Base
    | @insert a s _ ih =>
      have hEq : Base ∪ ⋃ j ∈ insert a s, D j = (Base ∪ ⋃ j ∈ s, D j) ∪ D a := by
        ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
        constructor
        · rintro (hb | ⟨j, rfl | hj, hx⟩)
          · exact Or.inl (Or.inl hb)
          · exact Or.inr hx
          · exact Or.inl (Or.inr ⟨j, hj, hx⟩)
        · rintro ((hb | ⟨j, hj, hx⟩) | hx)
          · exact Or.inl hb
          · exact Or.inr ⟨j, Or.inr hj, hx⟩
          · exact Or.inr ⟨a, Or.inl rfl, hx⟩
      rw [hEq]
      exact ih.union_of_isClosed (hU_cont_D a)
        (hBase_cl.union (s.finite_toSet.isClosed_biUnion fun j _ => hD_cl j)) (hD_cl a)
  have hU_cont : Continuous U := by
    rw [← continuousOn_univ]
    refine (hfin_cont Finset.univ).mono fun x _ => ?_
    by_cases h : ∀ j : Fin g, punctureRadius g ≤ ‖(x : Euc 2) - punctureCenter g j‖
    · exact Or.inl h
    · push Not at h; obtain ⟨j, hj⟩ := h
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj.le⟩)
  refine ⟨U, hU_cont, fun x => ?_, fun u => ?_⟩
  · by_cases hx : x ∈ Base
    · rw [hU_on_Base x hx]; dsimp only [Ubase]
      have hne := hBase_ne x hx
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hne)]
    · have hex : ∃ j : Fin g, x ∈ D j := by
        by_contra hno; push Not at hno; exact hx fun j => (lt_of_not_ge (hno j)).le
      obtain ⟨j, hj⟩ := hex
      rw [hU_on_D j x hj]; dsimp only [cone]; split_ifs
      · simp
      · exact Complex.norm_exp_ofReal_mul_I _
  · have hu_Base : boundaryS1ToD2 u ∈ Base := by
      have hmem : (boundaryS1ToD2 u, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ puncturedDiscBase g hg :=
        outerAnnulus_subset_puncturedDiscBase g hg
          (by change (1 / 4 : ℝ) ≤ ‖(u : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)
      exact fun j => hmem j
    rw [hU_on_Base _ hu_Base]; dsimp only [Ubase]
    let p_att : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
    have hag : S.baseMap (handleToEuc4 p_att.1) = b.map p_att := S.agrees_b p_att
    rw [hag]

/-- **Surface-Stage 2-Slit-Plane Winding Obstruction (`v5c_surfaceStage_not_twoSlit_winding`)**. -/
theorem v5c_surfaceStage_not_twoSlit_winding
    {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    {f : M → ℂ} (hf_cont : Continuous f)
    (hf_ne : ∀ x ∈ S.toThickened.coreSurface, f x ≠ 0)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_per : h 0 = h 1)
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 < (f (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).re)
    (hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      ¬ (0 ≤ (f (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).re ∧
          (f (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).im = 0))
    (h0_im : (f (b.map ⟨(boundaryS1ToD2 (h 0), ⟨0, mem_closedBall_self zero_le_one⟩), (h 0).2⟩)).im < 0)
    (hHalf_im : 0 < (f (b.map ⟨(boundaryS1ToD2 (h (1 / 2)), ⟨0, mem_closedBall_self zero_le_one⟩), (h (1 / 2)).2⟩)).im) :
    False := by
  obtain ⟨U, hU_cont, hU_norm, hU_bdy⟩ := v5c_surfaceStage_extends_to_closedD2 S hf_cont hf_ne
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl_mem (s : ℝ) : cl s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let conePt : ℝ × ℝ → ClosedD2 := fun p =>
    ⟨cl p.1 • (h p.2 : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hcl_mem p.1).1, mem_sphere_zero_iff_norm.mp (h p.2).2, mul_one]
      exact (hcl_mem p.1).2)⟩
  let H : ℝ × ℝ → ℂ := fun p => U (conePt p)
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hval_cont : ContinuousOn (fun p : ℝ × ℝ => (conePt p : Euc 2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (hcl_c.comp continuous_fst).continuousOn.smul
        (continuous_subtype_val.comp_continuousOn (hh_cont.comp continuousOn_snd fun _ hp => (by exact hp.2)))
    have hmap : ContinuousOn conePt (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := fun p hp =>
      tendsto_subtype_rng.mpr (hval_cont p hp)
    exact hU_cont.comp_continuousOn hmap
  have hH_top (t : ℝ) :
      H (1, t) =
        f (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩) /
          (‖f (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)‖ : ℂ) := by
    have hpt : conePt (1, t) = boundaryS1ToD2 (h t) := by ext; simp [conePt, cl, boundaryS1ToD2]
    dsimp only [H]; rw [hpt]; exact hU_bdy (h t)
  have hnorm_pos (t : ℝ) :
      0 < ‖f (b.map ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)‖ := by
    refine norm_pos_iff.mpr (hf_ne _ ?_)
    rw [S.coreSurface_eq]; left
    let p_att : attachingRegion := ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩
    refine ⟨handleToEuc4 p_att.1,
      ⟨p_att.1, ⟨outerAnnulus_subset_puncturedDiscBase S.toThickened.genus S.genus_pos
        (by change (1 / 4 : ℝ) ≤ ‖(h t : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp (h t).2]; norm_num), rfl⟩, rfl⟩,
      S.agrees_b p_att⟩
  refine v5c_not_nullhomotopic_two_slit_loop H hH_cont
    (fun s _ t _ => norm_pos_iff.mp (by rw [hU_norm]; exact one_pos))
    (fun s _ => by dsimp only [H, conePt]; simp [hh_per])
    (fun t _ => by dsimp only [H, conePt]; congr 1; ext; simp [cl])
    (fun t ht => by
      rw [hH_top t, Complex.div_ofReal_re]
      exact div_pos (hFirst t ht) (hnorm_pos t))
    (fun t ht ⟨hre, him⟩ => by
      rw [hH_top t] at hre him
      rw [Complex.div_ofReal_re] at hre
      rw [Complex.div_ofReal_im] at him
      have hp := hnorm_pos t
      exact hSecond t ht ⟨(div_nonneg_iff.mp hre).elim (fun h => h.1) (fun h => by linarith),
        (div_eq_zero_iff.mp him).resolve_right hp.ne'⟩)
    (by
      rw [hH_top 0, Complex.div_ofReal_im]
      exact div_neg_of_neg_of_pos h0_im (hnorm_pos 0))
    (by
      rw [hH_top (1 / 2), Complex.div_ofReal_im]
      exact div_pos hHalf_im (hnorm_pos (1 / 2)))

/-- **Direct Unconditional `SwarmRound2ExactCoreUpdateData` Obstruction
(`v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs`)**:
Whenever ANY two B-cap outer `w 1 = 0` slabs `Slab(k₁) ∪ Slab(k₂)` cover `{x : M | L x = 0}` for a
continuous linking map `L : M → ℂ` whose pullback along the attaching circle `basisA` of `(S1.T k₃)`
at puncture `j` is a 2-slit-plane winding-`±1` loop in `ℂ \ {0}`, the target
`SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1` is **literally empty**! -/
theorem v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs
    [SecondCountableTopology M]
    {η η_branch η_capB : ControlRadius}
    {r : M → HalfLine} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (k₁ k₂ k₃ : Qv.Q.S.κ) (j : Fin (S1.T k₃).stage.toThickened.genus)
    {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ x : M, L x = 0 →
      x ∈ (Qv.Q.cornerChart k₁).chart.scaledEmbed ''
          (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) ∨
      x ∈ (Qv.Q.cornerChart k₂).chart.scaledEmbed ''
          (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}))
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_per : h 0 = h 1)
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 < (L (((S1.T k₃).stage.toThickened.basisA j).map
        ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).re)
    (hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      ¬ (0 ≤ (L (((S1.T k₃).stage.toThickened.basisA j).map
            ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).re ∧
          (L (((S1.T k₃).stage.toThickened.basisA j).map
            ⟨(boundaryS1ToD2 (h t), ⟨0, mem_closedBall_self zero_le_one⟩), (h t).2⟩)).im = 0))
    (h0_im : (L (((S1.T k₃).stage.toThickened.basisA j).map
      ⟨(boundaryS1ToD2 (h 0), ⟨0, mem_closedBall_self zero_le_one⟩), (h 0).2⟩)).im < 0)
    (hHalf_im : 0 < (L (((S1.T k₃).stage.toThickened.basisA j).map
      ⟨(boundaryS1ToD2 (h (1 / 2)), ⟨0, mem_closedBall_self zero_le_one⟩), (h (1 / 2)).2⟩)).im) :
    IsEmpty (SwarmV5.SwarmRound2ExactCoreUpdateData (η_branch := η_branch) (η_capB := η_capB) S2_r1) := by
  refine ⟨fun U => ?_⟩
  have hslab_sub (k : Qv.Q.S.κ) :
      (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) ⊆
        SwarmV5.swarmRound2ExactDualCore Qv k (U.M_B k) := by
    rintro _ ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
    left; right
    exact ⟨p, ⟨hp1, hp2⟩, U.hMB_collar k p hp1⟩
  have hcore_sub_body : (S2_r1.GA k₃ j).stage.toThickened.coreSurface ⊆ (S2_r1.GA k₃ j).bodyCarrier :=
    ((S2_r1.GA k₃ j).stage.toThickened.coreSurface_subset).trans
      (subset_union_of_subset_left subset_union_left _)
  have hL_ne : ∀ x ∈ (S2_r1.GA k₃ j).stage.toThickened.coreSurface, L x ≠ 0 := fun x hx h0 => by
    rcases hL_zero x h0 with h1 | h2
    · exact Set.disjoint_left.mp (U.hS2Body_clear_exact k₁ k₃ j).1 (hcore_sub_body hx) (hslab_sub k₁ h1)
    · exact Set.disjoint_left.mp (U.hS2Body_clear_exact k₂ k₃ j).1 (hcore_sub_body hx) (hslab_sub k₂ h2)
  exact v5c_surfaceStage_not_twoSlit_winding (S2_r1.GA k₃ j).stage hL_cont hL_ne h hh_cont hh_per
    hFirst hSecond h0_im hHalf_im

end SurfaceStageObstruction

#print axioms v5c_surfaceStage_extends_to_closedD2
#print axioms v5c_surfaceStage_not_twoSlit_winding
#print axioms v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs

end SwarmV5Close

end Poincare4DModern.Core
