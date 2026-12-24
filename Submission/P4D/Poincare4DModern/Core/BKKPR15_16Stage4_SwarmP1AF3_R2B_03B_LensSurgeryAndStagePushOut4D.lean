import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_02_TightWhitneySmooth4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CLI_F3_SUB3_2 — Frontier #3 Stage-4 Sub3.2: Lens Multi-Disc Surgery, Transverse Meridian Extraction, and Single-Chart Radial Push-Outs
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_03B_LensSurgeryAndStagePushOut4D`)

Provides the self-contained, interface-independent geometric surgery and push-out primitives
building on `R2B_03A` (all unconditional, zero `sorry`, standard axioms only):

1. **`r2b_replace_multi_discs_on_lens`**: finite multi-disc surgery on `parabLens2D` replacing
   finitely many pairwise-disjoint interior balls `closedBall (c i) (ρ i) ⊆ parabLensInt2D` with
   arbitrary continuous capping discs `D i : C(ClosedD2, M)` while fixing `parabLensBdry2D`
   and `parabLens2D \ ⋃ i, ball (c i) (ρ i)` verbatim.
2. **`r2b_transverse_hit_to_meridian_circle`** & **`r2b_transverse_hit_meridian_cap_glue`**:
   given a smooth 4D regular immersion `Ψ : U_Ψ → M` and a smooth 2D map `f : U_f → M` meeting
   `Ψ(·, 0)` transversely at `f p₀ = Ψ(x₀, 0)`, extracts `(ρ, r₀, sgn, H)` homotoping
   `z ↦ f (p₀ + ρ • z)` to the normal meridian `z ↦ Ψ (x₀, r₀ • (if sgn then z else r2bReflS1 z))`
   inside `V_x × {0 < ‖v‖ ≤ r₀}`, and glues any meridian cap `D_mer` directly onto `∂ball p₀ ρ`.
3. **`r2bTorusLocalMap`** & **`r2b_open_image_of_local_diffeo`**:
   smooth local 4D coordinate chart around any `(θ₀, φ₀) ∈ torusPuncturedInt2D` with bijective
   derivative at `(0, 0)`, plus open-image theorem for smooth 4D local diffeomorphisms.
4. **`r2b_chart_radial_pushout_box`** & **`r2b_torus_radial_pushout_box`**:
   globally continuous bump-supported radial push-outs `P : C(M, M)` clearing `A × ClosedD2`
   (respectively `{Q(θ, φ) ≥ 1/16 + η_Q} × ClosedD2`) onto `{‖v‖ = 1 + ε}` while acting as `id`
   outside a prescribed compact tubular collar box.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Finite Multi-Disc Surgery on `parabLens2D` -/

section LensMultiDiscSurgery

variable {M : Type*} [MetricSpace M]

/-- **Finite Multi-Disc Surgery on `parabLens2D` (`r2b_replace_multi_discs_on_lens`)**:
Replaces finitely many pairwise-disjoint interior closed balls `closedBall (c i) (ρ i) ⊆ parabLensInt2D`
with continuous capping discs `D i : C(ClosedD2, M)` agreeing with `f` on each sphere
`∂ball (c i) (ρ i)`, preserving `f` on `parabLens2D \ ⋃ i, ball (c i) (ρ i)` (including all of
`parabLensBdry2D`) and yielding a continuous map `f'` on `parabLens2D`. -/
theorem r2b_replace_multi_discs_on_lens
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    {n : ℕ} (c : Fin n → Euc 2) (ρ : Fin n → ℝ) (hρ0 : ∀ i, 0 < ρ i)
    (hBall_sub : ∀ i, Metric.closedBall (c i) (ρ i) ⊆ parabLensInt2D)
    (hBall_disj : Pairwise fun i j : Fin n =>
      Disjoint (Metric.closedBall (c i) (ρ i)) (Metric.closedBall (c j) (ρ j)))
    (D : Fin n → C(ClosedD2, M))
    (hD_bdry : ∀ (i : Fin n) (z : BoundaryS1), D i (boundaryS1ToD2 z) = f (c i + ρ i • z.1)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLens2D, (∀ i : Fin n, p ∉ Metric.ball (c i) (ρ i)) → f' p = f p) ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      f' '' parabLens2D ⊆
        f '' (parabLens2D \ ⋃ i : Fin n, Metric.ball (c i) (ρ i)) ∪ ⋃ i : Fin n, Set.range (D i) := by
  classical
  let toD2 (i : Fin n) (p : Euc 2) (hp : p ∈ Metric.closedBall (c i) (ρ i)) : ClosedD2 :=
    ⟨(ρ i)⁻¹ • (p - c i), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ0 i).le)]
      have hd : ‖p - c i‖ ≤ ρ i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
      calc (ρ i)⁻¹ * ‖p - c i‖ ≤ (ρ i)⁻¹ * ρ i := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr (hρ0 i).le)
        _ = 1 := inv_mul_cancel₀ (hρ0 i).ne'⟩
  let f' : Euc 2 → M := fun p =>
    if h : ∃ i : Fin n, p ∈ Metric.closedBall (c i) (ρ i) then
      D (Classical.choose h) (toD2 (Classical.choose h) p (Classical.choose_spec h))
    else f p
  have hf'_ball : ∀ (i : Fin n) (p : Euc 2) (hp : p ∈ Metric.closedBall (c i) (ρ i)),
      f' p = D i (toD2 i p hp) := fun i p hp => by
    have hex : ∃ j : Fin n, p ∈ Metric.closedBall (c j) (ρ j) := ⟨i, hp⟩
    dsimp only [f']
    rw [dif_pos hex]
    have hj : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hBall_disj hne) (Classical.choose_spec hex) hp
    cases hj; rfl
  have hf'_ext : ∀ p : Euc 2, (∀ i : Fin n, p ∉ Metric.ball (c i) (ρ i)) → f' p = f p := fun p hp => by
    by_cases hex : ∃ i : Fin n, p ∈ Metric.closedBall (c i) (ρ i)
    · rcases hex with ⟨i, hi⟩
      rw [hf'_ball i p hi]
      have hge : ρ i ≤ ‖p - c i‖ := by
        have hnot := hp i
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot; exact hnot
      have hle : ‖p - c i‖ ≤ ρ i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi
      have heq : ‖p - c i‖ = ρ i := le_antisymm hle hge
      let z : BoundaryS1 := ⟨(ρ i)⁻¹ • (p - c i), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ0 i).le),
          heq, inv_mul_cancel₀ (hρ0 i).ne']⟩
      have hz_eq : toD2 i p hi = boundaryS1ToD2 z := Subtype.ext rfl
      rw [hz_eq, hD_bdry i z]
      congr 1
      dsimp only [z]
      rw [smul_smul, mul_inv_cancel₀ (hρ0 i).ne', one_smul, add_sub_cancel]
    · dsimp only [f']; rw [dif_neg hex]
  -- Continuity via finite closed cover of `parabLens2D`:
  let S_ext : Set (Euc 2) := parabLens2D \ ⋃ i : Fin n, Metric.ball (c i) (ρ i)
  have hSext_cl : IsClosed S_ext :=
    isCompact_parabLens2D.isClosed.sdiff (isOpen_iUnion fun i => Metric.isOpen_ball)
  have hcov : parabLens2D = S_ext ∪ ⋃ i : Fin n, Metric.closedBall (c i) (ρ i) := by
    ext p; constructor
    · intro hp
      by_cases hex : ∃ i : Fin n, p ∈ Metric.ball (c i) (ρ i)
      · rcases hex with ⟨i, hi⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hi⟩)
      · exact Or.inl ⟨hp, fun hU => by rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩; exact hex ⟨i, hi⟩⟩
    · rintro (⟨hp, _⟩ | hU)
      · exact hp
      · rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
        exact parabLensInt2D_subset_parabLens2D (hBall_sub i hi)
  have hf'_cont_ext : ContinuousOn f' S_ext := by
    refine (hf_cont.mono Set.sdiff_subset).congr fun p hp => ?_
    exact hf'_ext p fun i hi => hp.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hf'_cont_ball : ∀ i : Fin n, ContinuousOn f' (Metric.closedBall (c i) (ρ i)) := fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    let g_i : Metric.closedBall (c i) (ρ i) → ClosedD2 := fun p => toD2 i p.1 p.2
    have hgi_c : Continuous g_i :=
      Continuous.subtype_mk
        (((continuous_subtype_val.sub continuous_const).const_smul (ρ i)⁻¹))
        (fun p => (toD2 i p.1 p.2).2)
    exact ((D i).continuous.comp hgi_c).congr fun p => (hf'_ball i p.1 p.2).symm
  have hUnion_cl : IsClosed (⋃ i : Fin n, Metric.closedBall (c i) (ρ i)) :=
    isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall
  have hUnion_cont : ContinuousOn f' (⋃ i : Fin n, Metric.closedBall (c i) (ρ i)) := by
    have hfin : ∀ s : Finset (Fin n), ContinuousOn f' (⋃ i ∈ s, Metric.closedBall (c i) (ρ i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hEq : (⋃ i ∈ insert a s, Metric.closedBall (c i) (ρ i)) =
            Metric.closedBall (c a) (ρ a) ∪ (⋃ i ∈ s, Metric.closedBall (c i) (ρ i)) := by
          ext p; simp
        rw [hEq]
        refine ContinuousOn.union_of_isClosed (hf'_cont_ball a) ih Metric.isClosed_closedBall ?_
        exact isClosed_biUnion_finset fun i _ => Metric.isClosed_closedBall
    have hAll : (⋃ i : Fin n, Metric.closedBall (c i) (ρ i)) =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)), Metric.closedBall (c i) (ρ i) := by
      ext p; simp
    rw [hAll]
    exact hfin Finset.univ
  have hf'_cont : ContinuousOn f' parabLens2D := by
    rw [hcov]
    exact ContinuousOn.union_of_isClosed hf'_cont_ext hUnion_cont hSext_cl hUnion_cl
  refine ⟨f', hf'_cont, fun p _ hp => hf'_ext p hp, fun p hp => ?_, ?_⟩
  · refine hf'_ext p fun i hi => ?_
    have hint : p ∈ parabLensInt2D := hBall_sub i (Metric.ball_subset_closedBall hi)
    rcases hp.2 with h1 | h2
    · linarith [hint.2.1]
    · linarith [hint.2.2]
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hex : ∃ i : Fin n, p ∈ Metric.ball (c i) (ρ i)
    · rcases hex with ⟨i, hi⟩
      right
      rw [hf'_ball i p (Metric.ball_subset_closedBall hi)]
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self _⟩
    · left
      rw [hf'_ext p fun i hi => hex ⟨i, hi⟩]
      exact ⟨p, ⟨hp, fun hU => by rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩; exact hex ⟨i, hi⟩⟩, rfl⟩

end LensMultiDiscSurgery

/-! ## Section 2: Transverse Hit Extraction → Normal Meridian Circle Homotopy -/

section TransverseHitMeridianExtraction

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Pure finite-dimensional linear algebra step: if `Φ : Euc4 →L[ℝ] Euc4` is bijective and
`range (Φ ∘ inl) ⊔ range Df = ⊤` for `Df : Euc 2 →L[ℝ] Euc4`, then `snd ∘ Φ⁻¹ ∘ Df : Euc 2 →L[ℝ] Euc 2`
is bijective! -/
private lemma r2b_transverse_normal_block_bij
    (L_Ψ : Euc4 ≃L[ℝ] Euc4) (Df : Euc 2 →L[ℝ] Euc4)
    (hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
      LinearMap.range Df.toLinearMap = ⊤) :
    Function.Bijective (euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)) := by
  let L_b : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)
  suffices hinj : Function.Injective L_b.toLinearMap by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let A : Submodule ℝ Euc4 := LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
    (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap
  let B : Submodule ℝ Euc4 := LinearMap.range Df.toLinearMap
  have hfin4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  have hfin2 : Module.finrank ℝ (Euc 2) = 2 := by simp
  have hA_le : Module.finrank ℝ A ≤ 2 := by
    calc Module.finrank ℝ A ≤ Module.finrank ℝ (Euc 2) := LinearMap.finrank_range_le _
      _ = 2 := hfin2
  have hB_le : Module.finrank ℝ B ≤ 2 := by
    calc Module.finrank ℝ B ≤ Module.finrank ℝ (Euc 2) := LinearMap.finrank_range_le _
      _ = 2 := hfin2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hspan, finrank_top, hfin4] at hsum
  have hinf0 : Module.finrank ℝ (A ⊓ B : Submodule ℝ Euc4) = 0 := by omega
  have hB2 : Module.finrank ℝ B = 2 := by omega
  have hDf_inj : Function.Injective Df.toLinearMap := by
    have hker := LinearMap.finrank_range_add_finrank_ker Df.toLinearMap
    rw [hfin2] at hker
    have hk0 : Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 0 := by
      change Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 2 at hker
      omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
  have hAB_bot : A ⊓ B = ⊥ := Submodule.finrank_eq_zero.mp hinf0
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have hLb0 : euc4SndCLM (L_Ψ.symm (Df w)) = 0 := hw
  let u : Euc 2 := euc4FstCLM (L_Ψ.symm (Df w))
  have hrecon : L_Ψ.symm (Df w) = euc2ProdToEuc4 (u, 0) := by
    have h1 := euc2ProdToEuc4_euc4ToEuc2Prod (L_Ψ.symm (Df w))
    rw [← h1]; congr 1
    exact Prod.ext rfl hLb0
  have hDf_eq : Df w = L_Ψ (euc2ProdToEuc4 (u, 0)) := by
    rw [← hrecon, L_Ψ.apply_symm_apply]
  have hmem_A : Df w ∈ A := ⟨u, hDf_eq.symm⟩
  have hmem_B : Df w ∈ B := ⟨w, rfl⟩
  have hmem_bot : Df w ∈ (⊥ : Submodule ℝ Euc4) := hAB_bot ▸ ⟨hmem_A, hmem_B⟩
  have hDf0 : Df w = 0 := hmem_bot
  exact hDf_inj (by change Df w = Df 0; rw [hDf0, map_zero])

/-- **Transverse Hit → Normal Meridian Circle Homotopy (`r2b_transverse_hit_to_meridian_circle`)**:
Given a smooth regular 4D immersion `Ψ : U_Ψ → M` and a smooth 2D map `f : U_f → M` intersecting
the 2D core `u ↦ Ψ (euc2ProdToEuc4 (u, 0))` transversely at `f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0))`:
produces small `ρ ∈ (0, r_max)`, `r₀ ∈ (0, r_norm]`, orientation sign `sgn : Bool`, and a continuous
homotopy `H : C(unitInterval × BoundaryS1, M)` from `z ↦ f (p₀ + ρ • z)` to the normal meridian
`z ↦ Ψ (euc2ProdToEuc4 (x₀, r₀ • (if sgn then z else r2bReflS1 z)))` staying strictly inside
`Ψ '' {euc2ProdToEuc4 (u, v) | u ∈ V_x ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ r₀}` (and certifying that `p₀` is the
unique hit with `v = 0` inside `closedBall p₀ ρ`). -/
theorem r2b_transverse_hit_to_meridian_circle
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) {x₀ : Euc 2}
    (hz₀_mem : euc2ProdToEuc4 (x₀, 0) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (x₀, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (x₀, 0))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x₀ p₀)
    {V_x : Set (Euc 2)} (hVx_open : IsOpen V_x) (hx₀_Vx : x₀ ∈ V_x)
    {r_max r_norm : ℝ} (hrmax0 : 0 < r_max) (hrnorm0 : 0 < r_norm)
    (hBall_Uf : Metric.closedBall p₀ r_max ⊆ U_f)
    (hDom_UΨ : ∀ u ∈ V_x, ∀ v : Euc 2, ‖v‖ ≤ r_norm → euc2ProdToEuc4 (u, v) ∈ U_Ψ) :
    ∃ (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
      0 < ρ ∧ ρ < r_max ∧ 0 < r₀ ∧ r₀ ≤ r_norm ∧
      (∀ z : BoundaryS1, H (0, z) = f (p₀ + ρ • z.1)) ∧
      (∀ z : BoundaryS1,
        H (1, z) = Ψ (euc2ProdToEuc4 (x₀, r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
      (∀ (t : unitInterval) (z : BoundaryS1),
        ∃ u ∈ V_x, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = Ψ (euc2ProdToEuc4 (u, v))) ∧
      (∀ p ∈ Metric.closedBall p₀ ρ, p ≠ p₀ →
        ∃ u ∈ V_x, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ f p = Ψ (euc2ProdToEuc4 (u, v))) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, 0)
  let e := chartAt Euc4 (Ψ z₀)
  have hΨz₀_src : Ψ z₀ ∈ e.source := mem_chart_source Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  have hfΨ_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hΨz₀_src)).comp z₀ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)))
  have hff_cd : ContDiffAt ℝ ∞ (e ∘ f) p₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hhit.symm ▸ hΨz₀_src))).comp p₀
      (hf_cd.contMDiffAt (hUf_open.mem_nhds hp₀_mem)))
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀).toLinearMap hΨ_bij).toContinuousLinearEquiv
  have hLΨ_st : HasStrictFDerivAt (e ∘ Ψ) (L_Ψ : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L_Ψ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z₀ := by ext v; rfl
    rw [this]; exact hfΨ_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfΨ_cd.toOpenPartialHomeomorph (e ∘ Ψ) hLΨ_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hLΨ_st.hasFDerivAt (by simp)
  let τ : Euc 2 → Euc4 := fun h => ph.symm (e (f (p₀ + h)))
  let a : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).1
  let b : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).2
  have hτ0 : τ 0 = z₀ := by
    dsimp only [τ]; rw [add_zero, hhit]; exact ph.left_inv hz₀_ph
  have ha0 : a 0 = x₀ := by dsimp only [a]; rw [hτ0]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hb0 : b 0 = 0 := by dsimp only [b]; rw [hτ0]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (f p₀)) := by
    rw [hhit]; exact hfΨ_cd.to_localInverse hLΨ_st.hasFDerivAt (by simp)
  have hshift_cd : ContDiffAt ℝ ∞ (fun h : Euc 2 => (e ∘ f) (p₀ + h)) 0 :=
    ContDiffAt.comp (g := e ∘ f) (f := fun h => p₀ + h) (0 : Euc 2) (by simpa using hff_cd)
      (contDiff_const.add contDiff_id).contDiffAt
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 :=
    ContDiffAt.comp (g := ph.symm) (f := fun h => e (f (p₀ + h))) (0 : Euc 2)
      (by simpa [add_zero] using hph_symm_cd) hshift_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hτ_cd
  have ha_cd : ContDiffAt ℝ ∞ a 0 := euc4FstCLM.contDiff.contDiffAt.comp 0 hτ_cd
  -- Compute `fderiv ℝ b 0 = euc4SndCLM ∘ L_Ψ.symm ∘ fderiv ℝ (e ∘ f) p₀` and prove bijectivity!
  have hinv_fd : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) (e (f p₀)) := by
    have hdiff_inv : DifferentiableAt ℝ ph.symm (e (Ψ z₀)) :=
      (hhit.symm ▸ hph_symm_cd).differentiableAt (by simp)
    have hev : (ph.symm ∘ e ∘ Ψ) =ᶠ[𝓝 z₀] id := by
      filter_upwards [ph.open_source.mem_nhds hz₀_ph] with z hz
      exact ph.left_inv hz
    have hcomp_id : (fderiv ℝ ph.symm (e (Ψ z₀))).comp (L_Ψ : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (hdiff_inv.hasFDerivAt.comp z₀ hLΨ_st.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc
      exact hc.symm
    have hfd_eq : fderiv ℝ ph.symm (e (Ψ z₀)) = (L_Ψ.symm : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun v => by
        have h1 := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M (L_Ψ.symm v)) hcomp_id
        simpa [ContinuousLinearMap.comp_apply] using h1
    rw [hhit, ← hfd_eq]
    exact hdiff_inv.hasFDerivAt
  have hτ_fd : fderiv ℝ τ 0 = (L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀) := by
    have hadd_fd : HasFDerivAt (fun h : Euc 2 => p₀ + h) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (hasFDerivAt_const p₀ (0 : Euc 2)).add (hasFDerivAt_id (0 : Euc 2)) |>.congr_fderiv (zero_add _)
    have hef_fd : HasFDerivAt (e ∘ f) (fderiv ℝ (e ∘ f) p₀) (p₀ + 0) := by
      rw [add_zero]; exact (hff_cd.differentiableAt (by simp)).hasFDerivAt
    have hinv_fd' : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) ((e ∘ f) (p₀ + 0)) := by
      simpa [add_zero] using hinv_fd
    exact (hinv_fd'.comp (0 : Euc 2) (hef_fd.comp (0 : Euc 2) hadd_fd)).fderiv.trans
      (by simp [ContinuousLinearMap.comp_id])
  have hb_fd : fderiv ℝ b 0 = euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀)) := by
    have hcomp := (euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hτ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hτ_fd] at hcomp
    exact hcomp
  have hb_bij : Function.Bijective (fderiv ℝ b 0) := by
    rw [hb_fd]
    have hspan_raw := htr hhit.symm
    have hcore_fd : fderiv ℝ (e ∘ fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) x₀ =
        (L_Ψ : Euc4 →L[ℝ] Euc4).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) := by
      have h1 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) x₀ :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (0 : Euc 2) x₀))
      exact (hLΨ_st.hasFDerivAt.comp x₀ h1).fderiv
    have hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ f) p₀).toLinearMap = ⊤ := by
      rw [← hcore_fd]; exact hspan_raw
    exact r2b_transverse_normal_block_bij L_Ψ (fderiv ℝ (e ∘ f) p₀) hspan
  -- Local neighborhood where `Ψ (τ h) = f (p₀ + h)`, `a h ∈ ball x₀ δ_x ⊆ V_x`, `‖b h‖ ≤ r_norm`, and linear dominates!
  obtain ⟨δ_x, hδx0, hδx_sub⟩ := Metric.isOpen_iff.mp hVx_open x₀ hx₀_Vx
  let L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ b 0
  let L_inv : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective L.toLinearMap hb_bij).toContinuousLinearEquiv
  let c_L : ℝ := (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
  have hcL0 : 0 < c_L := by positivity
  have hcL : ∀ w : Euc 2, c_L * ‖w‖ ≤ ‖L w‖ := fun w => by
    have h1 : ‖w‖ = ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2) (L w)‖ := by
      have : L_inv.symm (L w) = w := L_inv.symm_apply_apply w
      exact congrArg norm this.symm
    have h2 : ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2) (L w)‖ ≤ (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L w‖ := by
      have hle := (L_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L w)
      nlinarith [norm_nonneg (L w)]
    rw [← h1] at h2
    dsimp only [c_L]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hb_o := (Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO))
    (show 0 < c_L / 2 by positivity)
  rw [Metric.eventually_nhds_iff] at hb_o
  obtain ⟨r_o, hro0, hro⟩ := hb_o
  have hnb : ∀ᶠ h in 𝓝 (0 : Euc 2),
      f (p₀ + h) ∈ e.source ∧ e (f (p₀ + h)) ∈ ph.target ∧
      τ h ∈ U_Ψ ∧ Ψ (τ h) ∈ e.source ∧
      a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ ≤ r_norm ∧
      ContinuousAt a h ∧ ContinuousAt b h := by
    have h1 : (fun h => f (p₀ + h)) ⁻¹' e.source ∈ 𝓝 (0 : Euc 2) :=
      (ContinuousAt.comp (g := f) (f := fun h : Euc 2 => p₀ + h)
        (by simpa [add_zero] using hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds hp₀_mem))
        (continuous_const.add continuous_id).continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (by simpa [add_zero, hhit] using hΨz₀_src))
    have h2 : (fun h => e (f (p₀ + h))) ⁻¹' ph.target ∈ 𝓝 (0 : Euc 2) := by
      have hsrc : e (f (p₀ + 0)) ∈ ph.target := by
        rw [add_zero, hhit]; exact ph.map_source hz₀_ph
      exact hshift_cd.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds hsrc)
    have h3 : τ ⁻¹' U_Ψ ∈ 𝓝 (0 : Euc 2) :=
      hτ_cd.continuousAt.preimage_mem_nhds (hUΨ_open.mem_nhds (hτ0.symm ▸ hz₀_mem))
    have h4 : (Ψ ∘ τ) ⁻¹' e.source ∈ 𝓝 (0 : Euc 2) :=
      ((hΨ_cd.continuousOn.continuousAt (hUΨ_open.mem_nhds (hτ0.symm ▸ hz₀_mem))).comp hτ_cd.continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (by change Ψ (τ 0) ∈ e.source; rw [hτ0]; exact hΨz₀_src))
    have h5 : a ⁻¹' Metric.ball x₀ δ_x ∈ 𝓝 (0 : Euc 2) :=
      ha_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (ha0.symm ▸ Metric.mem_ball_self hδx0))
    have h6 : b ⁻¹' Metric.ball (0 : Euc 2) r_norm ∈ 𝓝 (0 : Euc 2) :=
      hb_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hb0.symm ▸ Metric.mem_ball_self hrnorm0))
    have h7 : (fun h => p₀ + h) ⁻¹' U_f ∈ 𝓝 (0 : Euc 2) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (hUf_open.mem_nhds (by simpa using hp₀_mem))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with h c1 c2 c3 c4 c5 c6 c7
    have hτc : ContinuousAt τ h :=
      ContinuousAt.comp (g := ph.symm) (f := fun k => e (f (p₀ + k)))
        (ph.symm.continuousOn.continuousAt (ph.open_target.mem_nhds c2))
        (ContinuousAt.comp (g := e) (f := fun k => f (p₀ + k))
          (e.continuousOn.continuousAt (e.open_source.mem_nhds c1))
          ((hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds c7)).comp
            (continuous_const.add continuous_id).continuousAt))
    exact ⟨c1, c2, c3, c4, c5, (mem_ball_zero_iff.mp c6).le,
      euc4FstCLM.continuous.continuousAt.comp hτc, euc4SndCLM.continuous.continuousAt.comp hτc⟩
  obtain ⟨r_nb, hrnb0, hrnb⟩ := Metric.mem_nhds_iff.mp hnb
  let ρ : ℝ := min (r_max / 2) (min (r_o / 2) (r_nb / 2))
  have hρ0 : 0 < ρ := lt_min (half_pos hrmax0) (lt_min (half_pos hro0) (half_pos hrnb0))
  have hρ_lt_max : ρ < r_max := (min_le_left _ _).trans_lt (half_lt_self hrmax0)
  have hρ_lt_o : ρ < r_o := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hro0)
  have hρ_lt_nb : ρ < r_nb := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrnb0)
  have hpull : ∀ h : Euc 2, ‖h‖ ≤ ρ →
      Ψ (euc2ProdToEuc4 (a h, b h)) = f (p₀ + h) ∧
      a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ ≤ r_norm := fun h hh => by
    have hmem : h ∈ Metric.ball (0 : Euc 2) r_nb := by
      rw [mem_ball_zero_iff]; exact hh.trans_lt hρ_lt_nb
    have hi := hrnb hmem
    refine ⟨?_, hi.2.2.2.2.1, hi.2.2.2.2.2.1⟩
    rw [show euc2ProdToEuc4 (a h, b h) = τ h from euc2ProdToEuc4_euc4ToEuc2Prod (τ h)]
    exact e.injOn hi.2.2.2.1 hi.1 (ph.right_inv hi.2.1)
  have hlin_ne : ∀ (t : ℝ) (h : Euc 2), 0 ≤ t → t ≤ 1 → 0 < ‖h‖ → ‖h‖ ≤ ρ →
      (1 - t) • L h + t • b h ≠ 0 := fun t h ht0 ht1 hh0 hhle => by
    have herr := hro (by rw [dist_zero_right]; exact hhle.trans_lt hρ_lt_o)
    rw [hb0, sub_zero, sub_zero] at herr
    have hLge : c_L * ‖h‖ ≤ ‖L h‖ := hcL h
    intro h0
    have heq : L h = t • (L h - b h) := by
      have hre : (1 - t) • L h + t • b h = L h - t • (L h - b h) := by module
      rw [hre] at h0; exact sub_eq_zero.mp h0
    have hle : ‖L h‖ ≤ t * (c_L / 2 * ‖h‖) := by
      rw [heq, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left herr ht0
    nlinarith [mul_le_of_le_one_left (show 0 ≤ c_L / 2 * ‖h‖ by positivity) ht1]
  have hb_pos : ∀ h : Euc 2, 0 < ‖h‖ → ‖h‖ ≤ ρ → 0 < ‖b h‖ := fun h hh0 hhle =>
    norm_pos_iff.mpr (by simpa using hlin_ne 1 h zero_le_one le_rfl hh0 hhle)
  -- Choose `r₀ := max` of `‖b h‖` on `closedBall 0 ρ` (so `0 < r₀ ≤ r_norm` and `‖b h‖ ≤ r₀` on ALL of `closedBall 0 ρ`!)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have ha_cb_c : ContinuousOn a (Metric.closedBall (0 : Euc 2) ρ) := fun h hh =>
    (hrnb (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hh).trans_lt hρ_lt_nb))).2.2.2.2.2.2.1.continuousWithinAt
  have hb_cb_c : ContinuousOn b (Metric.closedBall (0 : Euc 2) ρ) := fun h hh =>
    (hrnb (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hh).trans_lt hρ_lt_nb))).2.2.2.2.2.2.2.continuousWithinAt
  let a_s : BoundaryS1 → Euc 2 := fun z => a (ρ • z.1)
  let b_s : BoundaryS1 → Euc 2 := fun z => b (ρ • z.1)
  have hρz_mem : ∀ z : BoundaryS1, ρ • z.1 ∈ Metric.closedBall (0 : Euc 2) ρ := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1 z, mul_one]
  have has_c : Continuous a_s := ha_cb_c.comp_continuous (continuous_subtype_val.const_smul ρ) hρz_mem
  have hbs_c : Continuous b_s := hb_cb_c.comp_continuous (continuous_subtype_val.const_smul ρ) hρz_mem
  obtain ⟨h_max, hhmax_cb, hhmax_ge⟩ := (isCompact_closedBall (0 : Euc 2) ρ).exists_isMaxOn
    (⟨ρ • (r2bUnitCircle 0).1, hρz_mem (r2bUnitCircle 0)⟩ : (Metric.closedBall (0 : Euc 2) ρ).Nonempty)
    hb_cb_c.norm
  let r₀ : ℝ := ‖b h_max‖
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le
    (hb_pos (ρ • (r2bUnitCircle 0).1)
      (by rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1 (r2bUnitCircle 0), mul_one]; exact hρ0)
      (mem_closedBall_zero_iff.mp (hρz_mem (r2bUnitCircle 0))))
    (hhmax_ge (hρz_mem (r2bUnitCircle 0)))
  have hr₀_le : r₀ ≤ r_norm := (hpull h_max (mem_closedBall_zero_iff.mp hhmax_cb)).2.2
  have hb_cb_le_r₀ : ∀ h ∈ Metric.closedBall (0 : Euc 2) ρ, ‖b h‖ ≤ r₀ := fun h hh => hhmax_ge hh
  have hbs_le_r₀ : ∀ z : BoundaryS1, ‖b_s z‖ ≤ r₀ := fun z => hb_cb_le_r₀ _ (hρz_mem z)
  have hbs_pos : ∀ z : BoundaryS1, 0 < ‖b_s z‖ := fun z => hb_pos (ρ • z.1)
    (by rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1 z, mul_one]; exact hρ0)
    (mem_closedBall_zero_iff.mp (hρz_mem z))
  -- Build 3-stage homotopy `H₁` (slide `u` to `x₀` & rescale `‖v‖` to `r₀`), `H₂` (`b_s → L`), `H₃` (`L → sgn`)!
  let u₁ : unitInterval × BoundaryS1 → Euc 2 := fun p => (1 - (p.1 : ℝ)) • a_s p.2 + (p.1 : ℝ) • x₀
  let v₁ : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    ((1 - (p.1 : ℝ)) * ‖b_s p.2‖ + (p.1 : ℝ) * r₀) • (‖b_s p.2‖⁻¹ • b_s p.2)
  have hu₁_c : Continuous u₁ :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (has_c.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hv₁_c : Continuous v₁ :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (hbs_c.comp continuous_snd).norm).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
      (((hbs_c.comp continuous_snd).norm.inv₀ fun p => (hbs_pos p.2).ne').smul (hbs_c.comp continuous_snd))
  have hu₁_ball : ∀ p : unitInterval × BoundaryS1, u₁ p ∈ Metric.ball x₀ δ_x := fun p => by
    rw [Metric.mem_ball, dist_eq_norm,
      show u₁ p - x₀ = (1 - (p.1 : ℝ)) • (a_s p.2 - x₀) by dsimp only [u₁]; module,
      norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2])]
    have ha_lt : ‖a_s p.2 - x₀‖ < δ_x := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hpull (ρ • p.2.1) (mem_closedBall_zero_iff.mp (hρz_mem p.2))).2.1
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.2.1])).trans_lt ha_lt
  have hv₁_norm : ∀ p : unitInterval × BoundaryS1, 0 < ‖v₁ p‖ ∧ ‖v₁ p‖ ≤ r₀ := fun p => by
    have hsc_pos : 0 < (1 - (p.1 : ℝ)) * ‖b_s p.2‖ + (p.1 : ℝ) * r₀ := by
      by_cases ht : (p.1 : ℝ) = 0
      · rw [ht]; simpa using hbs_pos p.2
      · have ht0 : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
        nlinarith [p.1.2.2, hbs_pos p.2, hr₀_pos]
    have hnv : ‖v₁ p‖ = (1 - (p.1 : ℝ)) * ‖b_s p.2‖ + (p.1 : ℝ) * r₀ := by
      dsimp only [v₁]
      rw [norm_smul, Real.norm_of_nonneg hsc_pos.le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hbs_pos p.2).ne', mul_one]
    rw [hnv]
    exact ⟨hsc_pos, by nlinarith [p.1.2.1, p.1.2.2, hbs_le_r₀ p.2]⟩
  let H₁ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ (euc2ProdToEuc4 (u₁ p, v₁ p)),
     hΨ_cd.continuousOn.comp_continuous (euc2ProdToEuc4CLM.continuous.comp (hu₁_c.prodMk hv₁_c))
       fun p => hDom_UΨ (u₁ p) (hδx_sub (hu₁_ball p)) (v₁ p) ((hv₁_norm p).2.trans hr₀_le)⟩
  -- Stage 2: linear homotopy from `b_s z / ‖b_s z‖` to `L z / ‖L z‖`
  let linV : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • b_s p.2 + (p.1 : ℝ) • L (ρ • p.2.1)
  have hlinV_ne : ∀ p : unitInterval × BoundaryS1, linV p ≠ 0 := fun p => by
    have h1 := hlin_ne (1 - (p.1 : ℝ)) (ρ • p.2.1) (by linarith [p.1.2.2]) (by linarith [p.1.2.1])
      (by rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1 p.2, mul_one]; exact hρ0)
      (mem_closedBall_zero_iff.mp (hρz_mem p.2))
    have heq : (1 - (1 - (p.1 : ℝ))) • L (ρ • p.2.1) + (1 - (p.1 : ℝ)) • b (ρ • p.2.1) = linV p := by
      dsimp only [linV, b_s]; module
    rwa [heq] at h1
  have hlinV_c : Continuous linV :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hbs_c.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (L.continuous.comp ((continuous_subtype_val.comp continuous_snd).const_smul ρ)))
  let v₂ : unitInterval × BoundaryS1 → Euc 2 := fun p => r₀ • (‖linV p‖⁻¹ • linV p)
  have hv₂_c : Continuous v₂ :=
    (((hlinV_c.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hlinV_ne p)).smul hlinV_c)).const_smul r₀
  have hv₂_norm : ∀ p : unitInterval × BoundaryS1, ‖v₂ p‖ = r₀ := fun p => by
    dsimp only [v₂]
    rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hlinV_ne p)), mul_one]
  let H₂ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ (euc2ProdToEuc4 (x₀, v₂ p)),
     hΨ_cd.continuousOn.comp_continuous (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk hv₂_c))
       fun p => hDom_UΨ x₀ hx₀_Vx (v₂ p) ((hv₂_norm p).le.trans hr₀_le)⟩
  -- Stage 3: reverse `r2b_gl2_circle_homotopy L hb_bij` from `L z / ‖L z‖` to `if sgn then z else r2bReflS1 z`
  obtain ⟨sgn, H_gl, hHgl0, hHgl1⟩ := r2b_gl2_circle_homotopy L hb_bij
  let rev : unitInterval → unitInterval := fun s => ⟨1 - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
  have hrev_c : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let v₃ : unitInterval × BoundaryS1 → Euc 2 := fun p => r₀ • (H_gl (rev p.1, p.2) : Euc 2)
  have hv₃_c : Continuous v₃ :=
    (continuous_subtype_val.comp (H_gl.continuous.comp ((hrev_c.comp continuous_fst).prodMk continuous_snd))).const_smul r₀
  have hv₃_norm : ∀ p : unitInterval × BoundaryS1, ‖v₃ p‖ = r₀ := fun p => by
    dsimp only [v₃]
    rw [norm_smul, Real.norm_of_nonneg hr₀_pos.le, norm_eq_one_of_boundaryS1 (H_gl (rev p.1, p.2)), mul_one]
  let H₃ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => Ψ (euc2ProdToEuc4 (x₀, v₃ p)),
     hΨ_cd.continuousOn.comp_continuous (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk hv₃_c))
       fun p => hDom_UΨ x₀ hx₀_Vx (v₃ p) ((hv₃_norm p).le.trans hr₀_le)⟩
  have h12 : ∀ z : BoundaryS1, H₁ (1, z) = H₂ (0, z) := fun z => by
    change Ψ (euc2ProdToEuc4 (u₁ (1, z), v₁ (1, z))) = Ψ (euc2ProdToEuc4 (x₀, v₂ (0, z)))
    congr 1; congr 1; apply Prod.ext
    · dsimp only [u₁]; simp
    · dsimp only [v₁, v₂, linV]; simp
  have h23 : ∀ z : BoundaryS1, H₂ (1, z) = H₃ (0, z) := fun z => by
    change Ψ (euc2ProdToEuc4 (x₀, v₂ (1, z))) = Ψ (euc2ProdToEuc4 (x₀, v₃ (0, z)))
    congr 1; congr 1; congr 1
    dsimp only [v₂, v₃]
    have hrev0 : rev 0 = 1 := Subtype.ext (by simp [rev])
    rw [hrev0, hHgl1 z]
    have hlv : linV (1, z) = ρ • L z.1 := by dsimp only [linV]; simp [map_smul]
    rw [hlv, norm_smul, Real.norm_of_nonneg hρ0.le, mul_inv, smul_smul, smul_smul, smul_smul]
    congr 1
    have h1 : r₀ * (ρ⁻¹ * ‖L z.1‖⁻¹) * ρ = r₀ * ‖L z.1‖⁻¹ := by
      rw [mul_assoc, mul_comm (ρ⁻¹ * ‖L z.1‖⁻¹) ρ, ← mul_assoc ρ ρ⁻¹, mul_inv_cancel₀ hρ0.ne', one_mul]
    exact h1
  obtain ⟨H₁₂, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H₁ H₂ h12
  obtain ⟨H, hH0, hH1, hH_sub⟩ := r2b_homotopy_trans H₁₂ H₃ (fun z => (hH12_1 z).trans (h23 z))
  refine ⟨ρ, r₀, sgn, H, hρ0, hρ_lt_max, hr₀_pos, hr₀_le, fun z => ?_, fun z => ?_, fun t z => ?_, fun p hp hne => ?_⟩
  · rw [hH0 z, hH12_0 z]
    change Ψ (euc2ProdToEuc4 (u₁ (0, z), v₁ (0, z))) = f (p₀ + ρ • z.1)
    have hu0 : u₁ (0, z) = a_s z := by dsimp only [u₁]; simp
    have hv0 : v₁ (0, z) = b_s z := by
      dsimp only [v₁]
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [smul_smul, mul_inv_cancel₀ (hbs_pos z).ne', one_smul]
    rw [hu0, hv0]
    exact (hpull (ρ • z.1) (mem_closedBall_zero_iff.mp (hρz_mem z))).1
  · rw [hH1 z]
    change Ψ (euc2ProdToEuc4 (x₀, v₃ (1, z))) = _
    dsimp only [v₃]
    have hrev1 : rev 1 = 0 := Subtype.ext (by simp [rev])
    rw [hrev1, hHgl0 z]
  · have hmem : H (t, z) ∈ Set.range H₁₂ ∪ Set.range H₃ := hH_sub ⟨(t, z), rfl⟩
    rcases hmem with h12m | ⟨q, hq⟩
    · rcases hH12_sub h12m with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨u₁ q, hδx_sub (hu₁_ball q), v₁ q, (hv₁_norm q).1, (hv₁_norm q).2, hq.symm⟩
      · exact ⟨x₀, hx₀_Vx, v₂ q, by rw [hv₂_norm q]; exact hr₀_pos, (hv₂_norm q).le, hq.symm⟩
    · exact ⟨x₀, hx₀_Vx, v₃ q, by rw [hv₃_norm q]; exact hr₀_pos, (hv₃_norm q).le, hq.symm⟩
  · let h := p - p₀
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hh_le : ‖h‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hp
    have hpl := hpull h hh_le
    have hp_eq : p₀ + h = p := add_sub_cancel p₀ p
    rw [hp_eq] at hpl
    exact ⟨a h, hδx_sub hpl.2.1, b h, hb_pos h hh_pos hh_le,
      hb_cb_le_r₀ h (mem_closedBall_zero_iff.mpr hh_le), hpl.1.symm⟩

/-- **Glue Meridian Cap to Transverse Hit (`r2b_transverse_hit_meridian_cap_glue`)**:
Given the homotopy `H` and orientation `sgn` from `r2b_transverse_hit_to_meridian_circle` and ANY
continuous meridian cap `D_mer : C(ClosedD2, M)` with boundary `z ↦ Ψ (euc2ProdToEuc4 (x₀, r₀ • z))`,
glues them into `D_patch : C(ClosedD2, M)` with exact boundary `z ↦ f (p₀ + ρ • z)` and range
inside `Set.range D_mer ∪ Set.range H`. -/
theorem r2b_transverse_hit_meridian_cap_glue
    {Ψ : Euc4 → M} {f : Euc 2 → M} {x₀ p₀ : Euc 2} {ρ r₀ : ℝ} {sgn : Bool}
    (H : C(unitInterval × BoundaryS1, M))
    (hH0 : ∀ z : BoundaryS1, H (0, z) = f (p₀ + ρ • z.1))
    (hH1 : ∀ z : BoundaryS1, H (1, z) = Ψ (euc2ProdToEuc4 (x₀, r₀ • (if sgn then z else r2bReflS1 z).1)))
    (D_mer : C(ClosedD2, M))
    (hDmer_bdry : ∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x₀, r₀ • z.1))) :
    ∃ D_patch : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_patch (boundaryS1ToD2 z) = f (p₀ + ρ • z.1)) ∧
      Set.range D_patch ⊆ Set.range D_mer ∪ Set.range H := by
  let D_ori : C(ClosedD2, M) :=
    if sgn then D_mer else D_mer.comp ⟨r2bReflD2, r2bReflD2_continuous⟩
  have hDori_range : Set.range D_ori ⊆ Set.range D_mer := by
    dsimp only [D_ori]; split_ifs
    · exact subset_rfl
    · rintro _ ⟨w, rfl⟩; exact ⟨r2bReflD2 w, rfl⟩
  let γ_f : C(BoundaryS1, M) :=
    ⟨fun z => H (0, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hH1_Dori : ∀ z : BoundaryS1, H (1, z) = D_ori (boundaryS1ToD2 z) := fun z => by
    rw [hH1 z]; dsimp only [D_ori]; split_ifs with hs
    · exact (hDmer_bdry z).symm
    · change Ψ (euc2ProdToEuc4 (x₀, r₀ • (r2bReflS1 z).1)) = D_mer (r2bReflD2 (boundaryS1ToD2 z))
      rw [r2bReflD2_boundary, hDmer_bdry (r2bReflS1 z)]
  obtain ⟨D_patch, hDpatch_bdry, hDpatch_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_ori γ_f H (fun _ => rfl) hH1_Dori
  refine ⟨D_patch, fun z => (hDpatch_bdry z).trans (hH0 z), ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hDpatch_sub w with hD | hH
  · exact Or.inl (hDori_range hD)
  · exact Or.inr hH

end TransverseHitMeridianExtraction

/-! ## Section 3: Local 4D Torus Coordinates & Open-Image Theorem -/

section TorusLocalChartAndOpenImage

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth local 4D coordinate chart around `(θ₀, φ₀) ∈ BoundaryS1 × BoundaryS1` in
`modelPuncturedTorus4D`: `((t₁, t₂), v) ↦ torusThickMap (rotAngle2D t₁ θ₀) (rotAngle2D t₂ φ₀) v`. -/
def r2bTorusLocalMap (θ₀ φ₀ : BoundaryS1) (z : Euc4) : Euc4 :=
  torusThickMap
    (rotAngle2D ((euc4ToEuc2Prod z).1 0) θ₀.1)
    (rotAngle2D ((euc4ToEuc2Prod z).1 1) φ₀.1)
    (euc4ToEuc2Prod z).2

lemma contDiff_r2bTorusLocalMap (θ₀ φ₀ : BoundaryS1) :
    ContDiff ℝ ∞ (r2bTorusLocalMap θ₀ φ₀) := by
  have ht0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have ht1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hv0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hv1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hrot : ∀ (u : Euc 2) (f : Euc4 → ℝ), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (f z) u) := fun u f hf =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp <| contDiff_pi.mpr fun i => by
      fin_cases i
      · exact ((Real.contDiff_cos.comp hf).mul contDiff_const).sub ((Real.contDiff_sin.comp hf).mul contDiff_const)
      · exact ((Real.contDiff_sin.comp hf).mul contDiff_const).add ((Real.contDiff_cos.comp hf).mul contDiff_const)
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul (hrot θ₀.1 _ ht0)).prodMk
      ((contDiff_const.add (contDiff_const.mul hv1)).smul (hrot φ₀.1 _ ht1)))

lemma r2bTorusLocalMap_zero_left (θ₀ φ₀ : BoundaryS1) (v : Euc 2) :
    r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, v)) = torusThickMap θ₀.1 φ₀.1 v := by
  unfold r2bTorusLocalMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp [rotAngle2D_zero]

/-- At `z = 0`, `fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0` is bijective (its 2×2 blocks are
orthogonal frames `{θ₀, θ₀⊥}` and `{φ₀, φ₀⊥}` scaled by `(1, 1/4)`). -/
lemma r2bTorusLocalMap_bij_fderiv_zero (θ₀ φ₀ : BoundaryS1) :
    Function.Bijective (fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0) := by
  let θ_perp : Euc 2 := WithLp.toLp 2 ![-θ₀.1 1, θ₀.1 0]
  let φ_perp : Euc 2 := WithLp.toLp 2 ![-φ₀.1 1, φ₀.1 0]
  let L_fun : Euc4 → Euc4 := fun h =>
    euc2ProdToEuc4
      (((euc4ToEuc2Prod h).1 0) • θ_perp + ((1 / 4 : ℝ) * (euc4ToEuc2Prod h).2 0) • θ₀.1,
       ((euc4ToEuc2Prod h).1 1) • φ_perp + ((1 / 4 : ℝ) * (euc4ToEuc2Prod h).2 1) • φ₀.1)
  have hL_lin : IsLinearMap ℝ L_fun := by
    constructor
    · intro x y; ext i; fin_cases i <;> simp [L_fun, euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
    · intro c x; ext i; fin_cases i <;> simp [L_fun, euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
  let L : Euc4 →L[ℝ] Euc4 := hL_lin.mk'.toContinuousLinearMap
  have hfd : HasFDerivAt (r2bTorusLocalMap θ₀ φ₀) L 0 := by
    have hcd := (contDiff_r2bTorusLocalMap θ₀ φ₀).differentiable (by simp) 0
    suffices heq : fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0 = L by rw [← heq]; exact hcd.hasFDerivAt
    -- Check `fderiv` on all 4 coordinates via `HasDerivAt` of `t ↦ r2bTorusLocalMap θ₀ φ₀ (t • e_k)`!
    ext v i
    have hdir : HasDerivAt (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v)) (L v) 0 := by
      have hcoord : ∀ j : Fin 4, HasDerivAt (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) j) (L v j) 0 := by
        intro j; fin_cases j
        · change HasDerivAt (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 0) (L v 0) 0
          have h1 : (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 0) = fun t =>
              (1 + (1 / 4 : ℝ) * (t * v 2)) * (Real.cos (t * v 0) * θ₀.1 0 - Real.sin (t * v 0) * θ₀.1 1) := by
            funext t; simp [r2bTorusLocalMap, torusThickMap, rotAngle2D, euc2ProdToEuc4, euc4ToEuc2Prod]
          rw [h1]
          have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
              ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)))).mul
            (((Real.hasDerivAt_cos (0 * v 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)) |>.mul_const (θ₀.1 0)).sub
              ((Real.hasDerivAt_sin (0 * v 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)) |>.mul_const (θ₀.1 1)))
          refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
          simp [L, L_fun, θ_perp, euc2ProdToEuc4, euc4ToEuc2Prod]; ring
        · change HasDerivAt (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 1) (L v 1) 0
          have h1 : (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 1) = fun t =>
              (1 + (1 / 4 : ℝ) * (t * v 2)) * (Real.sin (t * v 0) * θ₀.1 0 + Real.cos (t * v 0) * θ₀.1 1) := by
            funext t; simp [r2bTorusLocalMap, torusThickMap, rotAngle2D, euc2ProdToEuc4, euc4ToEuc2Prod]
          rw [h1]
          have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
              ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)))).mul
            (((Real.hasDerivAt_sin (0 * v 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)) |>.mul_const (θ₀.1 0)).add
              ((Real.hasDerivAt_cos (0 * v 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)) |>.mul_const (θ₀.1 1)))
          refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
          simp [L, L_fun, θ_perp, euc2ProdToEuc4, euc4ToEuc2Prod]; ring
        · change HasDerivAt (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 2) (L v 2) 0
          have h1 : (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 2) = fun t =>
              (1 + (1 / 4 : ℝ) * (t * v 3)) * (Real.cos (t * v 1) * φ₀.1 0 - Real.sin (t * v 1) * φ₀.1 1) := by
            funext t; simp [r2bTorusLocalMap, torusThickMap, rotAngle2D, euc2ProdToEuc4, euc4ToEuc2Prod]
          rw [h1]
          have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
              ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).mul_const (v 3)))).mul
            (((Real.hasDerivAt_cos (0 * v 1)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)) |>.mul_const (φ₀.1 0)).sub
              ((Real.hasDerivAt_sin (0 * v 1)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)) |>.mul_const (φ₀.1 1)))
          refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
          simp [L, L_fun, φ_perp, euc2ProdToEuc4, euc4ToEuc2Prod]; ring
        · change HasDerivAt (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 3) (L v 3) 0
          have h1 : (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v) 3) = fun t =>
              (1 + (1 / 4 : ℝ) * (t * v 3)) * (Real.sin (t * v 1) * φ₀.1 0 + Real.cos (t * v 1) * φ₀.1 1) := by
            funext t; simp [r2bTorusLocalMap, torusThickMap, rotAngle2D, euc2ProdToEuc4, euc4ToEuc2Prod]
          rw [h1]
          have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
              ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).mul_const (v 3)))).mul
            (((Real.hasDerivAt_sin (0 * v 1)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)) |>.mul_const (φ₀.1 0)).add
              ((Real.hasDerivAt_cos (0 * v 1)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)) |>.mul_const (φ₀.1 1)))
          refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
          simp [L, L_fun, φ_perp, euc2ProdToEuc4, euc4ToEuc2Prod]; ring
      have hpi : HasDerivAt (fun t : ℝ => (EuclideanSpace.equiv (Fin 4) ℝ) (r2bTorusLocalMap θ₀ φ₀ (t • v)))
          ((EuclideanSpace.equiv (Fin 4) ℝ) (L v)) 0 := hasDerivAt_pi.mpr hcoord
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
    have hdir2 : HasDerivAt (fun t : ℝ => r2bTorusLocalMap θ₀ φ₀ (t • v))
        (fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0 v) 0 := by
      have hcd0 : HasFDerivAt (r2bTorusLocalMap θ₀ φ₀) (fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0) ((0 : ℝ) • v) := by
        rw [zero_smul]; exact hcd.hasFDerivAt
      have h1 := hcd0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
      rw [one_smul] at h1
      exact h1
    exact congrArg (fun x : Euc4 => x i) (hdir2.unique hdir)
  rw [hfd.fderiv]
  suffices hinj : Function.Injective L.toLinearMap by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  have h0 : L h = 0 := hh
  have hc0 : -(h 0 * θ₀.1 1) + (1 / 4 : ℝ) * h 2 * θ₀.1 0 = 0 := by
    have := congrArg (fun x : Euc4 => x 0) h0; simpa [L, L_fun, θ_perp, euc2ProdToEuc4, euc4ToEuc2Prod] using this
  have hc1 : h 0 * θ₀.1 0 + (1 / 4 : ℝ) * h 2 * θ₀.1 1 = 0 := by
    have := congrArg (fun x : Euc4 => x 1) h0; simpa [L, L_fun, θ_perp, euc2ProdToEuc4, euc4ToEuc2Prod] using this
  have hc2 : -(h 1 * φ₀.1 1) + (1 / 4 : ℝ) * h 3 * φ₀.1 0 = 0 := by
    have := congrArg (fun x : Euc4 => x 2) h0; simpa [L, L_fun, φ_perp, euc2ProdToEuc4, euc4ToEuc2Prod] using this
  have hc3 : h 1 * φ₀.1 0 + (1 / 4 : ℝ) * h 3 * φ₀.1 1 = 0 := by
    have := congrArg (fun x : Euc4 => x 3) h0; simpa [L, L_fun, φ_perp, euc2ProdToEuc4, euc4ToEuc2Prod] using this
  have hθ1 : θ₀.1 0 ^ 2 + θ₀.1 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 θ₀)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
  have hφ1 : φ₀.1 0 ^ 2 + φ₀.1 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 φ₀)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [Real.norm_eq_abs] using this
  have hh0 : h 0 = 0 := by linear_combination θ₀.1 0 * hc1 - θ₀.1 1 * hc0 - h 0 * hθ1
  have hh1 : h 1 = 0 := by linear_combination φ₀.1 0 * hc3 - φ₀.1 1 * hc2 - h 1 * hφ1
  have hh2 : h 2 = 0 := by linear_combination 4 * (θ₀.1 0 * hc0 + θ₀.1 1 * hc1) - h 2 * hθ1
  have hh3 : h 3 = 0 := by linear_combination 4 * (φ₀.1 0 * hc2 + φ₀.1 1 * hc3) - h 3 * hφ1
  ext i; fin_cases i
  · exact hh0
  · exact hh1
  · exact hh2
  · exact hh3

/-- **Open-Image Theorem for Smooth 4D Local Diffeomorphisms (`r2b_open_image_of_local_diffeo`)**:
If `Ψ : Euc4 → M` is `ContMDiffOn ∞` with bijective `fderiv` on open `U_Ψ`, then for every open
`W ⊆ U_Ψ`, `Ψ '' W` is open in `M`. -/
theorem r2b_open_image_of_local_diffeo
    {Ψ : Euc4 → M} {U_Ψ W : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) (hW_open : IsOpen W) (hW_sub : W ⊆ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z)) :
    IsOpen (Ψ '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z₀, hz₀_W, rfl⟩
  have hz₀_U : z₀ ∈ U_Ψ := hW_sub hz₀_W
  let e := chartAt Euc4 (Ψ z₀)
  have hΨz₀_src : Ψ z₀ ∈ e.source := mem_chart_source Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  have hf_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hΨz₀_src)).comp z₀ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_U)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀).toLinearMap (hΨ_bij z₀ hz₀_U)).toContinuousLinearEquiv
  have hL_st : HasStrictFDerivAt (e ∘ Ψ) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z₀ := by ext v; rfl
    rw [this]; exact hf_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hf_cd.toOpenPartialHomeomorph (e ∘ Ψ) hL_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hf_cd.mem_toOpenPartialHomeomorph_source hL_st.hasFDerivAt (by simp)
  let W₁ : Set Euc4 := W ∩ ph.source ∩ Ψ ⁻¹' e.source
  have hW₁_open : IsOpen W₁ := by
    have hEq : W₁ = (W ∩ ph.source) ∩ (U_Ψ ∩ Ψ ⁻¹' e.source) := by
      ext z; simp only [W₁, mem_inter_iff]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, b⟩, hW_sub a, c⟩, fun ⟨⟨a, b⟩, _, c⟩ => ⟨⟨a, b⟩, c⟩⟩
    rw [hEq]
    exact (hW_open.inter ph.open_source).inter (hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open e.open_source)
  have hz₀_W₁ : z₀ ∈ W₁ := ⟨⟨hz₀_W, hz₀_ph⟩, hΨz₀_src⟩
  -- `ph '' W₁` is open in `Euc4` and contains `e (Ψ z₀)`, so `e.source ∩ e ⁻¹' (ph '' W₁)` is an open nhd of `Ψ z₀` in `Ψ '' W`!
  have hphW₁_open : IsOpen (ph '' W₁) := by
    have hEq : ph '' W₁ = ph.target ∩ ph.symm ⁻¹' W₁ := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ph.map_source hz.1.2, by simpa [ph.left_inv hz.1.2] using hz⟩
      · rintro ⟨hy, hsy⟩
        exact ⟨ph.symm y, hsy, ph.right_inv hy⟩
    rw [hEq]
    exact ph.symm.continuousOn.isOpen_inter_preimage ph.open_target hW₁_open
  have hV_open : IsOpen (e.source ∩ e ⁻¹' (ph '' W₁)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hphW₁_open
  have hz₀_V : Ψ z₀ ∈ e.source ∩ e ⁻¹' (ph '' W₁) :=
    ⟨hΨz₀_src, ⟨z₀, hz₀_W₁, rfl⟩⟩
  refine Filter.mem_of_superset (hV_open.mem_nhds hz₀_V) ?_
  rintro y ⟨hy_src, z, hz_W₁, hz_eq⟩
  have hy_eq : Ψ z = y := e.injOn hz_W₁.2 hy_src hz_eq
  exact ⟨z, hz_W₁.1.1, hy_eq⟩

end TorusLocalChartAndOpenImage

/-! ## Section 4: Globally Continuous Bump-Supported Radial Push-Outs -/

section SingleChartRadialPushOut

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Piecewise-linear unit clamp `max 0 (min 1 t)` on `ℝ`. -/
def r2bUnitClamp (t : ℝ) : ℝ := max 0 (min 1 t)

lemma continuous_r2bUnitClamp : Continuous r2bUnitClamp :=
  continuous_const.max (continuous_const.min continuous_id)

lemma r2bUnitClamp_bounds (t : ℝ) : 0 ≤ r2bUnitClamp t ∧ r2bUnitClamp t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma r2bUnitClamp_eq_zero {t : ℝ} (ht : t ≤ 0) : r2bUnitClamp t = 0 := by
  unfold r2bUnitClamp
  rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht]

lemma r2bUnitClamp_eq_one {t : ℝ} (ht : 1 ≤ t) : r2bUnitClamp t = 1 := by
  unfold r2bUnitClamp
  rw [min_eq_left ht, max_eq_right zero_le_one]

/-- **Base-Chart Globally Continuous Radial Push-Out (`r2b_chart_radial_pushout_box`)**:
Given a smooth regular 4D immersion `Ψ : U_Ψ → M`, nonempty compact base `A ⊆ Euc 2`, `δ_u > 0`,
`r_lo ∈ (0, 1)`, `ε > 0` such that `Ψ` is injective on `N_full = cthickening δ_u A × closedBall 0 (1 + 2ε) ⊆ U_Ψ`,
constructs a **globally continuous** map `P : C(M, M)` which:
- equals `id` outside `Ψ '' (cthickening δ_u A × {r_lo / 2 ≤ ‖v‖ ≤ 1 + 2 * ε})`,
- pushes EVERY `Ψ (u, v)` (`u ∈ A`, `r_lo ≤ ‖v‖ ≤ 1 + ε`) radially outward to `Ψ (u, ((1 + ε) / ‖v‖) • v)`,
- preserves `u` and only increases `‖v‖` within `[‖v‖, max ‖v‖ (1 + ε)]` inside the box,
- clears EVERY point avoiding `Ψ '' (A × {‖v‖ < r_lo})` off ALL of `Ψ '' (A × ClosedD2)`! -/
theorem r2b_chart_radial_pushout_box
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {A : Set (Euc 2)} (hA_cpt : IsCompact A) (hA_ne : A.Nonempty)
    {δ_u r_lo ε : ℝ} (hδu0 : 0 < δ_u) (hrlo0 : 0 < r_lo) (hrlo1 : r_lo < 1) (hε0 : 0 < ε)
    (hFull_sub : (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_Ψ)
    (hFull_inj : Set.InjOn Ψ (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) :
    let B_box : Set Euc4 :=
      euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
    ∃ P : C(M, M),
      (∀ x ∉ Ψ '' B_box, P x = x) ∧
      (∀ u ∈ A, ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P (Ψ (euc2ProdToEuc4 (u, v))) = Ψ (euc2ProdToEuc4 (u, ((1 + ε) / ‖v‖) • v))) ∧
      (∀ z ∈ B_box, ∃ t : ℝ, 1 ≤ t ∧
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, t • (euc4ToEuc2Prod z).2) ∈ B_box ∧
        P (Ψ z) = Ψ (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, t • (euc4ToEuc2Prod z).2))) ∧
      (∀ x : M, x ∉ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ {v : Euc 2 | ‖v‖ < r_lo})) →
        P x ∉ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
  classical
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  let N_full : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hB_sub_N : B_box ⊆ N_full := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
    exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hB_cpt : IsCompact B_box := by
    have hcth_cpt : IsCompact (Metric.cthickening δ_u A) := by
      obtain ⟨R, hR⟩ := hA_cpt.isBounded.subset_closedBall (0 : Euc 2)
      refine (isCompact_closedBall (0 : Euc 2) (R + δ_u + 1)).of_isClosed_subset Metric.isClosed_cthickening ?_
      intro u hu
      have hinf : Metric.infDist u A ≤ δ_u :=
        ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)
      obtain ⟨a, haA, ha_eq⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
      have haR : dist a 0 ≤ R := Metric.mem_closedBall.mp (hR haA)
      rw [Metric.mem_closedBall]
      calc dist u 0 ≤ dist u a + dist a 0 := dist_triangle _ _ _
        _ ≤ δ_u + R := by rw [← ha_eq]; linarith
        _ ≤ R + δ_u + 1 := by linarith
    have hann_cpt : IsCompact {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε} :=
      (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun v hv => mem_closedBall_zero_iff.mpr hv.2
    exact (hcth_cpt.prod hann_cpt).image euc2ProdToEuc4CLM.continuous
  have hB_UΨ : B_box ⊆ U_Ψ := hB_sub_N.trans hFull_sub
  have hB_inj : Set.InjOn Ψ B_box := hFull_inj.mono hB_sub_N
  -- Continuous inverse on compact `B_box` → `Ψ '' B_box` via `Continuous.homeoOfEquivCompactToT2`!
  haveI : CompactSpace B_box := isCompact_iff_compactSpace.mp hB_cpt
  let fB_eq : B_box ≃ (Ψ '' B_box) := Equiv.ofBijective
    (fun z : B_box => (⟨Ψ z.1, ⟨z.1, z.2, rfl⟩⟩ : Ψ '' B_box))
    ⟨fun z₁ z₂ h => Subtype.ext (hB_inj z₁.2 z₂.2 (congrArg Subtype.val h)),
     fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩
  have hfB_cont : Continuous fB_eq :=
    ((hΨ_cd.continuousOn.mono hB_UΨ).comp_continuous continuous_subtype_val (fun z => z.2)).subtype_mk _
  let homeoB : B_box ≃ₜ (Ψ '' B_box) := hfB_cont.homeoOfEquivCompactToT2
  -- Define radial push map `T : Euc4 → Euc4` on `B_box`!
  let χ_u : Euc 2 → ℝ := fun u => r2bUnitClamp (1 - Metric.infDist u A / δ_u)
  let χ_v : ℝ → ℝ := fun r =>
    min (r2bUnitClamp ((r - r_lo / 2) / (r_lo / 2))) (r2bUnitClamp ((1 + 2 * ε - r) / ε))
  let rNew : Euc4 → ℝ := fun z =>
    let p := euc4ToEuc2Prod z
    ‖p.2‖ + χ_u p.1 * χ_v ‖p.2‖ * max 0 (1 + ε - ‖p.2‖)
  let T : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, (rNew z / ‖p.2‖) • p.2)
  have hχu_c : Continuous χ_u :=
    continuous_r2bUnitClamp.comp (continuous_const.sub ((Metric.continuous_infDist_pt A).div_const δ_u))
  have hχv_c : Continuous χ_v :=
    (continuous_r2bUnitClamp.comp ((continuous_id.sub continuous_const).div_const (r_lo / 2))).min
      (continuous_r2bUnitClamp.comp ((continuous_const.sub continuous_id).div_const ε))
  have hrNew_c : Continuous rNew :=
    (euc4SndCLM.continuous.norm).add
      (((hχu_c.comp euc4FstCLM.continuous).mul (hχv_c.comp euc4SndCLM.continuous.norm)).mul
        (continuous_const.max (continuous_const.sub euc4SndCLM.continuous.norm)))
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χ_u (euc4ToEuc2Prod z).1 * χ_v ‖(euc4ToEuc2Prod z).2‖ ∧
      χ_u (euc4ToEuc2Prod z).1 * χ_v ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := fun z => by
    have h1 := r2bUnitClamp_bounds (1 - Metric.infDist (euc4ToEuc2Prod z).1 A / δ_u)
    have h2 := r2bUnitClamp_bounds ((‖(euc4ToEuc2Prod z).2‖ - r_lo / 2) / (r_lo / 2))
    have h3 := r2bUnitClamp_bounds ((1 + 2 * ε - ‖(euc4ToEuc2Prod z).2‖) / ε)
    have hv0 : 0 ≤ χ_v ‖(euc4ToEuc2Prod z).2‖ := le_min h2.1 h3.1
    have hv1 : χ_v ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := (min_le_left _ _).trans h2.2
    exact ⟨mul_nonneg h1.1 hv0, by nlinarith⟩
  have hT_props : ∀ z ∈ B_box,
      ‖(euc4ToEuc2Prod z).2‖ ≤ rNew z ∧ rNew z ≤ 1 + 2 * ε ∧ T z ∈ B_box := fun z hz => by
    rcases hz with ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
    have hp : euc4ToEuc2Prod (euc2ProdToEuc4 (u, v)) = (u, v) := euc4ToEuc2Prod_euc2ProdToEuc4 (u, v)
    have hχ := hχ_bounds (euc2ProdToEuc4 (u, v))
    have hge : ‖v‖ ≤ rNew (euc2ProdToEuc4 (u, v)) := by
      dsimp only [rNew]; rw [hp]; dsimp only
      have : 0 ≤ χ_u u * χ_v ‖v‖ * max 0 (1 + ε - ‖v‖) := mul_nonneg (by rw [hp] at hχ; exact hχ.1) (le_max_left _ _)
      linarith
    have hle : rNew (euc2ProdToEuc4 (u, v)) ≤ 1 + 2 * ε := by
      dsimp only [rNew]; rw [hp]; dsimp only
      have hχ1 : χ_u u * χ_v ‖v‖ ≤ 1 := by rw [hp] at hχ; exact hχ.2
      by_cases hcmp : ‖v‖ ≤ 1 + ε
      · rw [max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_left (by linarith), mul_zero, add_zero]; exact hv2
    have hvpos : 0 < ‖v‖ := by linarith
    have hT_norm : ‖(rNew (euc2ProdToEuc4 (u, v)) / ‖v‖) • v‖ = rNew (euc2ProdToEuc4 (u, v)) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hvpos.le),
        div_mul_cancel₀ _ hvpos.ne']
    refine ⟨by rwa [hp], hle, ?_⟩
    exact ⟨(u, (rNew (euc2ProdToEuc4 (u, v)) / ‖v‖) • v), ⟨hu, by rw [hT_norm]; linarith, by rw [hT_norm]; exact hle⟩,
      by dsimp only [T]; rw [hp]⟩
  have hT_cont : ContinuousOn T B_box := by
    refine euc2ProdToEuc4CLM.continuous.comp_continuousOn
      (euc4FstCLM.continuous.continuousOn.prodMk ?_)
    have hdiv : ContinuousOn (fun z : Euc4 => rNew z / ‖(euc4ToEuc2Prod z).2‖) B_box :=
      hrNew_c.continuousOn.div euc4SndCLM.continuous.norm.continuousOn fun z hz => by
        rcases hz with ⟨⟨u, v⟩, ⟨_, hv1, _⟩, rfl⟩
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; linarith
    exact hdiv.smul euc4SndCLM.continuous.continuousOn
  -- Open interior `W_int ⊆ B_box` where `T` can move points; on `B_box \ W_int`, `T = id`!
  let W_int : Set Euc4 :=
    {z : Euc4 | Metric.infDist (euc4ToEuc2Prod z).1 A < δ_u ∧
      r_lo / 2 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 2 * ε}
  have hWint_open : IsOpen W_int :=
    (isOpen_lt ((Metric.continuous_infDist_pt A).comp euc4FstCLM.continuous) continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hWint_sub_B : W_int ⊆ B_box := fun z hz => by
    obtain ⟨a, haA, hda⟩ := (Metric.infDist_lt_iff hA_ne).mp hz.1
    have hcth : (euc4ToEuc2Prod z).1 ∈ Metric.cthickening δ_u A :=
      Metric.mem_cthickening_iff.mpr
        ((Metric.infEDist_le_edist_of_mem haA).trans (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hda.le))
    exact ⟨euc4ToEuc2Prod z, ⟨hcth, hz.2.1.le, hz.2.2.le⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hT_id_bdry : ∀ z ∈ B_box, z ∉ W_int → T z = z := fun z hz hnot => by
    rcases hz with ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
    have hp : euc4ToEuc2Prod (euc2ProdToEuc4 (u, v)) = (u, v) := euc4ToEuc2Prod_euc2ProdToEuc4 (u, v)
    have hχ0 : χ_u u * χ_v ‖v‖ = 0 := by
      simp only [W_int, mem_setOf_eq, hp, not_and, not_lt] at hnot
      by_cases h1 : Metric.infDist u A < δ_u
      · by_cases h2 : r_lo / 2 < ‖v‖
        · have h3 : 1 + 2 * ε ≤ ‖v‖ := hnot h1 h2
          have hv0 : χ_v ‖v‖ = 0 := by
            have hc2 : r2bUnitClamp ((1 + 2 * ε - ‖v‖) / ε) = 0 :=
              r2bUnitClamp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le)
            have hc1 := (r2bUnitClamp_bounds ((‖v‖ - r_lo / 2) / (r_lo / 2))).1
            dsimp only [χ_v]; rw [hc2, min_eq_right hc1]
          rw [hv0, mul_zero]
        · have h2' : ‖v‖ ≤ r_lo / 2 := not_lt.mp h2
          have hv0 : χ_v ‖v‖ = 0 := by
            have hc1 : r2bUnitClamp ((‖v‖ - r_lo / 2) / (r_lo / 2)) = 0 :=
              r2bUnitClamp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
            have hc2 := (r2bUnitClamp_bounds ((1 + 2 * ε - ‖v‖) / ε)).1
            dsimp only [χ_v]; rw [hc1, min_eq_left hc2]
          rw [hv0, mul_zero]
      · have h1' : δ_u ≤ Metric.infDist u A := not_lt.mp h1
        have hu0 : χ_u u = 0 := r2bUnitClamp_eq_zero (by
          rw [sub_nonpos, le_div_iff₀ hδu0]; linarith)
        rw [hu0, zero_mul]
    have hvpos : 0 < ‖v‖ := by linarith
    dsimp only [T, rNew]; rw [hp]; dsimp only
    rw [hχ0, zero_mul, add_zero, div_self hvpos.ne', one_smul]
  -- Define globally continuous `P : M → M`!
  let P_fun : M → M := fun x =>
    if hx : x ∈ Ψ '' B_box then Ψ (T (homeoB.symm ⟨x, hx⟩).1) else x
  have hP_on_B : ∀ z ∈ B_box, P_fun (Ψ z) = Ψ (T z) := fun z hz => by
    have hmem : Ψ z ∈ Ψ '' B_box := ⟨z, hz, rfl⟩
    dsimp only [P_fun]; rw [dite_eq_left hmem]
    have hinv : (homeoB.symm ⟨Ψ z, hmem⟩).1 = z := by
      have h1 : homeoB ⟨z, hz⟩ = ⟨Ψ z, hmem⟩ := rfl
      simpa [h1] using congrArg Subtype.val (homeoB.symm_apply_apply ⟨z, hz⟩)
    rw [hinv]
  have hP_cont : Continuous P_fun := by
    have hcl1 : IsClosed (Ψ '' B_box) := (hB_cpt.image_of_continuousOn (hΨ_cd.continuousOn.mono hB_UΨ)).isClosed
    have hcl2 : IsClosed (Ψ '' W_int)ᶜ :=
      (r2b_open_image_of_local_diffeo hUΨ_open hWint_open (hWint_sub_B.trans hB_UΨ) hΨ_cd hΨ_bij).isClosed_compl
    have hcov : (Ψ '' B_box) ∪ (Ψ '' W_int)ᶜ = Set.univ := by
      ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases h : x ∈ Ψ '' W_int
      · exact Or.inl (Set.image_mono hWint_sub_B h)
      · exact Or.inr h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · -- Continuous on `Ψ '' B_box` via `homeoB.symm`
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun x : Ψ '' B_box => Ψ (T (homeoB.symm x).1)) :=
        (hΨ_cd.continuousOn.mono hB_UΨ).comp_continuous
          (hT_cont.comp_continuous (continuous_subtype_val.comp homeoB.symm.continuous)
            fun x => (homeoB.symm x).2)
          fun x => (hT_props _ (homeoB.symm x).2).2.2
      exact h1.congr fun x => by
        change Ψ (T (homeoB.symm x).1) = P_fun x.1
        dsimp only [P_fun]; rw [dite_eq_left x.2]
    · -- Equals `id` on `(Ψ '' W_int)ᶜ`
      refine continuousOn_id.congr fun x hx => ?_
      change P_fun x = x
      dsimp only [P_fun]
      by_cases hB : x ∈ Ψ '' B_box
      · rw [dite_eq_left hB]
        let z := (homeoB.symm ⟨x, hB⟩).1
        have hzB : z ∈ B_box := (homeoB.symm ⟨x, hB⟩).2
        have hΨz : Ψ z = x := congrArg Subtype.val (homeoB.apply_symm_apply ⟨x, hB⟩)
        have hz_notW : z ∉ W_int := fun hzW => hx ⟨z, hzW, hΨz⟩
        rw [hT_id_bdry z hzB hz_notW, hΨz]
      · rw [dite_eq_right hB]
  refine ⟨⟨P_fun, hP_cont⟩, fun x hx => by change P_fun x = x; dsimp only [P_fun]; rw [dite_eq_right hx],
    fun u hu v hv1 hv2 => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · have hu_cth : u ∈ Metric.cthickening δ_u A :=
      Metric.mem_cthickening_iff.mpr (by rw [Metric.infEDist_zero_of_mem hu]; exact bot_le)
    have hzB : euc2ProdToEuc4 (u, v) ∈ B_box :=
      ⟨(u, v), ⟨hu_cth, by linarith, by linarith⟩, rfl⟩
    change P_fun (Ψ (euc2ProdToEuc4 (u, v))) = _
    rw [hP_on_B _ hzB]
    have hp : euc4ToEuc2Prod (euc2ProdToEuc4 (u, v)) = (u, v) := euc4ToEuc2Prod_euc2ProdToEuc4 (u, v)
    have hχu1 : χ_u u = 1 := by
      dsimp only [χ_u]; rw [Metric.infDist_zero_of_mem hu, zero_div, sub_zero]; exact r2bUnitClamp_eq_one le_rfl
    have hχv1 : χ_v ‖v‖ = 1 := by
      have hc1 : r2bUnitClamp ((‖v‖ - r_lo / 2) / (r_lo / 2)) = 1 :=
        r2bUnitClamp_eq_one ((le_div_iff₀ (by positivity)).mpr (by linarith))
      have hc2 : r2bUnitClamp ((1 + 2 * ε - ‖v‖) / ε) = 1 :=
        r2bUnitClamp_eq_one ((le_div_iff₀ hε0).mpr (by linarith))
      dsimp only [χ_v]; rw [hc1, hc2, min_self]
    have hrn : rNew (euc2ProdToEuc4 (u, v)) = 1 + ε := by
      dsimp only [rNew]; rw [hp]; dsimp only
      rw [hχu1, hχv1, mul_one, one_mul, max_eq_right (by linarith)]; ring
    dsimp only [T]; rw [hp, hrn]
  · have hTp := hT_props z hz
    rcases hz with ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
    have hp : euc4ToEuc2Prod (euc2ProdToEuc4 (u, v)) = (u, v) := euc4ToEuc2Prod_euc2ProdToEuc4 (u, v)
    have hvpos : 0 < ‖v‖ := by linarith
    refine ⟨rNew (euc2ProdToEuc4 (u, v)) / ‖v‖, (one_le_div hvpos).mpr (by rw [hp] at hTp; exact hTp.1),
      by dsimp only [T] at hTp; rw [hp] at hTp; exact hTp.2.2, ?_⟩
    change P_fun (Ψ (euc2ProdToEuc4 (u, v))) = _
    rw [hP_on_B _ ⟨(u, v), ⟨hu, hv1, hv2⟩, rfl⟩]
    dsimp only [T]; rw [hp]
  · -- Clearance off `Ψ '' (A × ClosedD2)`!
    rintro ⟨z', ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hEq⟩
    have hu'_cth : u' ∈ Metric.cthickening δ_u A :=
      Metric.mem_cthickening_iff.mpr (by rw [Metric.infEDist_zero_of_mem hu']; exact bot_le)
    have hz'_N : euc2ProdToEuc4 (u', v') ∈ N_full :=
      ⟨(u', v'), ⟨hu'_cth,
        mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv').trans (by linarith))⟩, rfl⟩
    by_cases hxB : x ∈ Ψ '' B_box
    · rcases hxB with ⟨z, hzB, rfl⟩
      have hTp := hT_props z hzB
      change Ψ (euc2ProdToEuc4 (u', v')) = P_fun (Ψ z) at hEq
      rw [hP_on_B z hzB] at hEq
      have hTz_eq : T z = euc2ProdToEuc4 (u', v') :=
        hFull_inj (hB_sub_N hTp.2.2) hz'_N hEq.symm
      rcases hzB with ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
      have hp : euc4ToEuc2Prod (euc2ProdToEuc4 (u, v)) = (u, v) := euc4ToEuc2Prod_euc2ProdToEuc4 (u, v)
      have hpair : (u, (rNew (euc2ProdToEuc4 (u, v)) / ‖v‖) • v) = (u', v') := by
        have := congrArg euc4ToEuc2Prod hTz_eq
        simpa [T, hp, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hu_eq : u = u' := congrArg Prod.fst hpair
      have hv_eq : (rNew (euc2ProdToEuc4 (u, v)) / ‖v‖) • v = v' := congrArg Prod.snd hpair
      subst hu_eq
      have hv_ge_rlo : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hx ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨hu', hlt⟩, rfl⟩, rfl⟩
      have hvpos : 0 < ‖v‖ := by linarith
      have hrn_gt1 : 1 < rNew (euc2ProdToEuc4 (u, v)) := by
        by_cases hle : ‖v‖ ≤ 1 + ε
        · have hχu1 : χ_u u = 1 := by
            dsimp only [χ_u]; rw [Metric.infDist_zero_of_mem hu', zero_div, sub_zero]; exact r2bUnitClamp_eq_one le_rfl
          have hχv1 : χ_v ‖v‖ = 1 := by
            have hc1 : r2bUnitClamp ((‖v‖ - r_lo / 2) / (r_lo / 2)) = 1 :=
              r2bUnitClamp_eq_one ((le_div_iff₀ (by positivity)).mpr (by linarith))
            have hc2 : r2bUnitClamp ((1 + 2 * ε - ‖v‖) / ε) = 1 :=
              r2bUnitClamp_eq_one ((le_div_iff₀ hε0).mpr (by linarith))
            dsimp only [χ_v]; rw [hc1, hc2, min_self]
          dsimp only [rNew]; rw [hp]; dsimp only
          rw [hχu1, hχv1, mul_one, one_mul, max_eq_right (by linarith)]; linarith
        · have hge := hTp.1; rw [hp] at hge; linarith
      have hnv' : ‖v'‖ = rNew (euc2ProdToEuc4 (u, v)) := by
        rw [← hv_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hvpos.le),
          div_mul_cancel₀ _ hvpos.ne']
      have hv'1 : ‖v'‖ ≤ 1 := mem_closedBall_zero_iff.mp hv'
      linarith
    · have hPx : P_fun x = x := by dsimp only [P_fun]; rw [dite_eq_right hxB]
      change Ψ (euc2ProdToEuc4 (u', v')) = P_fun x at hEq
      rw [hPx] at hEq
      have hv'_lt : ‖v'‖ < r_lo := by
        by_contra hge; push Not at hge
        exact hxB ⟨euc2ProdToEuc4 (u', v'),
          ⟨(u', v'), ⟨Metric.mem_cthickening_iff.mpr (by rw [Metric.infEDist_zero_of_mem hu']; exact bot_le), by linarith,
            (mem_closedBall_zero_iff.mp hv').trans (by linarith)⟩, rfl⟩, hEq⟩
      exact hx ⟨euc2ProdToEuc4 (u', v'), ⟨(u', v'), ⟨hu', hv'_lt⟩, rfl⟩, hEq⟩

/-- Smooth puncture-boundary distance function `Q(θ, φ) = ‖θ - e₀‖² + ‖φ - e₀‖²` on `r2bTorusUnpackDom`. -/
def r2bTorusQ (z : Euc4) : ℝ :=
  ‖r2bTorusUnpackTheta z - torusBaseE0‖ ^ 2 + ‖r2bTorusUnpackPhi z - torusBaseE0‖ ^ 2

lemma continuousOn_r2bTorusQ : ContinuousOn r2bTorusQ r2bTorusUnpackDom :=
  (((continuousOn_r2bTorusUnpackTheta.sub continuousOn_const).norm).pow 2).add
    (((continuousOn_r2bTorusUnpackPhi.sub continuousOn_const).norm).pow 2)

/-- **Torus-Chart Globally Continuous Radial Push-Out (`r2b_torus_radial_pushout_box`)**:
Exact torus analogue of `r2b_chart_radial_pushout_box`: pushes `{Q(θ, φ) ≥ 1/16 + η_Q} × {r_lo ≤ ‖v‖ ≤ 1 + ε}`
radially onto `{‖v‖ = 1 + ε}`, acting as `id` outside the compact interior box
`{Q(θ, φ) ≥ 1/16 + η_Q / 2} × {r_lo / 2 ≤ ‖v‖ ≤ 1 + 2 * ε}` (strictly away from `torusPuncturedBdry`!). -/
theorem r2b_torus_radial_pushout_box
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {η_Q r_lo ε : ℝ} (hηQ0 : 0 < η_Q) (hrlo0 : 0 < r_lo) (hrlo1 : r_lo < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hFull_sub : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG)
    (hFull_inj : Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) :
    let B_tor : Set Euc4 :=
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
          {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
    ∃ P : C(M, M),
      (∀ x ∉ G '' B_tor, P x = x) ∧
      (∀ θ φ : BoundaryS1, 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
        ∀ v : Euc 2, r_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        P (G (torusThickMap θ.1 φ.1 v)) = G (torusThickMap θ.1 φ.1 (((1 + ε) / ‖v‖) • v))) ∧
      (∀ z ∈ B_tor, z ∈ r2bTorusUnpackDom ∧ ∃ t : ℝ, 1 ≤ t ∧
        torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (t • r2bTorusUnpackV z) ∈ B_tor ∧
        P (G z) = G (torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (t • r2bTorusUnpackV z))) ∧
      (∀ x : M,
        (∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
          (‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q ∨ ‖v.1‖ < r_lo) →
          (θ, φ) ∈ torusPunctured2D → x ≠ G (torusThickMap θ.1 φ.1 v.1)) →
        P x ∉ G '' modelPuncturedTorus4D) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let Q_set : Set (BoundaryS1 × BoundaryS1) :=
    {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
  let V_ann : Set (Euc 2) := {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε}
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := by
    have hv0 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
    have hv1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul hv0)).smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_const.add (continuous_const.mul hv1)).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  let B_tor : Set Euc4 := mkT '' (Q_set ×ˢ V_ann)
  let N_full : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hB_sub_N : B_tor ⊆ N_full := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv1, hv2⟩, rfl⟩
    exact ⟨(q, v), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq], mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  have hN_dom : ∀ z ∈ N_full, z ∈ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    have hv2 : ‖v‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv
    have h0 : |v 0| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (0 : Fin 2)).trans hv2
    have h1 : |v 1| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv2
    exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h1).1])).1
  have hB_cpt : IsCompact B_tor := by
    have hQ_cl : IsClosed Q_set := isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hV_cpt : IsCompact V_ann :=
      (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun v hv => mem_closedBall_zero_iff.mpr hv.2
    exact (hQ_cl.isCompact.prod hV_cpt).image hmkT_c
  have hB_UG : B_tor ⊆ UG := hB_sub_N.trans hFull_sub
  have hB_inj : Set.InjOn G B_tor := hFull_inj.mono hB_sub_N
  haveI : CompactSpace B_tor := isCompact_iff_compactSpace.mp hB_cpt
  let fB_eq : B_tor ≃ (G '' B_tor) := Equiv.ofBijective
    (fun z : B_tor => (⟨G z.1, ⟨z.1, z.2, rfl⟩⟩ : G '' B_tor))
    ⟨fun z₁ z₂ h => Subtype.ext (hB_inj z₁.2 z₂.2 (congrArg Subtype.val h)),
     fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩
  have hfB_cont : Continuous fB_eq :=
    ((hG_cd.continuousOn.mono hB_UG).comp_continuous continuous_subtype_val (fun z => z.2)).subtype_mk _
  let homeoB : B_tor ≃ₜ (G '' B_tor) := hfB_cont.homeoOfEquivCompactToT2
  -- Define radial push `T : Euc4 → Euc4` in `r2bTorusUnpack` coordinates!
  let χ_Q : Euc4 → ℝ := fun z => r2bUnitClamp ((r2bTorusQ z - (1 / 16 + η_Q / 2)) / (η_Q / 2))
  let χ_v : ℝ → ℝ := fun r =>
    min (r2bUnitClamp ((r - r_lo / 2) / (r_lo / 2))) (r2bUnitClamp ((1 + 2 * ε - r) / ε))
  let rNew : Euc4 → ℝ := fun z =>
    let v := r2bTorusUnpackV z
    ‖v‖ + χ_Q z * χ_v ‖v‖ * max 0 (1 + ε - ‖v‖)
  let T : Euc4 → Euc4 := fun z =>
    let v := r2bTorusUnpackV z
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) ((rNew z / ‖v‖) • v)
  have hχQ_c : ContinuousOn χ_Q r2bTorusUnpackDom :=
    continuous_r2bUnitClamp.comp_continuousOn ((continuousOn_r2bTorusQ.sub continuousOn_const).div_const (η_Q / 2))
  have hχv_c : Continuous χ_v :=
    (continuous_r2bUnitClamp.comp ((continuous_id.sub continuous_const).div_const (r_lo / 2))).min
      (continuous_r2bUnitClamp.comp ((continuous_const.sub continuous_id).div_const ε))
  have hV_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
  have hrNew_c : ContinuousOn rNew r2bTorusUnpackDom :=
    hV_c.norm.add ((hχQ_c.mul (hχv_c.comp_continuousOn hV_c.norm)).mul
      ((continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.sub hV_c.norm)))
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χ_Q z * χ_v ‖r2bTorusUnpackV z‖ ∧ χ_Q z * χ_v ‖r2bTorusUnpackV z‖ ≤ 1 := fun z => by
    have h1 : 0 ≤ χ_Q z ∧ χ_Q z ≤ 1 := r2bUnitClamp_bounds ((r2bTorusQ z - (1 / 16 + η_Q / 2)) / (η_Q / 2))
    have h2 := r2bUnitClamp_bounds ((‖r2bTorusUnpackV z‖ - r_lo / 2) / (r_lo / 2))
    have h3 := r2bUnitClamp_bounds ((1 + 2 * ε - ‖r2bTorusUnpackV z‖) / ε)
    have hv0 : 0 ≤ χ_v ‖r2bTorusUnpackV z‖ := le_min h2.1 h3.1
    have hv1 : χ_v ‖r2bTorusUnpackV z‖ ≤ 1 := (min_le_left _ _).trans h2.2
    exact ⟨mul_nonneg h1.1 hv0, by nlinarith [h1.1, h1.2, hv0, hv1]⟩
  have hunpack_mkT : ∀ (θ φ : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
      torusThickMap θ.1 φ.1 v ∈ r2bTorusUnpackDom ∧
      r2bTorusUnpackV (torusThickMap θ.1 φ.1 v) = v ∧
      r2bTorusUnpackTheta (torusThickMap θ.1 φ.1 v) = θ.1 ∧
      r2bTorusUnpackPhi (torusThickMap θ.1 φ.1 v) = φ.1 := fun θ φ v hv => by
    have h0 : |v 0| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (0 : Fin 2)).trans hv
    have h1 : |v 1| ≤ 1 + 2 * ε := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v (1 : Fin 2)).trans hv
    exact r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h1).1])
  have hT_props : ∀ z ∈ B_tor,
      ‖r2bTorusUnpackV z‖ ≤ rNew z ∧ rNew z ≤ 1 + 2 * ε ∧ T z ∈ B_tor := fun z hz => by
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv1, hv2⟩, rfl⟩
    have hu := hunpack_mkT θ φ v hv2
    have hχ := hχ_bounds (torusThickMap θ.1 φ.1 v)
    have hge : ‖v‖ ≤ rNew (torusThickMap θ.1 φ.1 v) := by
      dsimp only [rNew]; rw [hu.2.1]
      have : 0 ≤ χ_Q (torusThickMap θ.1 φ.1 v) * χ_v ‖v‖ * max 0 (1 + ε - ‖v‖) :=
        mul_nonneg (by rw [hu.2.1] at hχ; exact hχ.1) (le_max_left _ _)
      linarith
    have hle : rNew (torusThickMap θ.1 φ.1 v) ≤ 1 + 2 * ε := by
      dsimp only [rNew]; rw [hu.2.1]
      have hχ1 : χ_Q (torusThickMap θ.1 φ.1 v) * χ_v ‖v‖ ≤ 1 := by rw [hu.2.1] at hχ; exact hχ.2
      by_cases hcmp : ‖v‖ ≤ 1 + ε
      · rw [max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_left (by linarith), mul_zero, add_zero]; exact hv2
    have hvpos : 0 < ‖v‖ := by linarith
    have hTn : ‖(rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v‖ = rNew (torusThickMap θ.1 φ.1 v) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hvpos.le), div_mul_cancel₀ _ hvpos.ne']
    refine ⟨by rw [hu.2.1]; exact hge, hle, ?_⟩
    refine ⟨((θ, φ), (rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v), ⟨hq, by rw [hTn]; linarith, by rw [hTn]; exact hle⟩, ?_⟩
    dsimp only [T, mkT]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
  have hT_cont : ContinuousOn T B_tor := by
    have hB_dom : B_tor ⊆ r2bTorusUnpackDom := fun z hz => hN_dom z (hB_sub_N hz)
    have hvn : ContinuousOn (fun z => (rNew z / ‖r2bTorusUnpackV z‖) • r2bTorusUnpackV z) B_tor :=
      ((hrNew_c.mono hB_dom).div ((hV_c.mono hB_dom).norm) fun z hz => by
        rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv1, hv2⟩, rfl⟩
        rw [(hunpack_mkT θ φ v hv2).2.1]; linarith).smul (hV_c.mono hB_dom)
    have h0 : ContinuousOn (fun z => ((rNew z / ‖r2bTorusUnpackV z‖) • r2bTorusUnpackV z) 0) B_tor :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hvn
    have h1 : ContinuousOn (fun z => ((rNew z / ‖r2bTorusUnpackV z‖) • r2bTorusUnpackV z) 1) B_tor :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hvn
    exact euc2ProdToEuc4CLM.continuous.comp_continuousOn
      (((continuousOn_const.add (continuousOn_const.mul h0)).smul (continuousOn_r2bTorusUnpackTheta.mono hB_dom)).prodMk
        ((continuousOn_const.add (continuousOn_const.mul h1)).smul (continuousOn_r2bTorusUnpackPhi.mono hB_dom)))
  -- Open interior `W_int ⊆ B_tor`:
  let W_int : Set Euc4 :=
    r2bTorusUnpackDom ∩ {z : Euc4 | 1 / 16 + η_Q / 2 < r2bTorusQ z ∧
      r_lo / 2 < ‖r2bTorusUnpackV z‖ ∧ ‖r2bTorusUnpackV z‖ < 1 + 2 * ε}
  have hWint_open : IsOpen W_int := by
    have h1 : IsOpen (r2bTorusUnpackDom ∩ {z | 1 / 16 + η_Q / 2 < r2bTorusQ z}) :=
      continuousOn_r2bTorusQ.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi
    have h2 : IsOpen (r2bTorusUnpackDom ∩ {z | r_lo / 2 < ‖r2bTorusUnpackV z‖}) :=
      hV_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi
    have h3 : IsOpen (r2bTorusUnpackDom ∩ {z | ‖r2bTorusUnpackV z‖ < 1 + 2 * ε}) :=
      hV_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have hEq : W_int = (r2bTorusUnpackDom ∩ {z | 1 / 16 + η_Q / 2 < r2bTorusQ z}) ∩
        ((r2bTorusUnpackDom ∩ {z | r_lo / 2 < ‖r2bTorusUnpackV z‖}) ∩
         (r2bTorusUnpackDom ∩ {z | ‖r2bTorusUnpackV z‖ < 1 + 2 * ε})) := by
      ext z
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩, ⟨h1, h4⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]; exact h1.inter (h2.inter h3)
  have hWint_sub_B : W_int ⊆ B_tor := fun z hz => by
    have hθ_n : ‖r2bTorusUnpackTheta z‖ = 1 := by
      unfold r2bTorusUnpackTheta
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.1)]
    have hφ_n : ‖r2bTorusUnpackPhi z‖ = 1 := by
      unfold r2bTorusUnpackPhi
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.2)]
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr hθ_n⟩
    let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr hφ_n⟩
    exact ⟨((θ, φ), r2bTorusUnpackV z), ⟨hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩, r2bTorusUnpack_reconstruct hz.1⟩
  have hT_id_bdry : ∀ z ∈ B_tor, z ∉ W_int → T z = z := fun z hz hnot => by
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv1, hv2⟩, rfl⟩
    have hu := hunpack_mkT θ φ v hv2
    have hQeq : r2bTorusQ (torusThickMap θ.1 φ.1 v) = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      unfold r2bTorusQ; rw [hu.2.2.1, hu.2.2.2]
    have hχ0 : χ_Q (torusThickMap θ.1 φ.1 v) * χ_v ‖v‖ = 0 := by
      have hnot' : ¬ (1 / 16 + η_Q / 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
          r_lo / 2 < ‖v‖ ∧ ‖v‖ < 1 + 2 * ε) := fun h =>
        hnot ⟨hu.1, by
          change 1 / 16 + η_Q / 2 < r2bTorusQ (torusThickMap θ.1 φ.1 v) ∧
            r_lo / 2 < ‖r2bTorusUnpackV (torusThickMap θ.1 φ.1 v)‖ ∧
            ‖r2bTorusUnpackV (torusThickMap θ.1 φ.1 v)‖ < 1 + 2 * ε
          rw [hQeq, hu.2.1]; exact h⟩
      simp only [not_and, not_lt] at hnot'
      by_cases h1 : 1 / 16 + η_Q / 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      · by_cases h2 : r_lo / 2 < ‖v‖
        · have h3 : 1 + 2 * ε ≤ ‖v‖ := hnot' h1 h2
          have hv0 : χ_v ‖v‖ = 0 := by
            have hc2 : r2bUnitClamp ((1 + 2 * ε - ‖v‖) / ε) = 0 :=
              r2bUnitClamp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le)
            have hc1 := (r2bUnitClamp_bounds ((‖v‖ - r_lo / 2) / (r_lo / 2))).1
            dsimp only [χ_v]; rw [hc2, min_eq_right hc1]
          rw [hv0, mul_zero]
        · have h2' : ‖v‖ ≤ r_lo / 2 := not_lt.mp h2
          have hv0 : χ_v ‖v‖ = 0 := by
            have hc1 : r2bUnitClamp ((‖v‖ - r_lo / 2) / (r_lo / 2)) = 0 :=
              r2bUnitClamp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
            have hc2 := (r2bUnitClamp_bounds ((1 + 2 * ε - ‖v‖) / ε)).1
            dsimp only [χ_v]; rw [hc1, min_eq_left hc2]
          rw [hv0, mul_zero]
      · have h1' : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q / 2 := not_lt.mp h1
        have hq0 : χ_Q (torusThickMap θ.1 φ.1 v) = 0 := by
          dsimp only [χ_Q]; rw [hQeq]
          exact r2bUnitClamp_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        rw [hq0, zero_mul]
    have hvpos : 0 < ‖v‖ := by linarith
    dsimp only [T, rNew]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
    rw [hχ0, zero_mul, add_zero, div_self hvpos.ne', one_smul]
  let P_fun : M → M := fun x =>
    if hx : x ∈ G '' B_tor then G (T (homeoB.symm ⟨x, hx⟩).1) else x
  have hP_on_B : ∀ z ∈ B_tor, P_fun (G z) = G (T z) := fun z hz => by
    have hmem : G z ∈ G '' B_tor := ⟨z, hz, rfl⟩
    dsimp only [P_fun]; rw [dite_eq_left hmem]
    have hinv : (homeoB.symm ⟨G z, hmem⟩).1 = z := by
      have h1 : homeoB ⟨z, hz⟩ = ⟨G z, hmem⟩ := rfl
      simpa [h1] using congrArg Subtype.val (homeoB.symm_apply_apply ⟨z, hz⟩)
    rw [hinv]
  have hP_cont : Continuous P_fun := by
    have hcl1 : IsClosed (G '' B_tor) := (hB_cpt.image_of_continuousOn (hG_cd.continuousOn.mono hB_UG)).isClosed
    have hcl2 : IsClosed (G '' W_int)ᶜ :=
      (r2b_open_image_of_local_diffeo hUG_open hWint_open (hWint_sub_B.trans hB_UG) hG_cd hG_bij).isClosed_compl
    have hcov : (G '' B_tor) ∪ (G '' W_int)ᶜ = Set.univ := by
      ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases h : x ∈ G '' W_int
      · exact Or.inl (Set.image_mono hWint_sub_B h)
      · exact Or.inr h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun x : G '' B_tor => G (T (homeoB.symm x).1)) :=
        (hG_cd.continuousOn.mono hB_UG).comp_continuous
          (hT_cont.comp_continuous (continuous_subtype_val.comp homeoB.symm.continuous)
            fun x => (homeoB.symm x).2)
          fun x => (hT_props _ (homeoB.symm x).2).2.2
      exact h1.congr fun x => by
        change G (T (homeoB.symm x).1) = P_fun x.1
        dsimp only [P_fun]; rw [dite_eq_left x.2]
    · refine continuousOn_id.congr fun x hx => ?_
      change P_fun x = x
      dsimp only [P_fun]
      by_cases hB : x ∈ G '' B_tor
      · rw [dite_eq_left hB]
        let z := (homeoB.symm ⟨x, hB⟩).1
        have hzB : z ∈ B_tor := (homeoB.symm ⟨x, hB⟩).2
        have hGz : G z = x := congrArg Subtype.val (homeoB.apply_symm_apply ⟨x, hB⟩)
        have hz_notW : z ∉ W_int := fun hzW => hx ⟨z, hzW, hGz⟩
        rw [hT_id_bdry z hzB hz_notW, hGz]
      · rw [dite_eq_right hB]
  refine ⟨⟨P_fun, hP_cont⟩, fun x hx => by change P_fun x = x; dsimp only [P_fun]; rw [dite_eq_right hx],
    fun θ φ hQ v hv1 hv2 => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · have hzB : torusThickMap θ.1 φ.1 v ∈ B_tor :=
      ⟨((θ, φ), v), ⟨by show 1 / 16 + η_Q / 2 ≤ _; linarith, by linarith, by linarith⟩, rfl⟩
    change P_fun (G (torusThickMap θ.1 φ.1 v)) = _
    rw [hP_on_B _ hzB]
    have hu := hunpack_mkT θ φ v (by linarith)
    have hQeq : r2bTorusQ (torusThickMap θ.1 φ.1 v) = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      unfold r2bTorusQ; rw [hu.2.2.1, hu.2.2.2]
    have hχQ1 : χ_Q (torusThickMap θ.1 φ.1 v) = 1 := by
      dsimp only [χ_Q]; rw [hQeq]
      exact r2bUnitClamp_eq_one ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have hχv1 : χ_v ‖v‖ = 1 := by
      have hc1 : r2bUnitClamp ((‖v‖ - r_lo / 2) / (r_lo / 2)) = 1 :=
        r2bUnitClamp_eq_one ((le_div_iff₀ (by positivity)).mpr (by linarith))
      have hc2 : r2bUnitClamp ((1 + 2 * ε - ‖v‖) / ε) = 1 :=
        r2bUnitClamp_eq_one ((le_div_iff₀ hε0).mpr (by linarith))
      dsimp only [χ_v]; rw [hc1, hc2, min_self]
    have hrn : rNew (torusThickMap θ.1 φ.1 v) = 1 + ε := by
      dsimp only [rNew]; rw [hu.2.1, hχQ1, hχv1, mul_one, one_mul, max_eq_right (by linarith)]; ring
    dsimp only [T]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hrn]
  · have hTp := hT_props z hz
    have hzD := hN_dom z (hB_sub_N hz)
    have hvpos : 0 < ‖r2bTorusUnpackV z‖ := by
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv1, hv2⟩, rfl⟩
      rw [(hunpack_mkT θ φ v hv2).2.1]; linarith
    refine ⟨hzD, rNew z / ‖r2bTorusUnpackV z‖, (one_le_div hvpos).mpr hTp.1, hTp.2.2, ?_⟩
    change P_fun (G z) = _
    rw [hP_on_B z hz]
  · rintro ⟨_, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', -⟩, rfl⟩, hEq⟩
    have hv'1 : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
    have hz'_N : torusThickMap θ'.1 φ'.1 v'.1 ∈ N_full :=
      ⟨((θ', φ'), v'.1), ⟨hq', mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hxB : x ∈ G '' B_tor
    · rcases hxB with ⟨z, hzB, rfl⟩
      have hTp := hT_props z hzB
      change G (torusThickMap θ'.1 φ'.1 v'.1) = P_fun (G z) at hEq
      rw [hP_on_B z hzB] at hEq
      have hTz_eq : T z = torusThickMap θ'.1 φ'.1 v'.1 :=
        hFull_inj (hB_sub_N hTp.2.2) hz'_N hEq.symm
      rcases hzB with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv1, hv2⟩, rfl⟩
      have hu := hunpack_mkT θ φ v hv2
      have hu' := hunpack_mkT θ' φ' v'.1 (by linarith)
      have hvpos : 0 < ‖v‖ := by linarith
      have hTn : ‖(rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v‖ = rNew (torusThickMap θ.1 φ.1 v) := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by rw [hu.2.1] at hTp; linarith) hvpos.le),
          div_mul_cancel₀ _ hvpos.ne']
      have huT := hunpack_mkT θ φ ((rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v) (by rw [hTn]; exact hTp.2.1)
      have hT_simp : T (torusThickMap θ.1 φ.1 v) =
          torusThickMap θ.1 φ.1 ((rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v) := by
        dsimp only [T]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
      rw [hT_simp] at hTz_eq
      have hθ_eq : θ = θ' := Subtype.ext (by rw [← huT.2.2.1, hTz_eq, hu'.2.2.1])
      have hφ_eq : φ = φ' := Subtype.ext (by rw [← huT.2.2.2, hTz_eq, hu'.2.2.2])
      have hv_eq : (rNew (torusThickMap θ.1 φ.1 v) / ‖v‖) • v = v'.1 := by
        rw [← huT.2.1, hTz_eq, hu'.2.1]
      subst hθ_eq; subst hφ_eq
      have hnv' : ‖v'.1‖ = rNew (torusThickMap θ.1 φ.1 v) := by rw [← hv_eq, hTn]
      have hnv_le1 : ‖v‖ ≤ 1 := by
        have := hTp.1; rw [hu.2.1] at this; linarith
      let v_d : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hnv_le1⟩
      have hq_ge : 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        by_contra hlt; push Not at hlt
        exact hx θ φ v_d (Or.inl hlt) hq' rfl
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hx θ φ v_d (Or.inr hlt) hq' rfl
      have hQeq : r2bTorusQ (torusThickMap θ.1 φ.1 v) = ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        unfold r2bTorusQ; rw [hu.2.2.1, hu.2.2.2]
      have hχQ1 : χ_Q (torusThickMap θ.1 φ.1 v) = 1 := by
        dsimp only [χ_Q]; rw [hQeq]
        exact r2bUnitClamp_eq_one ((le_div_iff₀ (by positivity)).mpr (by linarith))
      have hχv1 : χ_v ‖v‖ = 1 := by
        have hc1 : r2bUnitClamp ((‖v‖ - r_lo / 2) / (r_lo / 2)) = 1 :=
          r2bUnitClamp_eq_one ((le_div_iff₀ (by positivity)).mpr (by linarith))
        have hc2 : r2bUnitClamp ((1 + 2 * ε - ‖v‖) / ε) = 1 :=
          r2bUnitClamp_eq_one ((le_div_iff₀ hε0).mpr (by linarith))
        dsimp only [χ_v]; rw [hc1, hc2, min_self]
      have hrn : rNew (torusThickMap θ.1 φ.1 v) = 1 + ε := by
        dsimp only [rNew]; rw [hu.2.1, hχQ1, hχv1, mul_one, one_mul, max_eq_right (by linarith)]; ring
      linarith
    · have hPx : P_fun x = x := by dsimp only [P_fun]; rw [dite_eq_right hxB]
      change G (torusThickMap θ'.1 φ'.1 v'.1) = P_fun x at hEq
      rw [hPx] at hEq
      by_cases hq_lt : ‖θ'.1 - torusBaseE0‖ ^ 2 + ‖φ'.1 - torusBaseE0‖ ^ 2 < 1 / 16 + η_Q
      · exact hx θ' φ' v' (Or.inl hq_lt) hq' hEq.symm
      · by_cases hv_lt : ‖v'.1‖ < r_lo
        · exact hx θ' φ' v' (Or.inr hv_lt) hq' hEq.symm
        · push Not at hq_lt hv_lt
          exact hxB ⟨torusThickMap θ'.1 φ'.1 v'.1,
            ⟨((θ', φ'), v'.1), ⟨by show 1 / 16 + η_Q / 2 ≤ _; linarith, by linarith, by linarith⟩, rfl⟩, hEq⟩

end SingleChartRadialPushOut

#print axioms r2b_replace_multi_discs_on_lens
#print axioms r2b_transverse_hit_to_meridian_circle
#print axioms r2b_transverse_hit_meridian_cap_glue
#print axioms r2bTorusLocalMap_bij_fderiv_zero
#print axioms r2b_open_image_of_local_diffeo
#print axioms r2b_chart_radial_pushout_box
#print axioms r2b_torus_radial_pushout_box

end Poincare4DModern.Core

