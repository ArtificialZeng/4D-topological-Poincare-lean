import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B1A_CollarPullbackAndStagePush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module S32C_07B1B: Finite-Family One-Pass Vertical-Corridor Push-Down Engine
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_07B1B_FamilyOnePassCorridor4D`)

Completes the generic finite-family one-pass simultaneous vertical-corridor push-down engine:
1. **`s32c_finite_transverse_pairs_on_compact`**:
   Proves `{p ∈ K_in | ∃ u ∈ A, f p = g u}.Finite` for ANY smooth transverse map `g` on compact `A`
   (including immersed caps `M_B k` with arbitrary double points — zero `InjOn` needed!).
2. **`s32c_stage_family_onePass_corridor_pushdown`**:
   Clears 100% of ANY finite pairwise-disjoint family `st : Fin N → SmoothModelSurfaceStage4D (b a)`
   off a `K_bB`-free continuous disc `f` on `parabLens2D` in ONE simultaneous vertical-corridor
   cut-and-cap pass (`03D1B` + `S32C_06B2.s32c_distinct_x_shift_hits_off_vertSegs` +
   `S32C_07B1A.s32c_single_stage_pushout_and_corridor_caps` +
   `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor`), certifying literal `03D2D` `c = 0` vertical
   corridor against `(K_MB, K_bB)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Finite Transverse Intersection Pairs on Compact Sets (Immersion-Friendly) -/

section FiniteTransversePairs

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 400000 in
/-- **Immersion-Friendly Finite Transverse Preimage (`s32c_finite_transverse_pairs_on_compact`)**:
If `f` is smooth on open `U_f ⊇ K_in` (compact), `g` is smooth on open `U_g ⊇ A` (compact), and
`IsManifoldTransverseAt 4 g f u p` holds at every `(p, u) ∈ K_in ×ˢ A`, then
`{p ∈ K_in | ∃ u ∈ A, f p = g u}` is finite (even when `g` has arbitrary self-intersections!). -/
theorem s32c_finite_transverse_pairs_on_compact
    {f : Euc 2 → M} {U_f K_in : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hKin_cpt : IsCompact K_in) (hKin_sub : K_in ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {g : Euc 2 → M} {U_g A : Set (Euc 2)}
    (hUg_open : IsOpen U_g) (hA_cpt : IsCompact A) (hA_sub : A ⊆ U_g)
    (hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U_g)
    (htr : ∀ p ∈ K_in, ∀ u ∈ A, IsManifoldTransverseAt 4 g f u p) :
    {p ∈ K_in | ∃ u ∈ A, f p = g u}.Finite := by
  classical
  let S_pair : Set (Euc 2 × Euc 2) := {q | q.1 ∈ K_in ∧ q.2 ∈ A ∧ f q.1 = g q.2}
  have hSub_eq : {p ∈ K_in | ∃ u ∈ A, f p = g u} = Prod.fst '' S_pair := by
    ext p; simp only [S_pair, mem_ofPred_eq, mem_image, Prod.exists]
    exact ⟨fun ⟨hp, u, hu, hEq⟩ => ⟨p, u, ⟨hp, hu, hEq⟩, rfl⟩,
      fun ⟨p', u, ⟨hp', hu, hEq⟩, hpe⟩ => hpe ▸ ⟨hp', u, hu, hEq⟩⟩
  rw [hSub_eq]
  apply Set.Finite.image
  -- Prove `S_pair` is compact:
  have hSpair_cl : IsClosed S_pair := by
    have hKprod_cl : IsClosed (K_in ×ˢ A) := hKin_cpt.isClosed.prod hA_cpt.isClosed
    have hfg_cont : ContinuousOn (fun q : Euc 2 × Euc 2 => (f q.1, g q.2)) (K_in ×ˢ A) :=
      (hf_cd.continuousOn.mono hKin_sub).comp continuous_fst.continuousOn (fun _ h => (by exact h.1)) |>.prodMk
        ((hg_cd.continuousOn.mono hA_sub).comp continuous_snd.continuousOn (fun _ h => (by exact h.2)))
    have hEq : S_pair = (K_in ×ˢ A) ∩ (fun q : Euc 2 × Euc 2 => (f q.1, g q.2)) ⁻¹' Set.diagonal M := by
      ext ⟨p, u⟩; simp only [S_pair, mem_inter_iff, mem_prod, mem_preimage, Set.mem_diagonal_iff, mem_ofPred_eq, and_assoc]
    rw [hEq]
    exact hfg_cont.preimage_isClosed_of_isClosed hKprod_cl isClosed_diagonal
  have hSpair_cpt : IsCompact S_pair := (hKin_cpt.prod hA_cpt).of_isClosed_subset hSpair_cl fun _ h => ⟨h.1, h.2.1⟩
  -- Prove every `(p, u) ∈ S_pair` is isolated via `ContDiffAt.toOpenPartialHomeomorph` on `Φ(p', u') = e(g u') - e(f p')`:
  refine s32c_finite_of_compact_isolated hSpair_cpt ?_
  rintro ⟨p, u⟩ ⟨hpK, huA, hEq⟩
  set e := chartAt Euc4 (g u)
  have hgu_src : g u ∈ e.source := mem_chart_source Euc4 (g u)
  have hfp_src : f p ∈ e.source := hEq.symm ▸ hgu_src
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u))
  have hef_cd : ContDiffAt ℝ ∞ (e ∘ f) p := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hfp_src)).comp p (hf_cd.contMDiffAt (hUf_open.mem_nhds (hKin_sub hpK))))
  have heg_cd : ContDiffAt ℝ ∞ (e ∘ g) u := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hgu_src)).comp u (hg_cd.contMDiffAt (hUg_open.mem_nhds (hA_sub huA))))
  let Φ : Euc 2 × Euc 2 → Euc4 := fun q => e (g q.2) - e (f q.1)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (p, u) :=
    (heg_cd.comp (p, u) contDiffAt_snd).sub (hef_cd.comp (p, u) contDiffAt_fst)
  let Df : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ f) p
  let Dg : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ g) u
  let DΦ : Euc 2 × Euc 2 →L[ℝ] Euc4 := Dg.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)) -
    Df.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))
  have h1 : HasFDerivAt ((e ∘ g) ∘ Prod.snd)
      (Dg.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (p, u) :=
    HasFDerivAt.comp (p, u) (heg_cd.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc 2) (F := Euc 2))
  have h2 : HasFDerivAt ((e ∘ f) ∘ Prod.fst)
      (Df.comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (p, u) :=
    HasFDerivAt.comp (p, u) (hef_cd.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc 2) (F := Euc 2))
  have hΦ_fd : HasFDerivAt Φ DΦ (p, u) := h1.sub h2
  have hDΦ_surj : Function.Surjective DΦ := by
    have hspan : LinearMap.range Dg.toLinearMap ⊔ LinearMap.range Df.toLinearMap = ⊤ := htr p hpK u huA hEq.symm
    intro w
    have hw : w ∈ LinearMap.range Dg.toLinearMap ⊔ LinearMap.range Df.toLinearMap := by rw [hspan]; trivial
    rcases Submodule.mem_sup.mp hw with ⟨y₁, ⟨v₂, hv₂⟩, y₂, ⟨v₁, hv₁⟩, hyw⟩
    refine ⟨(-v₁, v₂), ?_⟩
    change Dg v₂ - Df (-v₁) = w
    rw [map_neg, sub_neg_eq_add, show Dg v₂ = y₁ from hv₂, show Df v₁ = y₂ from hv₁, hyw]
  have hfin : Module.finrank ℝ (Euc 2 × Euc 2) = Module.finrank ℝ Euc4 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hDΦ_bij : Function.Bijective DΦ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hDΦ_surj, hDΦ_surj⟩
  let L_Φ : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective DΦ.toLinearMap hDΦ_bij).toContinuousLinearEquiv
  have hLΦ_fd : HasFDerivAt Φ (L_Φ : (Euc 2 × Euc 2) →L[ℝ] Euc4) (p, u) := hΦ_fd
  let ph := hΦ_cd.toOpenPartialHomeomorph Φ hLΦ_fd (by simp)
  have hpu_ph : (p, u) ∈ ph.source := hΦ_cd.mem_toOpenPartialHomeomorph_source hLΦ_fd (by simp)
  obtain ⟨r_ph, hrph0, hrph_sub⟩ := Metric.isOpen_iff.mp ph.open_source (p, u) hpu_ph
  refine ⟨r_ph, hrph0, fun q ⟨hqB, _, _, hfq⟩ => ?_⟩
  have hq_ph : q ∈ ph.source := hrph_sub hqB
  have hΦ_eq : Φ q = Φ (p, u) := by dsimp only [Φ]; rw [hfq, hEq, sub_self, sub_self]
  exact Set.mem_singleton_iff.mpr (ph.injOn hq_ph hpu_ph
    (by simpa [ph, ContDiffAt.toOpenPartialHomeomorph_coe] using hΦ_eq))

end FiniteTransversePairs

/-! ## Section 2: Master Finite-Family One-Pass Vertical-Corridor Push-Down Engine -/

section FamilyOnePassEngine

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: reparameterizing `f` on the right by a global `SmoothEucDiffeo 2` preserves `IsManifoldTransverseAt 4`. -/
private lemma s32c_transv_comp_diffeo_right
    {g f : Euc 2 → M} {U_f : Set (Euc 2)} (hUf_open : IsOpen U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (φ : SmoothEucDiffeo 2) {u q : Euc 2} (hq_mem : φ.toEquiv.symm q ∈ U_f)
    (htr : IsManifoldTransverseAt 4 g f u (φ.toEquiv.symm q)) :
    IsManifoldTransverseAt 4 g (f ∘ φ.toEquiv.symm) u q := by
  intro hEq
  have htr' := htr hEq
  set e := chartAt Euc4 (g u)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u))
  have hf_src : f (φ.toEquiv.symm q) ∈ e.source := by
    have hEq' : g u = f (φ.toEquiv.symm q) := hEq
    rw [← hEq']; exact mem_chart_source Euc4 (g u)
  have hef_diff : DifferentiableAt ℝ (e ∘ f) (φ.toEquiv.symm q) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hf_src)).comp _
        (hf_cd.contMDiffAt (hUf_open.mem_nhds hq_mem)))).differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ φ.toEquiv.symm q := φ.contDiff_invFun.contDiffAt.differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ φ.toEquiv (φ.toEquiv.symm q) := φ.contDiff_toFun.contDiffAt.differentiableAt (by simp)
  have hcomp_fd : fderiv ℝ (e ∘ (f ∘ φ.toEquiv.symm)) q =
      (fderiv ℝ (e ∘ f) (φ.toEquiv.symm q)).comp (fderiv ℝ φ.toEquiv.symm q) :=
    fderiv_comp q hef_diff hψ_diff
  have hψ_surj : Function.Surjective (fderiv ℝ φ.toEquiv.symm q) := by
    have hev : (φ.toEquiv.symm ∘ φ.toEquiv) =ᶠ[𝓝 (φ.toEquiv.symm q)] id :=
      Filter.Eventually.of_forall fun z => φ.toEquiv.symm_apply_apply z
    have hcomp_id : (fderiv ℝ φ.toEquiv.symm q).comp (fderiv ℝ φ.toEquiv (φ.toEquiv.symm q)) =
        ContinuousLinearMap.id ℝ (Euc 2) := by
      have hψ' : DifferentiableAt ℝ φ.toEquiv.symm (φ.toEquiv (φ.toEquiv.symm q)) := by
        rwa [φ.toEquiv.apply_symm_apply]
      have hcomp_eq := fderiv_comp (φ.toEquiv.symm q) hψ' hφ_diff
      rw [φ.toEquiv.apply_symm_apply] at hcomp_eq
      rw [← hcomp_eq, hev.fderiv_eq, fderiv_id]
    intro v
    refine ⟨fderiv ℝ φ.toEquiv (φ.toEquiv.symm q) v, ?_⟩
    have := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T v) hcomp_id
    simpa [ContinuousLinearMap.comp_apply] using this
  have hrng : LinearMap.range (fderiv ℝ (e ∘ (f ∘ φ.toEquiv.symm)) q).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ f) (φ.toEquiv.symm q)).toLinearMap := by
    rw [hcomp_fd]; ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨fderiv ℝ φ.toEquiv.symm q x, hx⟩, fun ⟨x, hx⟩ =>
      let ⟨z, hz⟩ := hψ_surj x; ⟨z, by rw [hz, hx]⟩⟩
  change LinearMap.range (fderiv ℝ (e ∘ g) u).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ (f ∘ φ.toEquiv.symm)) q).toLinearMap = ⊤
  rw [hrng]; exact htr'

set_option maxHeartbeats 2000000 in
/-- **Master Finite-Family One-Pass Vertical-Corridor Push-Down Engine
(`s32c_stage_family_onePass_corridor_pushdown`)**:
Clears 100% of ANY finite pairwise-disjoint family `st : Fin N → SmoothModelSurfaceStage4D (b a)`
from a `K_bB`-free continuous disc `f` on `parabLens2D` in ONE simultaneous vertical-corridor
cut-and-cap pass, preserving `K_keep`, boundary `Φ_col`, the strict `(c, L)`-shell, and certifying
literal `03D2D` `c = 0` vertical corridor against `(K_MB, K_bB)`! -/
theorem s32c_stage_family_onePass_corridor_pushdown
    (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {ρ_c ρ_MB : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hρMB0 : 0 < ρ_MB) (hρMB_le : ρ_MB ≤ ρ_c)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {K_keep K_bB K_MB : Set M}
    (hKkeep_cl : IsClosed K_keep) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hCol_iso_MB : ∀ z ∈ Metric.thickening ρ_MB parabLensBdry4D, Φ_col z ∈ K_MB →
      ∃ s : ℝ, z 1 = s ∧ z 2 = s ^ 2 - 1)
    (hCol_clear_MB : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_MB parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_MB)
    (hOuter_clear_MB : ∀ (W : FramedWhitneyDiscOnCollar4D r η_r2W (K_keep ∪ K_bB) ρ_MB Φ_col) (p : Euc 2),
      p ∈ parabLensInt2D →
      p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
      collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
        Metric.thickening ρ_MB parabLensBdry4D →
      W.wCore p ∉ K_MB)
    {N_B : ℕ} {B_dom : Fin N_B → Set (Euc 2)} {B_map : Fin N_B → Euc 2 → M}
    (hB_open : ∀ k, IsOpen (B_dom k))
    (hB_sub : ∀ k, ClosedD2 ⊆ B_dom k)
    (hB_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_map k) (B_dom k))
    (hB_cover : ∀ y ∈ K_MB, dist (r p₀) (r y) < c * η_r2W (r p₀) →
      ∃ k : Fin N_B, ∃ u ∈ ClosedD2, y = B_map k u)
    {N : ℕ} {K' : Set M} {b : Fin N → FramedDiskBoundary M K'}
    (st : ∀ a : Fin N, SmoothModelSurfaceStage4D (b a))
    (hSt_pw : Pairwise fun a₁ a₂ : Fin N =>
      Disjoint (st a₁).toThickened.thickening (st a₂).toThickened.thickening)
    (hSt_shell : ∀ a : Fin N, ∀ y ∈ (st a).toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hSt_disj_MB : ∀ a : Fin N, Disjoint (st a).toThickened.thickening K_MB)
    (hBdry_sub_keep : ∀ a : Fin N, Set.range (b a).map ⊆ K_keep)
    (hOpen_disj : ∀ a : Fin N, Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) (K_keep ∪ K_bB))
    (hΦ_disj_keep : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_keep ∪ K_bB))
    (hΦ_disj_st : ∀ a : Fin N, Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (st a).toThickened.thickening)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_keep ∪ K_bB))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBaseCor : ∀ a : Fin N, ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖u₀ - punctureCenter (st a).toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) (K_keep ∪ ⋃ a' : Fin N, (st a').toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hTorCor : ∀ a : Fin N, ∀ (j₂ : Fin (st a).toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) =
            (st a).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) (K_keep ∪ ⋃ a' : Fin N, (st a').toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀)) ∧
      Disjoint (f_core '' parabLens2D) (K_keep ∪ ⋃ a : Fin N, (st a).toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist hr) continuous_const
  let K_bad_cap : Set M := K_keep ∪ ⋃ a : Fin N, (st a).toThickened.thickening
  have hSt_cpt : ∀ a : Fin N, IsCompact (st a).toThickened.thickening := fun a => by
    rw [(st a).thickening_eq]
    have hAfull_cpt : IsCompact {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} := by
      refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset ?_ fun _ h => mem_closedBall_zero_iff.mpr h.1
      have hEq : {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} =
          {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ j₂ : Fin (st a).toThickened.genus,
            {u : Euc 2 | punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} := by
        ext; simp
      rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hPB_eq : handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos =
        euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} ×ˢ ClosedD2) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩; exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    have hbase_cpt : IsCompact ((st a).baseMap '' (handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos)) := by
      rw [hPB_eq]
      exact ((hAfull_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        ((st a).contMDiffOn_baseMap.continuousOn.mono (hPB_eq ▸ (st a).base_subset_dom))
    refine hbase_cpt.union ?_
    exact isCompact_iUnion fun j₂ => v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((st a).contMDiffOn_torusMap j₂).continuousOn.mono ((st a).torus_subset_dom j₂))
  have hf_cpt : IsCompact (f '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
  -- Step A: For each `a : Fin N`, extract rim margin `η_rim a ∈ (0, 1/4]` and guard gap `δ_g a > 0`:
  have hRim_each : ∀ a : Fin N, ∃ η_r δ_g : ℝ, 0 < η_r ∧ η_r ≤ 1 / 4 ∧ 0 < δ_g ∧
      ∀ x ∈ f '' parabLens2D,
        ∀ y ∈ (st a).baseMap '' (euc2ProdToEuc4 '' ({u : Euc 2 | 1 - η_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2)),
          δ_g ≤ dist x y := fun a => by
    let S_bdy : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2)
    have hSbdy_cpt : IsCompact S_bdy :=
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hSbdy_sub : S_bdy ⊆ (st a).baseOpenDom ∩ (st a).baseMap ⁻¹' (f '' parabLens2D)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let q : attachingRegion := ⟨(⟨u, Metric.sphere_subset_closedBall hu⟩, ⟨v, hv⟩), hu⟩
      have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase (st a).genus_pos (p := q.1)
        (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)
      refine ⟨(st a).base_subset_dom ⟨q.1, hq_pb, rfl⟩, fun hm => ?_⟩
      exact Set.disjoint_left.mp hf_disj hm (Or.inl (hBdry_sub_keep a ⟨q, ((st a).agrees_b q).symm⟩))
    obtain ⟨r_rim, hrrim0, hrrim_sub⟩ := hSbdy_cpt.exists_thickening_subset_open
      ((st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage (st a).isOpen_baseOpenDom hf_cpt.isClosed.isOpen_compl)
      hSbdy_sub
    let η_r : ℝ := min (1 / 4 : ℝ) (r_rim / 2)
    have hηr0 : 0 < η_r := lt_min (by norm_num) (half_pos hrrim0)
    have hηr_le : η_r ≤ 1 / 4 := min_le_left _ _
    let B_g : Set (Euc 2) := {u : Euc 2 | 1 - η_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    have hBg_cpt : IsCompact B_g :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ h => mem_closedBall_zero_iff.mpr h.2
    have hBg_disj : Disjoint (f '' parabLens2D) ((st a).baseMap '' (euc2ProdToEuc4 '' (B_g ×ˢ ClosedD2))) := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hu_pos : 0 < ‖u‖ := by linarith [hu.1, hηr_le]
      let u1 : Euc 2 := ‖u‖⁻¹ • u
      have hu1_s : u1 ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u1, v)) < r_rim := by
        have heq : u - u1 = (‖u‖ - 1) • u1 := by
          dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
        have hnu : dist u u1 = 1 - ‖u‖ := by
          rw [dist_eq_norm, heq, norm_smul, mem_sphere_zero_iff_norm.mp hu1_s, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [hu.2])]; ring
        have hd_eq : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u1, v)) = dist u u1 := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u1, v) = euc2ProdToEuc4 (u - u1, 0) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [hsub]
          have hsq : ‖euc2ProdToEuc4 (u - u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u1, 0)), norm_nonneg (u - u1)]
        rw [hd_eq, hnu]; linarith [hu.1, min_le_right (1 / 4 : ℝ) (r_rim / 2)]
      exact (hrrim_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u1, v), ⟨hu1_s, hv⟩, rfl⟩, hdist⟩)).2 hy
    have hKg_cpt : IsCompact ((st a).baseMap '' (euc2ProdToEuc4 '' (B_g ×ˢ ClosedD2))) :=
      ((hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        ((st a).contMDiffOn_baseMap.continuousOn.mono fun _ ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩ => by
          rw [← hEq]; refine (st a).base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.2⟩, ⟨v, hv⟩), fun j₂ => ?_, rfl⟩
          by_contra hlt; push Not at hlt; linarith [punctureBall_norm_lt_quarter (st a).genus_pos j₂ hlt.le, hu.1, hηr_le])
    obtain ⟨δ_g, hδg0, hδg⟩ := bdyV2_exists_pos_dist_compact_closed hf_cpt hKg_cpt.isClosed hBg_disj
    exact ⟨η_r, δ_g, hηr0, hηr_le, hδg0, hδg⟩
  choose η_rim δ_g hηr0 hηr_le hδg0 hδg using hRim_each
  let δ_C0 : ℝ :=
    if h : (Finset.univ : Finset (Fin N)).Nonempty then
      (Finset.univ.image fun a => δ_g a / 2).min' (h.image _)
    else 1
  have hδC0 : 0 < δ_C0 := by
    dsimp only [δ_C0]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨a, _, rfl⟩; exact half_pos (hδg0 a)
    · exact zero_lt_one
  have hδC0_le : ∀ a : Fin N, δ_C0 ≤ δ_g a / 2 := fun a => by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨a, Finset.mem_univ a⟩
    dsimp only [δ_C0]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  -- Build smooth global finite disc covers for:
  -- (1) every stage `a : Fin N` trimmed base `A a`,
  -- (2) every stage `a : Fin N` and torus `j₂ : Fin (st a).toThickened.genus`,
  -- (3) every `M_B` cap `k : Fin N_B` on `ClosedD2`!
  let A_set (a : Fin N) : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2 ∧
      ∀ j₂ : Fin (st a).toThickened.genus, punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
  have hBaseCov_ex : ∀ a : Fin N, ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
      (∀ b_i, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b_i)) ∧
      (∀ (h : Euc 2 → M) (p : Euc 2),
        (∀ b_i : Fin B, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 h (surf b_i) p u) →
        ∀ x ∈ A_set a, IsManifoldTransverseAt 4 (fun w => (st a).baseMap (euc2ProdToEuc4 (w, 0))) h x p) := fun a => by
    let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' (st a).baseOpenDom
    have hUg_open : IsOpen U_g :=
      (st a).isOpen_baseOpenDom.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have hA_cpt : IsCompact (A_set a) := by
      refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset ?_ fun _ h => mem_closedBall_zero_iff.mpr (by linarith [h.1, hηr0 a])
      have hEq : A_set a = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2} ∩
          ⋂ j₂ : Fin (st a).toThickened.genus,
            {u : Euc 2 | punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} := by
        ext; simp [A_set]
      rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact r2b_chart_local_transv_cover hUg_open hA_cpt
      (fun u hu => (st a).base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, hηr0 a])⟩, ⟨0, by simp⟩), hu.2, rfl⟩)
      ((st a).contMDiffOn_baseMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn fun _ hu => hu)
  choose B_base surf_base hsb_cd hsb_tr using hBaseCov_ex
  have hTorCov_ex : ∀ p : (Σ a : Fin N, Fin (st a).toThickened.genus), ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
      (∀ b_i, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b_i)) ∧
      (∀ (h : Euc 2 → M) (q : Euc 2),
        (∀ b_i : Fin B, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 h (surf b_i) q u) →
        ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
          IsManifoldTransverseAt 4
            (fun u : Euc 2 => (st p.1).torusMap p.2 (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) h 0 q) := fun p => by
    have hT2D_cpt : IsCompact torusPunctured2D := isCompact_univ.of_isClosed_subset
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)))
      (Set.subset_univ _)
    exact r2b_torus_local_transv_cover ((st p.1).isOpen_torusOpenDom p.2) ((st p.1).contMDiffOn_torusMap p.2) hT2D_cpt
      (fun q hq => (st p.1).torus_subset_dom p.2 ⟨(q, ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩)
  choose B_tor surf_tor hst_cd hst_tr using hTorCov_ex
  have hMBCov_ex : ∀ k : Fin N_B, ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
      (∀ b_i, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b_i)) ∧
      (∀ (h : Euc 2 → M) (q : Euc 2),
        (∀ b_i : Fin B, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 h (surf b_i) q u) →
        ∀ x ∈ ClosedD2, IsManifoldTransverseAt 4 (B_map k) h x q) := fun k =>
    r2b_chart_local_transv_cover (hB_open k) (isCompact_closedBall (0 : Euc 2) 1) (hB_sub k) (hB_cd k)
  choose B_mb surf_mb hsmb_cd hsmb_tr using hMBCov_ex
  -- Flatten all surfaces into ONE `Fin B_tot`, and all 1D seam circles into ONE `Fin C_tot`:
  let SurfIdx := (Σ a : Fin N, Fin (B_base a)) ⊕
    (Σ p : (Σ a : Fin N, Fin (st a).toThickened.genus), Fin (B_tor p)) ⊕
    (Σ k : Fin N_B, Fin (B_mb k))
  let eSurf := Fintype.equivFin SurfIdx
  let surf_all : Fin (Fintype.card SurfIdx) → Euc 2 → M := fun idx =>
    match eSurf.symm idx with
    | Sum.inl ⟨a, b_i⟩ => surf_base a b_i
    | Sum.inr (Sum.inl ⟨p, b_i⟩) => surf_tor p b_i
    | Sum.inr (Sum.inr ⟨k, b_i⟩) => surf_mb k b_i
  have hsurfall_cd : ∀ idx, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_all idx) := fun idx => by
    dsimp only [surf_all]; cases eSurf.symm idx with
    | inl p => exact hsb_cd p.1 p.2
    | inr q => cases q with
      | inl p => exact hst_cd p.1 p.2
      | inr p => exact hsmb_cd p.1 p.2
  let SeamIdx := Σ a : Fin N, Fin (st a).toThickened.genus
  let eSeam := Fintype.equivFin SeamIdx
  let seamCur : Fin (Fintype.card SeamIdx) → Euc 1 → M := fun idx s =>
    let p := eSeam.symm idx
    (st p.1).baseMap (euc2ProdToEuc4
      (punctureCenter (st p.1).toThickened.genus p.2 +
        punctureRadius (st p.1).toThickened.genus • (r2bUnitCircle (s 0)).1, 0))
  have hseam_cd : ∀ idx, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (seamCur idx) := fun idx =>
    (bdyV2_stage_seam_curve_smooth (st (eSeam.symm idx).1) (eSeam.symm idx).2).1
  -- Step B: ONE single call to `v6attack_resmooth_tubed_whitney_band_margin_shell_c0` at `ρ_MB`!
  let Q_all : Set M := (⋃ a : Fin N, (st a).toThickened.thickening) ∪ K_MB
  have hQall_cl : IsClosed Q_all :=
    (isClosed_iUnion_of_finite fun a => (hSt_cpt a).isClosed).union hKMB_cl
  have hth_sub_rc : Metric.thickening ρ_MB parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono hρMB_le _
  obtain ⟨W, τ, hW_shell, hτ1, hτ2, _, _, hW_tr, _, hW_cur, hW_bandQ, hW_outer_th, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip
      (hKkeep_cl.union hKbB_cl) hρMB0 (hρMB_le.trans_lt hρc1)
      (hΦ_sm.mono hth_sub_rc) (hΦ_inj.mono hth_sub_rc) (fun z hz => hΦ_bij z (hth_sub_rc hz))
      (hΦ_disj_keep.mono_left (Set.image_mono hth_sub_rc))
      (fun y hy => hΦ_shell y (Set.image_mono hth_sub_rc hy))
      hf_cont hf_bdry hf_disj hf_shell hδC0 hQall_cl
      (fun p hpInt hth hQ => by
        rcases hQ with hSt | hMB
        · rcases Set.mem_iUnion.mp hSt with ⟨a, ha⟩
          exact Set.disjoint_left.mp (hΦ_disj_st a) ⟨_, hth_sub_rc hth, rfl⟩ ha
        · exact hCol_clear_MB p hpInt hth hMB)
      hsurfall_cd Set.finite_empty
      (K_c := fun _ => Metric.closedBall (0 : Euc 1) Real.pi) (curve := seamCur)
      (fun _ => isCompact_closedBall _ _) hseam_cd
  obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
  let U_f : Set (Euc 2) := (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ⁻¹' Metric.thickening W.r_W parabLens4D
  have hW_bdry : ∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
    fun p hp => r2b_wCore_bdry_eq W hp
  have hW_disj : Disjoint (W.wCore '' parabLens2D) (K_keep ∪ K_bB) :=
    Set.disjoint_left.mpr fun _ ⟨p, hp, hpe⟩ hK =>
      Set.disjoint_left.mp W.disj_K ⟨_, hLens_Uf hp, hpe⟩ hK
  have hW_in_sh : ∀ p ∈ parabLens2D, W.wCore p ∈ U_sh :=
    fun p hp => hW_shell (W.wCore p) ⟨_, hLens_Uf hp, rfl⟩
  -- Every `p ∈ parabLensInt2D` with `W.wCore p ∈ Q_all` lies in `K_in := lensInnerMap W.ε '' closedBall 0 τ`!
  let K_in : Set (Euc 2) := lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
  have hQ_in_Kin : ∀ p ∈ parabLensInt2D, W.wCore p ∈ Q_all → p ∈ K_in := by
    intro p hpInt hQ
    have hpL : p ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hpInt
    by_contra hnot
    by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
    · exact hW_bandQ p hball hnot hQ
    · rcases hQ with hSt | hMB
      · rcases Set.mem_iUnion.mp hSt with ⟨a, ha⟩
        have hce : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
          W.core_outer_eq_collarTwist p hpL hball
        rw [hce] at ha
        exact Set.disjoint_left.mp (hΦ_disj_st a) ⟨_, hth_sub_rc (hW_outer_th p hpL hball), rfl⟩ ha
      · exact hOuter_clear_MB W p hpInt hball (hW_outer_th p hpL hball) hMB
  -- `W.wCore` misses every `B_guard a ×ˢ ClosedD2` and every 1D seam core circle:
  have hW_miss_guard : ∀ a : Fin N, Disjoint (W.wCore '' parabLens2D)
      ((st a).baseMap '' (euc2ProdToEuc4 '' ({u : Euc 2 | 1 - η_rim a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2))) := fun a => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpL, rfl⟩ hy
    have h1 := hW_c0 p hpL
    have h2 := hδg a (f p) ⟨p, hpL, rfl⟩ (W.wCore p) hy
    rw [dist_comm] at h1; linarith [hδC0_le a, hδg0 a]
  have hW_bdry_miss_st : ∀ a : Fin N, Disjoint (W.wCore '' parabLensBdry2D) (st a).toThickened.thickening := fun a => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ hy
    rw [hW_bdry p hpB] at hy
    exact Set.disjoint_left.mp (hΦ_disj_st a)
      ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨rfl, rfl, hpB.1, hpB.2⟩, rfl⟩ hy
  have hW_miss_seam : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus) (p u : Euc 2),
      p ∈ parabLens2D →
      ‖u - punctureCenter (st a).toThickened.genus j₂‖ = punctureRadius (st a).toThickened.genus →
      W.wCore p ≠ (st a).baseMap (euc2ProdToEuc4 (u, 0)) := by
    intro a j₂ p u hpL hu hEq
    obtain ⟨_, hmem_st, hsurj⟩ := bdyV2_stage_seam_curve_smooth (st a) j₂
    obtain ⟨s, hs_cb, hs_eq⟩ := hsurj u hu
    have hmem_Q : W.wCore p ∈ Q_all := Or.inl (Set.mem_iUnion.mpr ⟨a, hEq ▸ hs_eq ▸ (hmem_st s).1⟩)
    have hpInt : p ∈ parabLensInt2D := by
      by_cases hbd : p ∈ parabLensBdry2D
      · exfalso; exact Set.disjoint_left.mp (hW_bdry_miss_st a) ⟨p, hbd, rfl⟩ (hEq ▸ hs_eq ▸ (hmem_st s).1)
      · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
        · intro habs
          have hsq1 : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2, hsq1])⟩
        · intro hlo; exact hbd ⟨hpL.1, Or.inl hlo.symm⟩
        · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
    let idx := eSeam ⟨a, j₂⟩
    have hidx : eSeam.symm idx = ⟨a, j₂⟩ := eSeam.symm_apply_apply _
    have hcur_eq : seamCur idx s = (st a).baseMap (euc2ProdToEuc4 (u, 0)) := by
      dsimp only [seamCur]; rw [hidx]; exact hs_eq.symm
    exact hW_cur idx p (hQ_in_Kin p hpInt hmem_Q) s hs_cb (hEq.trans hcur_eq.symm)
  -- `K_in` is compact and `⊆ parabLensInt2D`:
  have hKin_cpt : IsCompact K_in := by
    have hτ_le1 : τ ≤ 1 := by linarith [hτ2, sq_nonneg W.ε]
    refine (isCompact_closedBall (0 : Euc 2) τ).image_of_continuousOn
      ((lensInnerMap_contDiffOn W.hε_pos).continuousOn.mono fun u hu => ?_)
    have h1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu).trans hτ_le1
    have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans h1
    have hu0sq : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
    have hε2 : 0 < W.ε ^ 2 := sq_pos_of_pos W.hε_pos
    change u 0 ^ 2 < 1 + W.ε ^ 2; linarith
  have hKin_sub_int : K_in ⊆ parabLensInt2D := by
    rintro _ ⟨q, hq, rfl⟩
    have hτ_le1 : τ ≤ 1 := by linarith [hτ2, sq_nonneg W.ε]
    have hq_le : ‖q‖ ≤ 1 := (mem_closedBall_zero_iff.mp hq).trans hτ_le1
    have hε4 : W.ε < 1 / 4 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
    exact lensInnerMap_mem_intLens W.hε_pos hε4 (mem_closedBall_zero_iff.mpr hq_le)
  -- Prove `P_MB := {p ∈ parabLensInt2D | W.wCore p ∈ K_MB}` is FINITE via `s32c_finite_transverse_pairs_on_compact`!
  let P_MB : Set (Euc 2) := {p ∈ parabLensInt2D | W.wCore p ∈ K_MB}
  have hPMB_fin : P_MB.Finite := by
    have hSub : P_MB ⊆ ⋃ k : Fin N_B, {p ∈ K_in | ∃ u ∈ ClosedD2, W.wCore p = B_map k u} := by
      intro p ⟨hpInt, hpMB⟩
      have hpKin : p ∈ K_in := hQ_in_Kin p hpInt (Or.inr hpMB)
      obtain ⟨k, u, hu, hEq⟩ := hB_cover (W.wCore p) hpMB (hW_in_sh p (parabLensInt2D_subset_parabLens2D hpInt))
      exact Set.mem_iUnion.mpr ⟨k, hpKin, u, hu, hEq⟩
    refine (Set.finite_iUnion fun k => s32c_finite_transverse_pairs_on_compact hUf_open hKin_cpt
      (hKin_sub_int.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)) hW_cd
      (hB_open k) (isCompact_closedBall (0 : Euc 2) 1) (hB_sub k) (hB_cd k)
      (fun p hpK u hu => hsmb_tr k W.wCore p (fun b_i v hv => by
        have h := hW_tr (eSurf (Sum.inr (Sum.inr ⟨k, b_i⟩))) p hpK v hv
        simpa [surf_all] using h) u hu)).subset hSub
  -- Prove `P_hit_all := ⋃ a : Fin N, P_hit_W a` is FINITE, `⊆ parabLensInt2D`, and DISJOINT from `P_MB`:
  let P_hit_W (a : Fin N) : Set (Euc 2) :=
    {p ∈ parabLens2D |
      (∃ u ∈ A_set a, W.wCore p = (st a).baseMap (euc2ProdToEuc4 (u, 0))) ∨
      (∃ (j₂ : Fin (st a).toThickened.genus) (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D ∧
        W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0))}
  have hPhitW_props : ∀ a : Fin N, P_hit_W a ⊆ parabLensInt2D ∧ (P_hit_W a).Finite ∧ Disjoint (P_hit_W a) P_MB := fun a => by
    have hMem_st : ∀ p ∈ P_hit_W a, W.wCore p ∈ (st a).toThickened.thickening := by
      rintro p ⟨_, ⟨u, hu, hEq⟩ | ⟨j₂, θ, φ, hq, hEq⟩⟩
      · rw [hEq, (st a).thickening_eq]
        exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, hηr0 a])⟩, ⟨0, by simp⟩), hu.2, rfl⟩, rfl⟩
      · rw [hEq, (st a).thickening_eq]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩)
    have hInt : P_hit_W a ⊆ parabLensInt2D := fun p hp => by
      have hpL := hp.1
      by_cases hbd : p ∈ parabLensBdry2D
      · exfalso; exact Set.disjoint_left.mp (hW_bdry_miss_st a) ⟨p, hbd, rfl⟩ (hMem_st p hp)
      · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
        · intro habs
          have hsq1 : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2, hsq1])⟩
        · intro hlo; exact hbd ⟨hpL.1, Or.inl hlo.symm⟩
        · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
    have hDisj_MB : Disjoint (P_hit_W a) P_MB := Set.disjoint_left.mpr fun p hp hmb =>
      Set.disjoint_left.mp (hSt_disj_MB a) (hMem_st p hp) hmb.2
    -- Finiteness via `s32c_finite_transverse_pairs_on_compact` on `A_set a` + each torus cover disc `surf_tor (a, j₂)`:
    have hA_cpt : IsCompact (A_set a) := by
      refine (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset ?_ fun _ h => mem_closedBall_zero_iff.mpr (by linarith [h.1, hηr0 a])
      have hEq : A_set a = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2} ∩
          ⋂ j₂ : Fin (st a).toThickened.genus,
            {u : Euc 2 | punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖} := by
        ext; simp [A_set]
      rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hBase_fin : {p ∈ K_in | ∃ u ∈ A_set a, W.wCore p = (st a).baseMap (euc2ProdToEuc4 (u, 0))}.Finite := by
      let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' (st a).baseOpenDom
      have hUg_open : IsOpen U_g :=
        (st a).isOpen_baseOpenDom.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      exact s32c_finite_transverse_pairs_on_compact hUf_open hKin_cpt
        (hKin_sub_int.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)) hW_cd
        hUg_open hA_cpt (fun u hu => (st a).base_subset_dom
          ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, hηr0 a])⟩, ⟨0, by simp⟩), hu.2, rfl⟩)
        ((st a).contMDiffOn_baseMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn fun _ hu => hu)
        (fun p hpK u hu => hsb_tr a W.wCore p (fun b_i v hv => by
          have h := hW_tr (eSurf (Sum.inl ⟨a, b_i⟩)) p hpK v hv
          simpa [surf_all] using h) u hu)
    have hTor_fin : ∀ j₂ : Fin (st a).toThickened.genus,
        {p ∈ K_in | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧
          W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0)}.Finite := fun j₂ => by
      -- Compactness + isolated points via `r2bTorusLocalMap` & `s32c_local_transverse_pullback` (just like `S32C_07B1A`)!
      have hT2D_cpt : IsCompact torusPunctured2D := isCompact_univ.of_isClosed_subset
        (isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)))
        (Set.subset_univ _)
      let S_t : Set (Euc 2) := {p ∈ K_in | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧
        W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0)}
      have hT0_cpt : IsCompact ((st a).torusMap j₂ '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 =>
          torusThickMap p.1.1.1 p.1.2.1 p.2) '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
        ((hT2D_cpt.prod isCompact_singleton).image (s32c_torusThickMap_continuous.comp
          ((((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd))).image_of_continuousOn
          (((st a).contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨⟨q, v⟩, ⟨hq, hv⟩, hEq⟩ =>
            (st a).torus_subset_dom j₂ ⟨(q, ⟨v, by have hv0 : v = 0 := mem_singleton_iff.mp hv; rw [hv0]; simp⟩), ⟨hq, trivial⟩, hEq⟩)
      have hSt_cl : IsClosed S_t := by
        have hEq : S_t = K_in ∩ W.wCore ⁻¹' ((st a).torusMap j₂ '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 =>
            torusThickMap p.1.1.1 p.1.2.1 p.2) '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
          ext p; simp only [S_t, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
          constructor
          · rintro ⟨hp, θ, φ, hq, hEq⟩; exact ⟨hp, _, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, hEq.symm⟩
          · rintro ⟨hp, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, rfl⟩, rfl⟩, hEq⟩; exact ⟨hp, θ, φ, hq, hEq.symm⟩
        rw [hEq]
        exact (hW_cd.continuousOn.mono (hKin_sub_int.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf))).preimage_isClosed_of_isClosed
          hKin_cpt.isClosed hT0_cpt.isClosed
      obtain ⟨r_inj_t, hrinjt0, _, hrinjt⟩ := r2b_injOn_open_nhds_of_compact
        ((st a).isOpen_torusOpenDom j₂) v0_isCompact_modelPuncturedTorus4D
        ((st a).torus_subset_dom j₂) ((st a).contMDiffOn_torusMap j₂) ((st a).bij_fderiv_torusMap j₂) ((st a).injOn_torus j₂)
      refine s32c_finite_of_compact_isolated (hKin_cpt.of_isClosed_subset hSt_cl fun _ h => h.1) ?_
      intro p ⟨hpK, θ, φ, hq, hfp⟩
      let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' (st a).torusOpenDom j₂
      have hUloc_open : IsOpen U_loc := ((st a).isOpen_torusOpenDom j₂).preimage (contDiff_r2bTorusLocalMap θ φ).continuous
      have h0_loc : euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc := by
        change r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)) ∈ (st a).torusOpenDom j₂
        rw [r2bTorusLocalMap_zero_left]
        exact (st a).torus_subset_dom j₂ ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩
      have hloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((st a).torusMap j₂ ∘ r2bTorusLocalMap θ φ) U_loc :=
        ((st a).contMDiffOn_torusMap j₂).comp (contDiff_r2bTorusLocalMap θ φ).contMDiff.contMDiffOn fun _ hz => hz
      have hloc_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (((st a).torusMap j₂ ∘ r2bTorusLocalMap θ φ)
          (euc2ProdToEuc4 ((0 : Euc 2), 0))) ∘ ((st a).torusMap j₂ ∘ r2bTorusLocalMap θ φ))
          (euc2ProdToEuc4 ((0 : Euc 2), 0))) := by
        have hz0_eq : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := by ext k; fin_cases k <;> rfl
        rw [hz0_eq]
        set e := chartAt Euc4 ((st a).torusMap j₂ (r2bTorusLocalMap θ φ 0))
        have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
          contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        have heG_diff : DifferentiableAt ℝ (e ∘ (st a).torusMap j₂) (r2bTorusLocalMap θ φ 0) :=
          (contMDiffAt_iff_contDiffAt.mp
            ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              (((st a).contMDiffOn_torusMap j₂).contMDiffAt (((st a).isOpen_torusOpenDom j₂).mem_nhds (hz0_eq ▸ h0_loc))))).differentiableAt (by simp)
        have hcomp : fderiv ℝ (e ∘ ((st a).torusMap j₂ ∘ r2bTorusLocalMap θ φ)) 0 =
            (fderiv ℝ (e ∘ (st a).torusMap j₂) (r2bTorusLocalMap θ φ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ φ) 0) :=
          fderiv_comp (0 : Euc4) heG_diff ((contDiff_r2bTorusLocalMap θ φ).contDiffAt.differentiableAt (by simp))
        change Function.Bijective (fderiv ℝ (e ∘ ((st a).torusMap j₂ ∘ r2bTorusLocalMap θ φ)) 0)
        rw [hcomp]
        exact ((st a).bij_fderiv_torusMap j₂ _ (hz0_eq ▸ h0_loc)).comp (r2bTorusLocalMap_bij_fderiv_zero θ φ)
      have hfp_loc : W.wCore p = ((st a).torusMap j₂ ∘ r2bTorusLocalMap θ φ) (euc2ProdToEuc4 (0, 0)) := by
        change W.wCore p = (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))
        rw [r2bTorusLocalMap_zero_left]; exact hfp
      have htr_pt : IsManifoldTransverseAt 4
          (fun w : Euc 2 => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (w, 0)))) W.wCore 0 p :=
        hst_tr ⟨a, j₂⟩ W.wCore p (fun b_i v hv => by
          have h := hW_tr (eSurf (Sum.inr (Sum.inl ⟨⟨a, j₂⟩, b_i⟩))) p hpK v hv
          simpa [surf_all] using h) θ φ hq
      obtain ⟨r_dom, a_l, b_l, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hfab⟩ :=
        s32c_local_transverse_pullback hUloc_open h0_loc hloc_cd hloc_bij
          hUf_open (hLens_Uf (parabLensInt2D_subset_parabLens2D (hKin_sub_int hpK))) hW_cd hfp_loc htr_pt
      let L_b : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ b_l 0).toLinearMap hb_bij).toContinuousLinearEquiv
      have hLb_st : HasStrictFDerivAt b_l (L_b : Euc 2 →L[ℝ] Euc 2) 0 := by
        have : (L_b : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ b_l 0 := by ext v; rfl
        rw [this]; exact hb_cd.hasStrictFDerivAt_fderiv (by simp)
      let phb := hb_cd.toOpenPartialHomeomorph b_l hLb_st.hasFDerivAt (by simp)
      have h0_phb : (0 : Euc 2) ∈ phb.source := hb_cd.mem_toOpenPartialHomeomorph_source hLb_st.hasFDerivAt (by simp)
      obtain ⟨δ_ph, hδph0, hδph_sub⟩ := Metric.isOpen_iff.mp phb.open_source 0 h0_phb
      have hdom_open : IsOpen (Metric.ball (0 : Euc 2) r_dom ∩
          (fun h => r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a_l h, b_l h))) ⁻¹' Metric.thickening r_inj_t modelPuncturedTorus4D ∩
          (fun h => ‖b_l h‖) ⁻¹' Set.Iio (1 : ℝ)) :=
        (((contDiff_r2bTorusLocalMap θ φ).continuous.comp_continuousOn
            (euc2ProdToEuc4CLM.continuous.comp_continuousOn (ha_c.prodMk hb_c))).isOpen_inter_preimage
          Metric.isOpen_ball Metric.isOpen_thickening).inter
          (hb_c.norm.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio) |> fun h => by
            convert h using 1; ext x; simp; tauto
      obtain ⟨δ_th, hδth0, hδth_sub⟩ := Metric.isOpen_iff.mp hdom_open 0
        ⟨⟨Metric.mem_ball_self hrdom0, by
          change r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a_l 0, b_l 0)) ∈ Metric.thickening r_inj_t modelPuncturedTorus4D
          rw [ha0, hb0, r2bTorusLocalMap_zero_left]
          exact Metric.self_subset_thickening hrinjt0 _ ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩⟩,
          by simp [hb0]⟩
      refine ⟨min δ_ph δ_th, lt_min hδph0 hδth0, fun q ⟨hqB, _, θ', φ', hq', hfq⟩ => ?_⟩
      by_contra hqp
      have hdiff_ne : q - p ≠ 0 := sub_ne_zero.mpr hqp
      have hdiff_ph : q - p ∈ phb.source := hδph_sub (by
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact (Metric.mem_ball.mp hqB).trans_le (min_le_left _ _))
      have hdiff_th : (q - p ∈ Metric.ball (0 : Euc 2) r_dom ∧
          r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a_l (q - p), b_l (q - p))) ∈ Metric.thickening r_inj_t modelPuncturedTorus4D) ∧
          ‖b_l (q - p)‖ < 1 := hδth_sub (by
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact (Metric.mem_ball.mp hqB).trans_le (min_le_right _ _))
      have hfqp : W.wCore q = (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a_l (q - p), b_l (q - p)))) := by
        have := (hfab (q - p) hdiff_th.1.1).2.2; rwa [add_sub_cancel] at this
      have hz_eq := hrinjt hdiff_th.1.2
        (Metric.self_subset_thickening hrinjt0 _ ⟨((θ', φ'), ⟨0, by simp⟩), ⟨hq', trivial⟩, rfl⟩)
        (hfqp.symm.trans hfq)
      have hloc_eq : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a_l (q - p), b_l (q - p))) =
          torusThickMap (s32cRotS1 (a_l (q - p) 0) θ).1 (s32cRotS1 (a_l (q - p) 1) φ).1 (b_l (q - p)) := by
        unfold r2bTorusLocalMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hloc_eq] at hz_eq
      have hbd_b : -4 < b_l (q - p) 0 ∧ -4 < b_l (q - p) 1 :=
        ⟨by linarith [(abs_le.mp (show |b_l (q - p) 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (b_l (q - p)) 0).trans hdiff_th.2.le)).1],
         by linarith [(abs_le.mp (show |b_l (q - p) 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (b_l (q - p)) 1).trans hdiff_th.2.le)).1]⟩
      have hu1 := r2bTorusUnpack_torusThickMap (θ := s32cRotS1 (a_l (q - p) 0) θ) (φ := s32cRotS1 (a_l (q - p) 1) φ) hbd_b.1 hbd_b.2
      have hu2 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') (v := (0 : Euc 2)) (by norm_num) (by norm_num)
      have hb_zero : b_l (q - p) = 0 := by rw [← hu1.2.1, hz_eq, hu2.2.1]
      exact hdiff_ne (phb.injOn hdiff_ph h0_phb (by simpa [phb, ContDiffAt.toOpenPartialHomeomorph_coe, hb0] using hb_zero))
    have hFin : (P_hit_W a).Finite := (hBase_fin.union (Set.finite_iUnion hTor_fin)).subset fun p hp => by
      have hpK : p ∈ K_in := hQ_in_Kin p (hInt hp) (Or.inl (Set.mem_iUnion.mpr ⟨a, hMem_st p hp⟩))
      rcases hp.2 with h1 | ⟨j₂, h2⟩
      · exact Or.inl ⟨hpK, h1⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hpK, h2⟩)
    exact ⟨hInt, hFin, hDisj_MB⟩
  let P_hit_all : Set (Euc 2) := ⋃ a : Fin N, P_hit_W a
  have hPhitAll_int : P_hit_all ⊆ parabLensInt2D := Set.iUnion_subset fun a => (hPhitW_props a).1
  have hPhitAll_fin : P_hit_all.Finite := Set.finite_iUnion fun a => (hPhitW_props a).2.1
  have hPhitAll_disj : Disjoint P_hit_all P_MB := Set.disjoint_iUnion_left.mpr fun a => (hPhitW_props a).2.2
  -- Step C: ONE call to `S32C_06B2.s32c_distinct_x_shift_hits_off_vertSegs`!
  obtain ⟨δ_bdry, φ, hδbd0, hφ_fix, hφ_PMB, hφ_lens, hφ_int, _, hφ_offV, hφ_xinj⟩ :=
    s32c_distinct_x_shift_hits_off_vertSegs hPMB_fin (fun _ h => h.1) hPhitAll_fin hPhitAll_int hPhitAll_disj
      isOpen_univ (Set.subset_univ _)
  let f_sh : Euc 2 → M := W.wCore ∘ φ.toEquiv.symm
  let U_f' : Set (Euc 2) := φ.toEquiv.symm ⁻¹' U_f
  have hUf'_open : IsOpen U_f' := hUf_open.preimage φ.contDiff_invFun.continuous
  have hLens_Uf' : parabLens2D ⊆ U_f' := fun p hp =>
    hLens_Uf ((hφ_lens (φ.toEquiv.symm p)).mpr (by simpa using hp))
  have hfsh_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f' :=
    hW_cd.comp φ.contDiff_invFun.contMDiff.contMDiffOn fun _ hp => hp
  have hfsh_cont : ContinuousOn f_sh parabLens2D := hfsh_cd.continuousOn.mono hLens_Uf'
  have hfsh_bdry : ∀ p ∈ parabLensBdry2D, f_sh p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := fun p hp => by
    have hfix : φ.toEquiv p = p := hφ_fix p (Or.inl (Metric.self_subset_thickening hδbd0 _ hp))
    have hsym : φ.toEquiv.symm p = p := φ.toEquiv.symm_apply_eq.mpr hfix.symm
    dsimp only [f_sh, Function.comp_apply]; rw [hsym]; exact hW_bdry p hp
  have hfsh_img_eq : f_sh '' parabLens2D = W.wCore '' parabLens2D := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨φ.toEquiv.symm p, (hφ_lens _).mpr (by simpa using hp), rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨φ.toEquiv p, (hφ_lens p).mp hp, by simp [f_sh]⟩
  have hfsh_bdry_img : f_sh '' parabLensBdry2D = W.wCore '' parabLensBdry2D := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hW_bdry p hp).trans (hfsh_bdry p hp).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (hfsh_bdry p hp).trans (hW_bdry p hp).symm⟩
  have hfsh_PMB_eq : {q ∈ parabLensInt2D | f_sh q ∈ K_MB} = P_MB := by
    ext q; constructor
    · rintro ⟨hqInt, hqMB⟩
      have hsym_in : φ.toEquiv.symm q ∈ P_MB := ⟨(hφ_int _).mpr (by simpa using hqInt), hqMB⟩
      have hfix := hφ_PMB _ hsym_in
      rw [φ.toEquiv.apply_symm_apply] at hfix
      rw [hfix]; exact hsym_in
    · intro hq
      have hsym : φ.toEquiv.symm q = q := φ.toEquiv.symm_apply_eq.mpr (hφ_PMB q hq).symm
      exact ⟨hq.1, by simpa [f_sh, hsym] using hq.2⟩
  -- Step D: Define `r_ceil : Euc 2 → ℝ` guaranteeing pairwise-disjoint vertical `x`-strips & `hf_noMB_above` on `P_hit_sh := φ '' P_hit_all`!
  let P_hit_sh : Set (Euc 2) := φ.toEquiv '' P_hit_all
  have hPhitSh_fin : P_hit_sh.Finite := hPhitAll_fin.image _
  have hPhitSh_xinj : Set.InjOn (fun q : Euc 2 => q 0) P_hit_sh := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    exact congrArg φ.toEquiv (hφ_xinj hp₁ hp₂ hEq)
  have hRceil_ex : ∃ r_ceil : Euc 2 → ℝ,
      (∀ p ∈ parabLensInt2D, 0 < r_ceil p) ∧
      (∀ p ∈ parabLensInt2D, r2bClosedSq p (r_ceil p) ⊆ parabLensInt2D) ∧
      (∀ p₁ ∈ P_hit_sh, ∀ p₂ ∈ P_hit_sh, p₁ ≠ p₂ →
        Disjoint (Set.Icc (p₁ 0 - r_ceil p₁) (p₁ 0 + r_ceil p₁))
          (Set.Icc (p₂ 0 - r_ceil p₂) (p₂ 0 + r_ceil p₂))) ∧
      (∀ p ∈ P_hit_sh, ∀ q ∈ parabLens2D,
        |q 0 - p 0| ≤ r_ceil p → p 1 ≤ q 1 → f_sh q ∉ K_MB) := by
    have hEach : ∀ p : Euc 2, ∃ r_p : ℝ,
        (p ∈ parabLensInt2D → 0 < r_p ∧ r2bClosedSq p r_p ⊆ parabLensInt2D) ∧
        (p ∈ P_hit_sh →
          (∀ p' ∈ P_hit_sh, p' ≠ p → 3 * r_p ≤ |p 0 - p' 0|) ∧
          (∀ q ∈ parabLens2D, |q 0 - p 0| ≤ r_p → p 1 ≤ q 1 → f_sh q ∉ K_MB)) := fun p => by
      by_cases hpInt : p ∈ parabLensInt2D
      · obtain ⟨r_int, hrint0, hrint_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p hpInt
        have hsq_in : ∀ r' : ℝ, 0 < r' → r' ≤ r_int / 2 → r2bClosedSq p r' ⊆ parabLensInt2D := fun r' hr'0 hr'le q hq => by
          refine hrint_sub (Metric.mem_ball.mpr ?_)
          rw [dist_eq_norm]
          have hsq : ‖q - p‖ ^ 2 < r_int ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have h0 : (q 0 - p 0) ^ 2 ≤ r' ^ 2 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0 - p 0)]
            have h1 : (q 1 - p 1) ^ 2 ≤ r' ^ 2 := by rw [← sq_abs]; nlinarith [hq.2, abs_nonneg (q 1 - p 1)]
            nlinarith
          nlinarith [norm_nonneg (q - p)]
        by_cases hpHit : p ∈ P_hit_sh
        · rcases hpHit with ⟨p0, hp0, rfl⟩
          have hp_offV : φ.toEquiv p0 ∉ s32cVertSegSet P_MB := hφ_offV p0 hp0
          -- Bound 1: distinct `x`-coords among `P_hit_sh`:
          let F_oth : Finset (Euc 2) := hPhitSh_fin.toFinset.erase (φ.toEquiv p0)
          have hEx_d1 : ∃ d1 > 0, ∀ p' ∈ P_hit_sh, p' ≠ φ.toEquiv p0 → 3 * d1 ≤ |φ.toEquiv p0 0 - p' 0| := by
            by_cases hne : F_oth.Nonempty
            · let m := (F_oth.image fun p' => |φ.toEquiv p0 0 - p' 0|).min' (hne.image _)
              have hm0 : 0 < m := by
                rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨p', hp'F, rfl⟩
                have hp'M := Finset.mem_erase.mp hp'F
                exact abs_pos.mpr (sub_ne_zero.mpr fun h => hp'M.1 (hPhitSh_xinj (hPhitSh_fin.mem_toFinset.mp hp'M.2)
                  ⟨p0, hp0, rfl⟩ h.symm))
              refine ⟨m / 3, by positivity, fun p' hp' hne' => ?_⟩
              have hle : m ≤ |φ.toEquiv p0 0 - p' 0| :=
                Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne', hPhitSh_fin.mem_toFinset.mpr hp'⟩))
              linarith
            · exact ⟨1, zero_lt_one, fun p' hp' hne' =>
                (hne ⟨p', Finset.mem_erase.mpr ⟨hne', hPhitSh_fin.mem_toFinset.mpr hp'⟩⟩).elim⟩
          obtain ⟨d1, hd10, hd1⟩ := hEx_d1
          -- Bound 2: avoid `P_MB` above `(φ p0 1 + r_p)` within `|q 0 - φ p0 0| ≤ r_p`:
          have hEx_d2' : ∃ d2 > 0, ∀ q ∈ P_MB, |q 0 - φ.toEquiv p0 0| ≤ d2 → q 1 < φ.toEquiv p0 1 := by
            have hbelow : ∀ q ∈ P_MB, q 0 = φ.toEquiv p0 0 → q 1 < φ.toEquiv p0 1 := fun q hq hqx => by
              by_contra hge; push Not at hge
              have hlo : q 0 ^ 2 - 1 < φ.toEquiv p0 1 := by rw [hqx]; exact hpInt.2.1
              have hden : 0 < q 1 - (q 0 ^ 2 - 1) := by linarith
              let τ : ℝ := (φ.toEquiv p0 1 - (q 0 ^ 2 - 1)) / (q 1 - (q 0 ^ 2 - 1))
              have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩
              refine hp_offV (Set.mem_iUnion₂.mpr ⟨q, hq, τ, hτ_mem, ?_⟩)
              ext k; fin_cases k
              · change (v0VertArcPt q τ) 0 = φ.toEquiv p0 0
                rw [(v0VertArcPt_coords q τ).1, hqx]
              · change (v0VertArcPt q τ) 1 = φ.toEquiv p0 1
                rw [(v0VertArcPt_coords q τ).2]; dsimp only [τ]
                rw [div_mul_cancel₀ _ hden.ne']; ring
            let F_x := hPMB_fin.toFinset.filter fun q => q 0 ≠ φ.toEquiv p0 0
            by_cases hne : F_x.Nonempty
            · let m := (F_x.image fun q => |q 0 - φ.toEquiv p0 0|).min' (hne.image _)
              have hm0 : 0 < m := by
                rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨q, hqF, rfl⟩
                exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hqF).2)
              refine ⟨m / 2, half_pos hm0, fun q hq hdx => ?_⟩
              have hqx : q 0 = φ.toEquiv p0 0 := by
                by_contra hne'
                have hle : m ≤ |q 0 - φ.toEquiv p0 0| :=
                  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hPMB_fin.mem_toFinset.mpr hq, hne'⟩))
                linarith
              exact hbelow q hq hqx
            · refine ⟨1, zero_lt_one, fun q hq _ => ?_⟩
              have hqx : q 0 = φ.toEquiv p0 0 := by
                by_contra hne'
                exact hne ⟨q, Finset.mem_filter.mpr ⟨hPMB_fin.mem_toFinset.mpr hq, hne'⟩⟩
              exact hbelow q hq hqx
          obtain ⟨d2, hd20, hd2⟩ := hEx_d2'
          -- Bound 3: avoid lower boundary parabola `q 1 = q 0 ^ 2 - 1` above `φ p0 1`:
          have hlow_gap : 0 < φ.toEquiv p0 1 - (φ.toEquiv p0 0 ^ 2 - 1) := by linarith [hpInt.2.1]
          let d3 : ℝ := min (1 / 2 : ℝ) ((φ.toEquiv p0 1 - (φ.toEquiv p0 0 ^ 2 - 1)) / 4)
          have hd30 : 0 < d3 := lt_min (by norm_num) (by positivity)
          let r_p : ℝ := min (min (r_int / 2) d1) (min d2 d3)
          have hrp0 : 0 < r_p := lt_min (lt_min (half_pos hrint0) hd10) (lt_min hd20 hd30)
          refine ⟨r_p, fun _ => ⟨hrp0, hsq_in r_p hrp0 ((min_le_left _ _).trans (min_le_left _ _))⟩,
            fun _ => ⟨fun p' hp' hne' => by
                have hle : r_p ≤ d1 := (min_le_left _ _).trans (min_le_right _ _)
                linarith [hd1 p' hp' hne'],
              fun q hqL hdx hdy hqMB => ?_⟩⟩
          by_cases hqInt : q ∈ parabLensInt2D
          · have hqPMB : q ∈ P_MB := hfsh_PMB_eq ▸ ⟨hqInt, hqMB⟩
            have := hd2 q hqPMB (hdx.trans ((min_le_right _ _).trans (min_le_left _ _)))
            linarith
          · have hqB : q ∈ parabLensBdry2D := by
              by_contra hnot
              exact hqInt ⟨lt_of_le_of_ne hqL.1 fun h => by
                  have hsq1 : q 0 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
                  exact hnot ⟨hqL.1, Or.inl (by linarith [hqL.2.1, hqL.2.2, hsq1])⟩,
                lt_of_le_of_ne hqL.2.1 fun h => hnot ⟨hqL.1, Or.inl h.symm⟩,
                lt_of_le_of_ne hqL.2.2 fun h => hnot ⟨hqL.1, Or.inr h⟩⟩
            rw [hfsh_bdry q hqB] at hqMB
            obtain ⟨s, hs1, hs2⟩ := hCol_iso_MB (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])
              (Metric.self_subset_thickening hρMB0 parabLensBdry4D ⟨rfl, rfl, hqB.1, hqB.2⟩) hqMB
            have hq0_eq : q 0 = s := by simpa using hs1
            have hq1_eq : q 1 = q 0 ^ 2 - 1 := by rw [hq0_eq]; simpa using hs2
            have hdx3 : |q 0 - φ.toEquiv p0 0| ≤ d3 := hdx.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hsum_le : |q 0 + φ.toEquiv p0 0| ≤ 2 := by
              have := abs_add_le (q 0) (φ.toEquiv p0 0)
              linarith [hqL.1, (parabLensInt2D_subset_parabLens2D hpInt).1]
            have hsq_diff : |q 0 ^ 2 - φ.toEquiv p0 0 ^ 2| ≤ 2 * d3 := by
              have hfac : q 0 ^ 2 - φ.toEquiv p0 0 ^ 2 = (q 0 + φ.toEquiv p0 0) * (q 0 - φ.toEquiv p0 0) := by ring
              rw [hfac, abs_mul]; exact mul_le_mul hsum_le hdx3 (abs_nonneg _) (by norm_num)
            have hd3_le : d3 ≤ (φ.toEquiv p0 1 - (φ.toEquiv p0 0 ^ 2 - 1)) / 4 := min_le_right _ _
            linarith [(abs_le.mp hsq_diff).2, hq1_eq]
        · exact ⟨r_int / 2, fun _ => ⟨half_pos hrint0, hsq_in (r_int / 2) (half_pos hrint0) le_rfl⟩,
            fun hm => (hpHit hm).elim⟩
      · exact ⟨1, fun hm => (hpInt hm).elim, fun hm => by
          rcases hm with ⟨p0, hp0, rfl⟩
          exact (hpInt ((hφ_int p0).mp (hPhitAll_int hp0))).elim⟩
    choose r_ceil hr_int hr_hit using hEach
    refine ⟨r_ceil, fun p hp => (hr_int p hp).1, fun p hp => (hr_int p hp).2,
      fun p₁ hp₁ p₂ hp₂ hne => Set.disjoint_left.mpr fun x hx₁ hx₂ => by
        have h1 := (hr_hit p₁ hp₁).1 p₂ hp₂ hne.symm
        have h2 := (hr_hit p₂ hp₂).1 p₁ hp₁ hne
        rw [abs_sub_comm] at h2
        have hd : |p₁ 0 - p₂ 0| ≤ r_ceil p₁ + r_ceil p₂ := by
          have := abs_sub_le (p₁ 0) x (p₂ 0)
          have ha : |p₁ 0 - x| ≤ r_ceil p₁ := abs_le.mpr ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
          have hb : |x - p₂ 0| ≤ r_ceil p₂ := abs_le.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
          linarith
        have hp₁_int : p₁ ∈ parabLensInt2D := by
          rcases hp₁ with ⟨p0, hp0, rfl⟩; exact (hφ_int p0).mp (hPhitAll_int hp0)
        have hp₂_int : p₂ ∈ parabLensInt2D := by
          rcases hp₂ with ⟨p0, hp0, rfl⟩; exact (hφ_int p0).mp (hPhitAll_int hp0)
        linarith [(hr_int p₁ hp₁_int).1, (hr_int p₂ hp₂_int).1],
      fun p hp => (hr_hit p hp).2⟩
  obtain ⟨r_ceil, hrceil0, hrceil_int, hrceil_strip_pw, hrceil_noMB_above⟩ := hRceil_ex
  -- Step E: Separate `(st a).toThickened.thickening` (`a : Fin N`) by pairwise-disjoint open `V_stage a ⊆ U_sh \ (K_MB ∪ f_sh '' parabLensBdry2D)`!
  have hBdry2D_cpt : IsCompact parabLensBdry2D := by
    have hcl : IsClosed parabLensBdry2D :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
            (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)))
    exact isCompact_parabLens2D.of_isClosed_subset hcl fun q hq => ⟨hq.1, by
      rcases hq.2 with h | h
      · linarith
      · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
        linarith, by
      rcases hq.2 with h | h
      · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
        linarith
      · linarith⟩
  let K_bdry_img : Set M := f_sh '' parabLensBdry2D
  have hKbdry_cpt : IsCompact K_bdry_img :=
    hBdry2D_cpt.image_of_continuousOn (hfsh_cont.mono fun q hq => ⟨hq.1, by
      rcases hq.2 with h | h
      · linarith
      · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
        linarith, by
      rcases hq.2 with h | h
      · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
        linarith
      · linarith⟩)
  have hVst_ex : ∃ V_stage : Fin N → Set M,
      (∀ a, IsOpen (V_stage a)) ∧
      (∀ a, (st a).toThickened.thickening ⊆ V_stage a) ∧
      (∀ a, V_stage a ⊆ U_sh) ∧
      (∀ a, Disjoint (V_stage a) (K_MB ∪ K_bdry_img)) ∧
      (∀ a, V_stage a ∩ K_bad_cap ⊆ K_keep ∪ (st a).toThickened.thickening) ∧
      Pairwise fun a₁ a₂ : Fin N => Disjoint (V_stage a₁) (V_stage a₂) := by
    let K_forb (a : Fin N) : Set M :=
      U_shᶜ ∪ K_MB ∪ K_bdry_img ∪ ⋃ a' : {a' : Fin N // a' ≠ a}, (st a'.1).toThickened.thickening
    have hKforb_cl : ∀ a, IsClosed (K_forb a) := fun a =>
      ((hUsh_open.isClosed_compl.union hKMB_cl).union hKbdry_cpt.isClosed).union
        (isClosed_iUnion_of_finite fun a' => (hSt_cpt a'.1).isClosed)
    have hSt_disj_forb : ∀ a, Disjoint (st a).toThickened.thickening (K_forb a) := fun a => by
      rw [Set.disjoint_left]; rintro y hy (((hnU | hMB) | hBdry) | hOt)
      · exact hnU (hSt_shell a y hy)
      · exact Set.disjoint_left.mp (hSt_disj_MB a) hy hMB
      · rw [show K_bdry_img = W.wCore '' parabLensBdry2D from hfsh_bdry_img] at hBdry
        exact Set.disjoint_left.mp (hW_bdry_miss_st a) hBdry hy
      · rcases Set.mem_iUnion.mp hOt with ⟨⟨a', ha'⟩, hy'⟩
        exact Set.disjoint_left.mp (hSt_pw ha'.symm) hy hy'
    have hRad : ∀ a : Fin N, ∃ r_v > 0, Metric.thickening r_v (st a).toThickened.thickening ⊆ (K_forb a)ᶜ := fun a =>
      (hSt_cpt a).exists_thickening_subset_open (hKforb_cl a).isOpen_compl
        fun y hy hf => Set.disjoint_left.mp (hSt_disj_forb a) hy hf
    choose r_v hrv0 hrv_sub using hRad
    have hShrink : ∀ a : Fin N, ∃ r_f > 0, r_f ≤ r_v a ∧
        ∀ a' : Fin N, a' ≠ a → ∀ x ∈ (st a).toThickened.thickening, ∀ y ∈ (st a').toThickened.thickening,
          3 * r_f ≤ dist x y := fun a => by
      obtain ⟨d₀, hd₀0, hd₀⟩ := bdyV2_exists_pos_dist_compact_closed (hSt_cpt a)
        (isClosed_iUnion_of_finite fun a' : {a' : Fin N // a' ≠ a} => (hSt_cpt a'.1).isClosed)
        (Set.disjoint_iUnion_right.mpr fun ⟨a', ha'⟩ => hSt_pw ha'.symm)
      refine ⟨min (r_v a) (d₀ / 3), lt_min (hrv0 a) (by positivity), min_le_left _ _, fun a' ha' x hx y hy => ?_⟩
      linarith [hd₀ x hx y (Set.mem_iUnion.mpr ⟨⟨a', ha'⟩, hy⟩), min_le_right (r_v a) (d₀ / 3)]
    choose r_f hrf0 hrf_le hrf_sep using hShrink
    refine ⟨fun a => Metric.thickening (r_f a) (st a).toThickened.thickening,
      fun _ => Metric.isOpen_thickening,
      fun a => Metric.self_subset_thickening (hrf0 a) _,
      fun a y hy => by
        by_contra hnot; exact hrv_sub a (Metric.thickening_mono (hrf_le a) _ hy) (Or.inl (Or.inl (Or.inl hnot))),
      fun a => Set.disjoint_left.mpr fun y hy hmb => by
        rcases hmb with h1 | h2
        · exact hrv_sub a (Metric.thickening_mono (hrf_le a) _ hy) (Or.inl (Or.inl (Or.inr h1)))
        · exact hrv_sub a (Metric.thickening_mono (hrf_le a) _ hy) (Or.inl (Or.inr h2)),
      fun a y ⟨hyV, hyBad⟩ => by
        rcases hyBad with hk | hst
        · exact Or.inl hk
        · rcases Set.mem_iUnion.mp hst with ⟨a', ha'⟩
          by_cases haa : a' = a
          · rw [haa] at ha'; exact Or.inr ha'
          · exfalso
            exact hrv_sub a (Metric.thickening_mono (hrf_le a) _ hyV) (Or.inr (Set.mem_iUnion.mpr ⟨⟨a', haa⟩, ha'⟩)),
      fun a₁ a₂ hne => Set.disjoint_left.mpr fun y hy1 hy2 => by
        obtain ⟨x₁, hx₁, hd₁⟩ := Metric.mem_thickening_iff.mp hy1
        obtain ⟨x₂, hx₂, hd₂⟩ := Metric.mem_thickening_iff.mp hy2
        have h1 : 3 * r_f a₁ ≤ dist x₁ x₂ := hrf_sep a₁ a₂ hne.symm x₁ hx₁ x₂ hx₂
        have h2 : 3 * r_f a₂ ≤ dist x₂ x₁ := hrf_sep a₂ a₁ hne x₂ hx₂ x₁ hx₁
        have htri := dist_triangle x₁ y x₂
        rw [dist_comm x₁ y] at htri; rw [dist_comm x₂ x₁] at h2
        linarith [hrf0 a₁, hrf0 a₂]⟩
  obtain ⟨V_stage, hVst_open, hSt_sub_V, hVst_U, hVst_disj_MBb, hVst_bad, hVst_pw⟩ := hVst_ex
  -- Apply `s32c_single_stage_pushout_and_corridor_caps` to each `a : Fin N` independently!
  have hStage_each : ∀ a : Fin N,
      ∃ (P_a : C(M, M)) (N_sq : ℕ) (p_sq : Fin N_sq → Euc 2) (r_sq : Fin N_sq → ℝ) (G_sq : Fin N_sq → Euc 2 → M),
        (∀ y : M, P_a y = y ∨ (y ∈ V_stage a ∧ P_a y ∈ V_stage a \ (K_keep ∪ K_bB ∪ K_MB))) ∧
        (∀ k : Fin N_sq, p_sq k ∈ P_hit_sh ∧ p_sq k ∈ parabLensInt2D) ∧
        Function.Injective p_sq ∧
        (∀ k : Fin N_sq, 0 < r_sq k ∧ r_sq k ≤ r_ceil (p_sq k)) ∧
        (∀ k : Fin N_sq, f_sh '' r2bClosedSq (p_sq k) (r_sq k) ⊆ V_stage a) ∧
        (∀ q ∈ parabLens2D, (∀ k : Fin N_sq, q ∉ r2bOpenSq (p_sq k) (r_sq k)) →
          P_a (f_sh q) ∉ (st a).toThickened.thickening) ∧
        (∀ k : Fin N_sq,
          ContinuousOn (G_sq k) r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G_sq k u = P_a (f_sh (p_sq k + r_sq k • u))) ∧
          Disjoint (G_sq k '' r2bUnitSq) K_bad_cap ∧
          G_sq k '' r2bUnitSq ⊆ U_sh ∧
          (∀ u ∈ r2bUnitSq, G_sq k u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_sq k (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) := fun a => by
    obtain ⟨P_a, N_sq, p_sq, r_sq, G_sq, hPa_stay, hp_hit, hp_inj, hr_sq, hsq_V, hPa_clr, hG_sq⟩ :=
      s32c_single_stage_pushout_and_corridor_caps (st a) hKkeep_cl hKbB_cl hKMB_cl hUsh_open
        (hVst_open a) (hVst_U a) ((hVst_disj_MBb a).mono_right Set.subset_union_left)
        (hSt_sub_V a) (hBdry_sub_keep a) (hOpen_disj a) (hVst_bad a)
        (hηr0 a) (hηr_le a) hUf'_open hLens_Uf' hfsh_cd
        (hfsh_img_eq ▸ hW_disj) (hfsh_bdry_img ▸ hW_bdry_miss_st a)
        (hfsh_img_eq ▸ hW_miss_guard a)
        (fun j₂ p u hpL hu => hW_miss_seam a j₂ (φ.toEquiv.symm p) u ((hφ_lens _).mpr (by simpa using hpL)) hu)
        (fun p hpL u hu1 hu2 hfp => by
          have hpW : φ.toEquiv.symm p ∈ parabLens2D := (hφ_lens _).mpr (by simpa using hpL)
          have hmem : φ.toEquiv.symm p ∈ P_hit_W a := ⟨hpW, Or.inl ⟨u, ⟨hu1, hu2⟩, hfp⟩⟩
          have hpK : φ.toEquiv.symm p ∈ K_in := hQ_in_Kin _ ((hPhitW_props a).1 hmem)
            (Or.inl (Set.mem_iUnion.mpr ⟨a, by
              dsimp only [f_sh, Function.comp_apply] at hfp
              rw [hfp, (st a).thickening_eq]
              exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu1, hηr0 a])⟩, ⟨0, by simp⟩), hu2, rfl⟩, rfl⟩⟩))
          exact s32c_transv_comp_diffeo_right hUf_open hW_cd φ (hLens_Uf hpW)
            (hsb_tr a W.wCore (φ.toEquiv.symm p) (fun b_i v hv => by
              have h := hW_tr (eSurf (Sum.inl ⟨a, b_i⟩)) (φ.toEquiv.symm p) hpK v hv
              simpa [surf_all] using h) u ⟨hu1, hu2⟩))
        (fun j₂ p hpL θ φ_a hq hfp => by
          have hpW : φ.toEquiv.symm p ∈ parabLens2D := (hφ_lens _).mpr (by simpa using hpL)
          have hmem : φ.toEquiv.symm p ∈ P_hit_W a := ⟨hpW, Or.inr ⟨j₂, θ, φ_a, hq, hfp⟩⟩
          have hpK : φ.toEquiv.symm p ∈ K_in := hQ_in_Kin _ ((hPhitW_props a).1 hmem)
            (Or.inl (Set.mem_iUnion.mpr ⟨a, by
              dsimp only [f_sh, Function.comp_apply] at hfp
              rw [hfp, (st a).thickening_eq]
              exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, ⟨((θ, φ_a), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩)⟩))
          exact s32c_transv_comp_diffeo_right hUf_open hW_cd φ (hLens_Uf hpW)
            (hst_tr ⟨a, j₂⟩ W.wCore (φ.toEquiv.symm p) (fun b_i v hv => by
              have h := hW_tr (eSurf (Sum.inr (Sum.inl ⟨⟨a, j₂⟩, b_i⟩))) (φ.toEquiv.symm p) hpK v hv
              simpa [surf_all] using h) θ φ_a hq))
        r_ceil hrceil0 hrceil_int (hBaseCor a) (hTorCor a)
    refine ⟨P_a, N_sq, p_sq, r_sq, G_sq, hPa_stay, fun k => ?_, hp_inj, hr_sq, hsq_V, hPa_clr, hG_sq⟩
    refine ⟨⟨φ.toEquiv.symm (p_sq k), Set.mem_iUnion.mpr ⟨a, ?_⟩, φ.toEquiv.apply_symm_apply _⟩, (hp_hit k).2⟩
    refine ⟨(hφ_lens _).mpr (by simpa using (hp_hit k).1.1), ?_⟩
    rcases (hp_hit k).1.2 with ⟨u, hu1, hu2, hEq⟩ | ⟨j₂, θ, φ_a, hq, hEq⟩
    · exact Or.inl ⟨u, ⟨hu1, hu2⟩, hEq⟩
    · exact Or.inr ⟨j₂, θ, φ_a, hq, hEq⟩
  choose P_a N_sq p_sq r_sq G_sq hPa_stay hp_hit_sh hp_inj hr_sq hsq_V hPa_clr hG_sq using hStage_each
  -- Step F: Compose `P_all := (List.ofFn P_a).foldr ContinuousMap.comp (ContinuousMap.id M)` and run ONE `v0_parabLens_sq_cut_and_cap_vert_corridor`!
  let P_all : C(M, M) := (List.ofFn P_a).foldr ContinuousMap.comp (ContinuousMap.id M)
  have hPall_out_L : ∀ (Ls : List (Fin N)), Ls.Nodup → ∀ y : M,
      (∀ a ∈ Ls, y ∉ V_stage a) → ((Ls.map P_a).foldr ContinuousMap.comp (ContinuousMap.id M)) y = y := by
    intro Ls hnd y hy
    induction Ls with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, ContinuousMap.comp_apply]
      rw [ih (List.nodup_cons.mp hnd).2 fun b hb => hy b (List.mem_cons_of_mem a hb)]
      rcases hPa_stay a y with h | ⟨hyV, _⟩
      · exact h
      · exact (hy a List.mem_cons_self hyV).elim
  have hPall_in_L : ∀ (Ls : List (Fin N)), Ls.Nodup → ∀ a ∈ Ls, ∀ y ∈ V_stage a,
      ((Ls.map P_a).foldr ContinuousMap.comp (ContinuousMap.id M)) y = P_a a y := by
    intro Ls hnd a ha y hyV
    induction Ls with
    | nil => cases ha
    | cons b t ih =>
      rcases List.nodup_cons.mp hnd with ⟨hb_not, ht_nd⟩
      simp only [List.map_cons, List.foldr_cons, ContinuousMap.comp_apply]
      rcases List.mem_cons.mp ha with rfl | hat
      · rw [hPall_out_L t ht_nd y fun c hc hyc =>
          Set.disjoint_left.mp (hVst_pw (show a ≠ c from fun h => hb_not (h ▸ hc))) hyV hyc]
      · rw [ih ht_nd hat]
        have hPyV : P_a a y ∈ V_stage a := by
          rcases hPa_stay a y with h | ⟨_, h, _⟩
          · rw [h]; exact hyV
          · exact h
        rcases hPa_stay b (P_a a y) with h | ⟨hVb, _⟩
        · exact h
        · exact (Set.disjoint_left.mp (hVst_pw (show b ≠ a from fun h => hb_not (h ▸ hat))) hVb hPyV).elim
  have hPall_out : ∀ y : M, (∀ a : Fin N, y ∉ V_stage a) → P_all y = y := fun y hy => by
    dsimp only [P_all]; rw [List.ofFn_eq_map]
    exact hPall_out_L (List.finRange N) (List.nodup_finRange N) y fun a _ => hy a
  have hPall_in : ∀ a : Fin N, ∀ y ∈ V_stage a, P_all y = P_a a y := fun a y hy => by
    dsimp only [P_all]; rw [List.ofFn_eq_map]
    exact hPall_in_L (List.finRange N) (List.nodup_finRange N) a (List.mem_finRange a) y hy
  let f_pushed : Euc 2 → M := fun q => P_all (f_sh q)
  have hfpush_cont : ContinuousOn f_pushed parabLens2D := P_all.continuous.comp_continuousOn hfsh_cont
  have hfpush_bdry : ∀ q ∈ parabLensBdry2D, f_pushed q = Φ_col (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) := fun q hq => by
    dsimp only [f_pushed]
    rw [hPall_out (f_sh q) fun a hV => Set.disjoint_left.mp (hVst_disj_MBb a) hV (Or.inr ⟨q, hq, rfl⟩)]
    exact hfsh_bdry q hq
  have hfpush_stay : ∀ q ∈ parabLens2D, f_pushed q ∈ U_sh ∧ f_pushed q ∉ K_keep ∧ f_pushed q ∉ K_bB ∧
      (f_pushed q ∈ K_MB ↔ f_sh q ∈ K_MB) := fun q hq => by
    have hfsh_sh : f_sh q ∈ U_sh := hW_in_sh (φ.toEquiv.symm q) ((hφ_lens _).mpr (by simpa using hq))
    have hfsh_av : f_sh q ∉ K_keep ∪ K_bB := fun hm => by
      have hDisj' : Disjoint (f_sh '' parabLens2D) (K_keep ∪ K_bB) := by rw [hfsh_img_eq]; exact hW_disj
      exact Set.disjoint_left.mp hDisj' ⟨q, hq, rfl⟩ hm
    by_cases hex : ∃ a : Fin N, f_sh q ∈ V_stage a
    · rcases hex with ⟨a, hVa⟩
      dsimp only [f_pushed]; rw [hPall_in a _ hVa]
      have hnotMB : f_sh q ∉ K_MB := fun hm => Set.disjoint_left.mp (hVst_disj_MBb a) hVa (Or.inl hm)
      rcases hPa_stay a (f_sh q) with hEq | ⟨_, hPV, hPav⟩
      · rw [hEq]; exact ⟨hfsh_sh, fun hk => hfsh_av (Or.inl hk), fun hkb => hfsh_av (Or.inr hkb), Iff.rfl⟩
      · exact ⟨hVst_U a hPV, fun hk => hPav (Or.inl (Or.inl hk)), fun hkb => hPav (Or.inl (Or.inr hkb)),
          ⟨fun hm => (hPav (Or.inr hm)).elim, fun hm => (hnotMB hm).elim⟩⟩
    · push Not at hex
      dsimp only [f_pushed]; rw [hPall_out _ hex]
      exact ⟨hfsh_sh, fun hk => hfsh_av (Or.inl hk), fun hkb => hfsh_av (Or.inr hkb), Iff.rfl⟩
  -- Flatten all squares `(a, k) : Σ a : Fin N, Fin (N_sq a)` into `Fin N_tot`:
  let SqIdx := Σ a : Fin N, Fin (N_sq a)
  let eSq := Fintype.equivFin SqIdx
  let N_tot : ℕ := Fintype.card SqIdx
  let p_all : Fin N_tot → Euc 2 := fun idx => p_sq (eSq.symm idx).1 (eSq.symm idx).2
  let r_all : Fin N_tot → ℝ := fun idx => r_sq (eSq.symm idx).1 (eSq.symm idx).2
  let G_all : Fin N_tot → Euc 2 → M := fun idx => G_sq (eSq.symm idx).1 (eSq.symm idx).2
  have hpall_inj : Function.Injective p_all := fun idx₁ idx₂ hEq => by
    apply eSq.symm.injective
    dsimp only [p_all] at hEq
    cases h1 : eSq.symm idx₁ with | mk a₁ k₁ =>
    cases h2 : eSq.symm idx₂ with | mk a₂ k₂ =>
    rw [h1, h2] at hEq
    have ha : a₁ = a₂ := by
      by_contra hne
      have hV1 : f_sh (p_sq a₁ k₁) ∈ V_stage a₁ :=
        hsq_V a₁ k₁ ⟨p_sq a₁ k₁, ⟨by simpa using (hr_sq a₁ k₁).1.le, by simpa using (hr_sq a₁ k₁).1.le⟩, rfl⟩
      have hV2 : f_sh (p_sq a₂ k₂) ∈ V_stage a₂ :=
        hsq_V a₂ k₂ ⟨p_sq a₂ k₂, ⟨by simpa using (hr_sq a₂ k₂).1.le, by simpa using (hr_sq a₂ k₂).1.le⟩, rfl⟩
      exact Set.disjoint_left.mp (hVst_pw hne) hV1 (by rw [hEq]; exact hV2)
    subst ha
    exact congrArg (Sigma.mk a₁) (hp_inj a₁ hEq)
  obtain ⟨f_core, hfcore_cont, _, hfcore_bdry, hfcore_img, hfcore_vert⟩ :=
    v0_parabLens_sq_cut_and_cap_vert_corridor hfpush_cont (p := p_all) (r_sq := r_all)
      (fun idx => (hr_sq (eSq.symm idx).1 (eSq.symm idx).2).1)
      (fun idx => by
        intro q hq
        exact hrceil_int (p_all idx) (hp_hit_sh (eSq.symm idx).1 (eSq.symm idx).2).2
          ⟨hq.1.trans (hr_sq _ _).2, hq.2.trans (hr_sq _ _).2⟩)
      (fun idx₁ idx₂ hne => by
        have hsub1 : Set.Icc (p_all idx₁ 0 - r_all idx₁) (p_all idx₁ 0 + r_all idx₁) ⊆
            Set.Icc (p_all idx₁ 0 - r_ceil (p_all idx₁)) (p_all idx₁ 0 + r_ceil (p_all idx₁)) := fun x hx =>
          ⟨by linarith [hx.1, (hr_sq (eSq.symm idx₁).1 (eSq.symm idx₁).2).2],
            by linarith [hx.2, (hr_sq (eSq.symm idx₁).1 (eSq.symm idx₁).2).2]⟩
        have hsub2 : Set.Icc (p_all idx₂ 0 - r_all idx₂) (p_all idx₂ 0 + r_all idx₂) ⊆
            Set.Icc (p_all idx₂ 0 - r_ceil (p_all idx₂)) (p_all idx₂ 0 + r_ceil (p_all idx₂)) := fun x hx =>
          ⟨by linarith [hx.1, (hr_sq (eSq.symm idx₂).1 (eSq.symm idx₂).2).2],
            by linarith [hx.2, (hr_sq (eSq.symm idx₂).1 (eSq.symm idx₂).2).2]⟩
        exact (hrceil_strip_pw (p_all idx₁) (hp_hit_sh _ _).1 (p_all idx₂) (hp_hit_sh _ _).1
          (fun h => hne (hpall_inj h))).mono hsub1 hsub2)
      (K_bB := K_bB) (K_MB := K_MB)
      (fun q hq _ => (hfpush_stay q hq).2.2.1)
      (fun idx q hqL hdx hdy hMB =>
        hrceil_noMB_above (p_all idx) (hp_hit_sh _ _).1 q hqL
          (hdx.trans (hr_sq _ _).2) (by linarith [(hr_sq (eSq.symm idx).1 (eSq.symm idx).2).1])
          ((hfpush_stay q hqL).2.2.2.mp hMB))
      G_all
      (fun idx => (hG_sq (eSq.symm idx).1 (eSq.symm idx).2).1)
      (fun idx u hu => by
        have hu_sq : u ∈ r2bUnitSq := ⟨(le_max_left _ _).trans_eq hu, (le_max_right _ _).trans_eq hu⟩
        have hq_cb : p_all idx + r_all idx • u ∈ r2bClosedSq (p_all idx) (r_all idx) := ⟨by
          change |(p_all idx 0 + r_all idx * u 0) - p_all idx 0| ≤ r_all idx
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (hr_sq _ _).1]; nlinarith [hu_sq.1, (hr_sq (eSq.symm idx).1 (eSq.symm idx).2).1], by
          change |(p_all idx 1 + r_all idx * u 1) - p_all idx 1| ≤ r_all idx
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (hr_sq _ _).1]; nlinarith [hu_sq.2, (hr_sq (eSq.symm idx).1 (eSq.symm idx).2).1]⟩
        dsimp only [f_pushed]
        rw [hPall_in (eSq.symm idx).1 _ (hsq_V (eSq.symm idx).1 (eSq.symm idx).2 ⟨_, hq_cb, rfl⟩)]
        exact (hG_sq (eSq.symm idx).1 (eSq.symm idx).2).2.1 u hu)
      (fun idx => (hG_sq (eSq.symm idx).1 (eSq.symm idx).2).2.2.2.2)
  refine ⟨f_core, hfcore_cont, fun p hp => (hfcore_bdry p hp).trans (hfpush_bdry p hp),
    fun p hp => ?_, ?_, hfcore_vert⟩
  · rcases hfcore_img ⟨p, hp, rfl⟩ with ⟨q, ⟨hqL, _⟩, hEq⟩ | hG
    · rw [← hEq]; exact (hfpush_stay q hqL).1
    · rcases Set.mem_iUnion.mp hG with ⟨idx, hidx⟩
      exact (hG_sq (eSq.symm idx).1 (eSq.symm idx).2).2.2.2.1 hidx
  · rw [Set.disjoint_left]; rintro y hy hBad
    rcases hfcore_img hy with ⟨q, ⟨hqL, hqout⟩, rfl⟩ | hG
    · rcases hBad with hk | hSt
      · exact (hfpush_stay q hqL).2.1 hk
      · rcases Set.mem_iUnion.mp hSt with ⟨a, ha⟩
        by_cases hex : ∃ a' : Fin N, f_sh q ∈ V_stage a'
        · rcases hex with ⟨a', hVa'⟩
          dsimp only [f_pushed] at ha; rw [hPall_in a' _ hVa'] at ha
          by_cases haa : a' = a
          · rw [haa] at ha
            exact hPa_clr a q hqL (fun k hk => hqout (Set.mem_iUnion.mpr ⟨eSq ⟨a, k⟩, by
              dsimp only [p_all, r_all]; rw [eSq.symm_apply_apply]; exact hk⟩)) ha
          · have hPV : P_a a' (f_sh q) ∈ V_stage a' := by
              rcases hPa_stay a' (f_sh q) with h | ⟨_, h, _⟩
              · rw [h]; exact hVa'
              · exact h
            exact Set.disjoint_left.mp (hVst_pw haa) hPV (hSt_sub_V a ha)
        · push Not at hex
          dsimp only [f_pushed] at ha; rw [hPall_out _ hex] at ha
          exact hex a (hSt_sub_V a ha)
    · rcases Set.mem_iUnion.mp hG with ⟨idx, hidx⟩
      exact Set.disjoint_left.mp (hG_sq (eSq.symm idx).1 (eSq.symm idx).2).2.2.1 hidx hBad

end FamilyOnePassEngine

#print axioms s32c_finite_transverse_pairs_on_compact
#print axioms s32c_stage_family_onePass_corridor_pushdown

end Poincare4DModern.Core
