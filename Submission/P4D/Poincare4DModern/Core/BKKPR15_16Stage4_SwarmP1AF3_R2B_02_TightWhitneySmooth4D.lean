import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_01_Sub32Obstructions4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_04A_CapMoveAndPushOff

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CLI_F3_SUB3_2 — Module 02: Tight-Scale Round-2 Whitney Smoothing, Voronoi Collar Separation & Re-Smoothing
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_02_TightWhitneySmooth4D`)

Provides the zero-blowup geometric smoothing backbone for Frontier #3 Stage-4 `Sub3.2`
(`Round2TubedWhitneyDiscs`), eliminating `Close3_04A`'s `4096×` `chain2^4` radius blowup via
closed-shell localization (`K_shell := {y | c * R ≤ dist (r p₀) (r y)}`) + constant control radii:

1. **Tight Shell-Localization Control Radius Algebra**:
   - `r2bConstRadius`, `r2bScaleRadius`, `r2bConstRadius_chain2_eq`: exact 1-Lipschitz evaluation
     of constant control radii under `chainControlRadius _ 2`.
   - `r2b_hasControlDiameter_of_shell_ball`: if `η` is 1-Lipschitz and every `y ∈ S` lies within
     `dist (r p₀) (r y) < c * η (r p₀)` (`0 < c < 1/3`), then `S` satisfies
     `HasControlDiameter r (r2bScaleRadius (2 * c / (1 - c)) η) S` (`c = 1/10 → < 1/4`,
     `c = 3/10 → < 1`!).
   - `r2b_repackage_whitney_disc`: zero-cost repackaging of `FramedWhitneyDiscOnCollar4D` across
     obstacle inclusion (`K_fill ⊆ K_fill ∪ K_shell`) and tighter control radius.
2. **Simultaneous Pairwise-Disjoint Voronoi Open Separation (`r2b_voronoi_open_sep`)**:
   - Given ANY locally finite family of pairwise-disjoint nonempty compact sets `K : ι → Set M`,
     constructs pairwise-disjoint open neighborhoods `V : ι → Set M` with `K i ⊆ V i`.
     Plugging `U_col i = V i ∩ V_shell i ∩ K_fillᶜ` into `exists_whitney_circle_collar_chart_4d`
     automatically certifies `hCol_bdry_pw`!
3. **Zero-Blowup Pre-Routed Strip Collar & Filled Framed Whitney Disc (`r2b_tight_given_strips_whitney`)**:
   - Given pre-routed smooth 2D strips `(Φ_B, Φ_A)` (e.g. from simultaneous
     `exists_disjoint_2d_strips_in_ball` on each cap!), an open collar window `U_col`, and a
     continuous filling disc `D_seg` at `η_r1 = chainControlRadius η_r2W 3` (`= η_r2W / 12`),
     builds `(φ_B, φ_A, ρ_c, Φ_col, W)` with:
     - `Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_col`,
     - `W : FramedWhitneyDiscOnCollar4D r (r2bScaleRadius (1 / 4) η_r2W) K_fill ρ_c Φ_col`,
     - `W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ {y | dist (r p₀) (r y) < (1 / 10) * η_r2W (r p₀)}`,
     - full inner transversality to `surf`, point avoidance `P_pts`, and curve avoidance `curve`.
4. **Tight Re-Smoothing of Tubed Whitney Discs (`r2b_resmooth_tubed_whitney_tight`)**:
   - Given ANY collar `Φ_col` avoiding closed `K_full` inside `{y | dist (r p₀) (r y) < (3 / 10) * η_r2W (r p₀)}`
     and ANY continuous tubed core `f_core : Euc 2 → M` on `parabLens2D` matching `Φ_col` on
     `parabLensBdry2D`, avoiding `K_full`, and staying inside `{y | dist (r p₀) (r y) < (3 / 10) * η_r2W (r p₀)}`,
     emits a fresh regular, globally self-transverse, `surf`-transverse
     `W_final : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_c Φ_col` via `close3_lens_to_bdry_fill`
     + `exists_close3_framed_whitney_disc_of_bdry_fill`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-! ## Section 1: Constant & Scaled Control Radii, Shell Localization, and Disc Repackaging -/

section RadiusAndShellTools

/-- Constant positive control radius `t ↦ c`. -/
def r2bConstRadius (c : ℝ) (hc : 0 < c) : ControlRadius where
  toFun := fun _ => c
  continuous_toFun := continuous_const
  pos := fun _ => hc

/-- Positively scaled control radius `t ↦ c * η t`. -/
def r2bScaleRadius (c : ℝ) (hc : 0 < c) (η : ControlRadius) : ControlRadius where
  toFun := fun t => c * η t
  continuous_toFun := continuous_const.mul η.continuous_toFun
  pos := fun t => mul_pos hc (η.pos t)

lemma r2bConstRadius_one_lipschitz (c : ℝ) (hc : 0 < c) :
    ∀ x y : HalfLine, |r2bConstRadius c hc x - r2bConstRadius c hc y| ≤ dist x y := by
  intro x y; simp [r2bConstRadius, dist_nonneg]

lemma r2bConstRadius_chain2_eq (c : ℝ) (hc : 0 < c) (t : HalfLine) :
    chainControlRadius (r2bConstRadius (8 * c) (by positivity)) 2 (by omega) t = c := by
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (r2bConstRadius_one_lipschitz _ _)]
  simp [r2bConstRadius]; ring

/-- **Shell-Ball Tight Control Diameter Lemma (`r2b_hasControlDiameter_of_shell_ball`)**:
If `η` is 1-Lipschitz on `HalfLine` and every `y ∈ S` satisfies `dist (r p₀) (r y) < c * η (r p₀)`
with `0 < c < 1`, then `S` has control diameter `< (2 * c / (1 - c)) * η`! -/
theorem r2b_hasControlDiameter_of_shell_ball
    {M : Type*} {r : M → HalfLine} {η : ControlRadius}
    (h1lip : ∀ x y : HalfLine, |η x - η y| ≤ dist x y)
    {p₀ : M} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {S : Set M}
    (hS : ∀ y ∈ S, dist (r p₀) (r y) < c * η (r p₀)) :
    HasControlDiameter r (r2bScaleRadius (2 * c / (1 - c)) (by positivity) η) S := by
  intro x hx y hy
  have hpx : dist (r p₀) (r x) < c * η (r p₀) := hS x hx
  have hpy : dist (r p₀) (r y) < c * η (r p₀) := hS y hy
  have hxy : dist (r x) (r y) < 2 * c * η (r p₀) := by
    have htri : dist (r x) (r y) ≤ dist (r x) (r p₀) + dist (r p₀) (r y) := dist_triangle _ _ _
    rw [dist_comm (r x) (r p₀)] at htri
    linarith
  have hη_lo : (1 - c) * η (r p₀) ≤ η (r x) := by
    have hlip := h1lip (r p₀) (r x)
    have habs : η (r p₀) - η (r x) ≤ dist (r p₀) (r x) := (le_abs_self _).trans hlip
    linarith
  have h1mc : 0 < 1 - c := by linarith
  have hdiv : 2 * c * η (r p₀) ≤ (2 * c / (1 - c)) * η (r x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mc]
    nlinarith
  exact lt_of_lt_of_le hxy hdiv

/-- Specialized shell bound `c = 1 / 10` ⇒ `HasControlDiameter r (r2bScaleRadius (1 / 4) η) S`. -/
lemma r2b_hasControlDiameter_quarter_of_tenth
    {M : Type*} {r : M → HalfLine} {η : ControlRadius}
    (h1lip : ∀ x y : HalfLine, |η x - η y| ≤ dist x y)
    {p₀ : M} {S : Set M}
    (hS : ∀ y ∈ S, dist (r p₀) (r y) < (1 / 10 : ℝ) * η (r p₀)) :
    HasControlDiameter r (r2bScaleRadius (1 / 4) (by norm_num) η) S := by
  refine hasControlDiameter_mono_radius (fun t => ?_)
    (r2b_hasControlDiameter_of_shell_ball h1lip (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) hS)
  change ((2 * (1 / 10 : ℝ)) / (1 - 1 / 10)) * η t ≤ (1 / 4 : ℝ) * η t
  nlinarith [η.pos t]

/-- Specialized shell bound `c = 3 / 10` ⇒ `HasControlDiameter r η S` (`6 / 7 < 1`). -/
lemma r2b_hasControlDiameter_of_three_tenths
    {M : Type*} {r : M → HalfLine} {η : ControlRadius}
    (h1lip : ∀ x y : HalfLine, |η x - η y| ≤ dist x y)
    {p₀ : M} {S : Set M}
    (hS : ∀ y ∈ S, dist (r p₀) (r y) < (3 / 10 : ℝ) * η (r p₀)) :
    HasControlDiameter r η S := by
  refine hasControlDiameter_mono_radius (fun t => ?_)
    (r2b_hasControlDiameter_of_shell_ball h1lip (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num) hS)
  change ((2 * (3 / 10 : ℝ)) / (1 - 3 / 10)) * η t ≤ η t
  nlinarith [η.pos t]

/-- Repackage a `FramedWhitneyDiscOnCollar4D` to a smaller obstacle `K₂ ⊆ K₁` and a new radius `δ₂`
without changing `Ψ_W` or `wCore` (definitionally identical!). -/
def r2b_repackage_whitney_disc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ₁ δ₂ : ControlRadius} {K₁ K₂ : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ₁ K₁ ρ_c Φ_col)
    (hK : K₂ ⊆ K₁)
    (hSmall : HasControlDiameter r δ₂ (W.Ψ_W '' Metric.thickening W.r_W parabLens4D)) :
    FramedWhitneyDiscOnCollar4D r δ₂ K₂ ρ_c Φ_col where
  m := W.m
  ε := W.ε
  lam_box := W.lam_box
  r_W := W.r_W
  r_top := W.r_top
  hε_pos := W.hε_pos
  hε_le := W.hε_le
  hlam_pos := W.hlam_pos
  hlam_lt := W.hlam_lt
  hrW_pos := W.hrW_pos
  hrW_lt := W.hrW_lt
  hrtop_pos := W.hrtop_pos
  hrtop_le := W.hrtop_le
  hrtop_lt := W.hrtop_lt
  Ψ_W := W.Ψ_W
  contMDiffOn_Ψ := W.contMDiffOn_Ψ
  bij_fderiv_Ψ := W.bij_fderiv_Ψ
  eq_topTwist_near_bdry := W.eq_topTwist_near_bdry
  eq_parabSheetF := W.eq_parabSheetF
  eq_parabSheetG := W.eq_parabSheetG
  disj_K := W.disj_K.mono_right hK
  small := hSmall
  core_imm := W.core_imm
  core_self_transv := W.core_self_transv
  core_finite_dp := W.core_finite_dp
  core_dp_int := W.core_dp_int
  core_outer_eq_collarTwist := W.core_outer_eq_collarTwist

end RadiusAndShellTools

/-! ## Section 2: Simultaneous Voronoi Open Separation of Locally Finite Pairwise-Disjoint Compacts -/

section VoronoiOpenSeparation

/-- **Voronoi Open Separation (`r2b_voronoi_open_sep`)**:
Any locally finite family of pairwise-disjoint nonempty compact sets `K : ι → Set M` in a metric
space admits pairwise-disjoint open neighborhoods `V : ι → Set M` with `K i ⊆ V i`. -/
theorem r2b_voronoi_open_sep
    {M : Type*} [MetricSpace M] {ι : Type*}
    (K : ι → Set M)
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_ne : ∀ i, (K i).Nonempty)
    (hK_pw : Pairwise fun i j => Disjoint (K i) (K j))
    (hK_lf : LocallyFinite K) :
    ∃ V : ι → Set M,
      (∀ i, IsOpen (V i)) ∧
      (∀ i, K i ⊆ V i) ∧
      Pairwise fun i j => Disjoint (V i) (V j) := by
  classical
  let L : ι → Set M := fun i => ⋃ j : {j : ι // j ≠ i}, K j.1
  have hL_cl : ∀ i, IsClosed (L i) := fun i =>
    (hK_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hK_cpt j.1).isClosed
  let V : ι → Set M := fun i =>
    if (L i).Nonempty then {x : M | Metric.infDist x (K i) < Metric.infDist x (L i)} else Set.univ
  refine ⟨V, fun i => ?_, fun i x hx => ?_, fun i j hij => ?_⟩
  · dsimp only [V]
    split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt (K i)) (Metric.continuous_infDist_pt (L i))
    · exact isOpen_univ
  · dsimp only [V]
    split_ifs with hne
    · have h0 : Metric.infDist x (K i) = 0 := Metric.infDist_zero_of_mem hx
      have hnot : x ∉ L i := by
        intro hmem
        rcases Set.mem_iUnion.mp hmem with ⟨⟨j, hji⟩, hxj⟩
        exact Set.disjoint_left.mp (hK_pw hji.symm) hx hxj
      have hpos : 0 < Metric.infDist x (L i) :=
        ((hL_cl i).notMem_iff_infDist_pos hne).mp hnot
      change Metric.infDist x (K i) < Metric.infDist x (L i)
      linarith
    · exact trivial
  · dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hne_i : (L i).Nonempty := (hK_ne j).mono (Set.subset_iUnion_of_subset ⟨j, hij.symm⟩ Subset.rfl)
    have hne_j : (L j).Nonempty := (hK_ne i).mono (Set.subset_iUnion_of_subset ⟨i, hij⟩ Subset.rfl)
    dsimp only [V] at hxi hxj
    rw [ite_eq_left hne_i] at hxi
    rw [ite_eq_left hne_j] at hxj
    have h1 : Metric.infDist x (L i) ≤ Metric.infDist x (K j) :=
      Metric.infDist_le_infDist_of_subset (Set.subset_iUnion_of_subset ⟨j, hij.symm⟩ Subset.rfl) (hK_ne j)
    have h2 : Metric.infDist x (L j) ≤ Metric.infDist x (K i) :=
      Metric.infDist_le_infDist_of_subset (Set.subset_iUnion_of_subset ⟨i, hij⟩ Subset.rfl) (hK_ne i)
    have hxi' : Metric.infDist x (K i) < Metric.infDist x (L i) := hxi
    have hxj' : Metric.infDist x (K j) < Metric.infDist x (L j) := hxj
    linarith

end VoronoiOpenSeparation

/-! ## Section 3: Zero-Blowup Pre-Routed Strip Collar & Tight Filled Framed Whitney Disc -/

section TightGivenStripsWhitney

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def r2bStripAff (isA flipT : Bool) (p : Euc 2) : Euc 2 :=
  if isA then WithLp.toLp 2 ![(p 1 + 1) / 2, p 0]
  else WithLp.toLp 2 ![(p 0 + 1) / 2, if flipT then -p 1 else p 1]

private def r2bStripAffInv (isA flipT : Bool) (w : Euc 2) : Euc 2 :=
  if isA then WithLp.toLp 2 ![w 1, 2 * w 0 - 1]
  else WithLp.toLp 2 ![2 * w 0 - 1, if flipT then -w 1 else w 1]

private lemma r2bStripAff_contDiff (isA flipT : Bool) : ContDiff ℝ ∞ (r2bStripAff isA flipT) := by
  have h0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  cases isA
  · cases flipT
    · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (h0.add contDiff_const).div_const 2
        · exact h1)
    · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (h0.add contDiff_const).div_const 2
        · exact h1.neg)
  · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (h1.add contDiff_const).div_const 2
      · exact h0)

private lemma r2bStripAffInv_contDiff (isA flipT : Bool) : ContDiff ℝ ∞ (r2bStripAffInv isA flipT) := by
  have h0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  cases isA
  · cases flipT
    · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (contDiff_const.mul h0).sub contDiff_const
        · exact h1)
    · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (contDiff_const.mul h0).sub contDiff_const
        · exact h1.neg)
  · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact h1
      · exact (contDiff_const.mul h0).sub contDiff_const)

private def r2bStripAffHomeo (isA flipT : Bool) : Euc 2 ≃ₜ Euc 2 where
  toFun := r2bStripAff isA flipT
  invFun := r2bStripAffInv isA flipT
  left_inv p := by
    cases isA <;> cases flipT <;> ext i <;> fin_cases i <;> simp [r2bStripAff, r2bStripAffInv] <;> try ring
  right_inv w := by
    cases isA <;> cases flipT <;> ext i <;> fin_cases i <;> simp [r2bStripAff, r2bStripAffInv] <;> try ring
  continuous_toFun := (r2bStripAff_contDiff isA flipT).continuous
  continuous_invFun := (r2bStripAffInv_contDiff isA flipT).continuous

private def r2bFlipCLE (flipT : Bool) : Euc 2 ≃L[ℝ] Euc 2 :=
  if flipT then
    ContinuousLinearEquiv.equivOfInverse
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | ⟨1, _⟩ => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | ⟨1, _⟩ => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))
      (fun p => by ext i; fin_cases i <;> simp)
      (fun p => by ext i; fin_cases i <;> simp)
  else ContinuousLinearEquiv.refl ℝ (Euc 2)

private lemma r2b_chart_diff_2d {f : Euc 2 → M}
    (hf : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f) (x : Euc 2) :
    DifferentiableAt ℝ (chartAt Euc4 (f x) ∘ f) x :=
  (contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp x
        hf.contMDiffAt).differentiableAt (by simp)

private lemma r2b_homeo_bij_fderiv (φ : Euc 2 ≃ₜ Euc 2)
    (hφ : ContDiff ℝ ∞ φ) (hφinv : ContDiff ℝ ∞ φ.symm) (p : Euc 2) :
    Function.Bijective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := by
  have hc := fderiv_comp p (hφinv.differentiable (by simp) (φ p)) (hφ.differentiable (by simp) p)
  have hcomp : (φ.symm : Euc 2 → Euc 2) ∘ (φ : Euc 2 → Euc 2) = id := funext φ.symm_apply_apply
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := fun v₁ v₂ h => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hc
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2, h]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 1800000 in
/-- **Zero-Blowup Pre-Routed Strip Collar & Tight Filled Framed Whitney Disc
(`r2b_tight_given_strips_whitney`)**:
Given pre-routed smooth embedded 2D strips `(ΦB_raw, ΦA_raw)` (e.g. from simultaneous
`exists_disjoint_2d_strips_in_ball` on each cap!), an open collar window `U_col ⊆ V_shell ∩ K_fillᶜ`
containing the strip arcs, and a continuous filling disc `D_seg` at `η_r1 = chainControlRadius η_r2W 3`
(`= η_r2W / 12`), constructs `(φ_B, φ_A, δ₀, ρ_c, Φ_col, W)` with:
- `Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_col`,
- `W : FramedWhitneyDiscOnCollar4D r (r2bScaleRadius (1 / 4) η_r2W) K_fill ρ_c Φ_col` (ZERO `4096×` blowup!),
- `W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ {y | dist (r (B₀.disc.core x_pos)) (r y) < (1 / 10) * η_r2W (r (B₀.disc.core x_pos))}`! -/
theorem r2b_tight_given_strips_whitney
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius}
    (hη_1lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ dist x y)
    {K_obs K_fill : Set M} (hK_fill : IsClosed K_fill)
    {b_B b_A : FramedDiskBoundary M K_obs}
    (B₀ : SmoothCap4D b_B) (A₀ : SmoothCap4D b_A)
    (hB₀_small : HasControlDiameter r (chainControlRadius η_r2W 3 (by omega)) (Set.range B₀.disc.framing))
    (hA₀_small : HasControlDiameter r (chainControlRadius η_r2W 3 (by omega)) (Set.range A₀.disc.framing))
    (hB₀_half_disjK : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → B₀.disc.core u ∉ K_fill)
    (hA₀_half_disjK : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → A₀.disc.core u ∉ K_fill)
    {x_pos x_neg y_pos y_neg : ClosedD2}
    (hx_pos_half : ‖(x_pos : Euc 2)‖ < 1 / 2) (hx_neg_half : ‖(x_neg : Euc 2)‖ < 1 / 2)
    (hy_pos_half : ‖(y_pos : Euc 2)‖ < 1 / 2) (hy_neg_half : ‖(y_neg : Euc 2)‖ < 1 / 2)
    (hmeet_pos : B₀.disc.core x_pos = A₀.disc.core y_pos)
    (hmeet_neg : B₀.disc.core x_neg = A₀.disc.core y_neg)
    (hsign_pos : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) x_pos.1 y_pos.1 = 1)
    (hsign_neg : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) x_neg.1 y_neg.1 = -1)
    {Z_B Z_A : Set (Euc 2)}
    (hB_inj : Set.InjOn (discCoreMap4D B₀.disc) (Metric.ball (0 : Euc 2) (1 / 2) \ Z_B))
    (hA_inj : Set.InjOn (discCoreMap4D A₀.disc) (Metric.ball (0 : Euc 2) (1 / 2) \ Z_A))
    (hBA_only : ∀ u ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B,
      ∀ v ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A,
      discCoreMap4D B₀.disc u = discCoreMap4D A₀.disc v →
      (u = x_pos.1 ∧ v = y_pos.1) ∨ (u = x_neg.1 ∧ v = y_neg.1))
    -- Pre-routed smooth 2D strips on `B₀` and `A₀`
    (ΦB_raw ΦA_raw : Euc 2 ≃ₜ Euc 2)
    {εB εA : ℝ} (hεB0 : 0 < εB) (hεA0 : 0 < εA)
    (hΦB_cd : ContDiff ℝ ∞ ΦB_raw) (hΦB_inv : ContDiff ℝ ∞ ΦB_raw.symm)
    (hΦA_cd : ContDiff ℝ ∞ ΦA_raw) (hΦA_inv : ContDiff ℝ ∞ ΦA_raw.symm)
    (hΦB_0 : ΦB_raw (WithLp.toLp 2 ![0, 0]) = x_neg.1)
    (hΦB_1 : ΦB_raw (WithLp.toLp 2 ![1, 0]) = x_pos.1)
    (hΦA_0 : ΦA_raw (WithLp.toLp 2 ![0, 0]) = y_neg.1)
    (hΦA_1 : ΦA_raw (WithLp.toLp 2 ![1, 0]) = y_pos.1)
    (hStripB_raw : ∀ w : Euc 2, w 0 ∈ Set.Icc (-εB) (1 + εB) → |w 1| ≤ εB →
      ΦB_raw w ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B)
    (hStripA_raw : ∀ w : Euc 2, w 0 ∈ Set.Icc (-εA) (1 + εA) → |w 1| ≤ εA →
      ΦA_raw w ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A)
    -- Open Voronoi collar window containing the strip arcs
    {U_col : Set M} (hUcol_open : IsOpen U_col)
    (hUcol_disjK : Disjoint U_col K_fill)
    (hUcol_shell : ∀ y ∈ U_col,
      dist (r (B₀.disc.core x_pos)) (r y) < (1 / 10 : ℝ) * η_r2W (r (B₀.disc.core x_pos)))
    (hArcB_Ucol : ∀ s : ℝ, s ∈ Set.Icc (-εB) (1 + εB) →
      discCoreMap4D B₀.disc (ΦB_raw (WithLp.toLp 2 ![s, 0])) ∈ U_col)
    (hArcA_Ucol : ∀ s : ℝ, s ∈ Set.Icc (-εA) (1 + εA) →
      discCoreMap4D A₀.disc (ΦA_raw (WithLp.toLp 2 ![s, 0])) ∈ U_col)
    -- Continuous filling disc `D_seg` at `η_r1 = chainControlRadius η_r2W 3`
    (D_seg : C(ClosedD2, M))
    (hDseg_bdy : ∀ z : BoundaryS1, D_seg (boundaryS1ToD2 z) =
      whitneySegLoop B₀.disc.core A₀.disc.core x_pos x_neg y_pos y_neg hmeet_pos hmeet_neg z)
    (hDseg_disj : Disjoint (Set.range D_seg) K_fill)
    (hDseg_small : HasControlDiameter r (chainControlRadius η_r2W 3 (by omega)) (Set.range D_seg))
    -- Generic transversality probes
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C_pr : ℕ} {K_c : Fin C_pr → Set (Euc 1)} {curve : Fin C_pr → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ (φ_B φ_A : Euc 2 ≃ₜ Euc 2) (δ₀ ρ_c : ℝ) (Φ_col : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r (r2bScaleRadius (1 / 4) (by norm_num) η_r2W) K_fill ρ_c Φ_col),
      0 < δ₀ ∧ δ₀ < 1 / 4 ∧ 0 < ρ_c ∧ ρ_c < δ₀ / 2 ∧
      ContDiff ℝ ∞ φ_B ∧ ContDiff ℝ ∞ φ_B.symm ∧
      ContDiff ℝ ∞ φ_A ∧ ContDiff ℝ ∞ φ_A.symm ∧
      φ_B (WithLp.toLp 2 ![(-1 : ℝ), 0]) = x_neg.1 ∧
      φ_B (WithLp.toLp 2 ![(1 : ℝ), 0]) = x_pos.1 ∧
      φ_A (WithLp.toLp 2 ![(0 : ℝ), -1]) = y_neg.1 ∧
      φ_A (WithLp.toLp 2 ![(0 : ℝ), 1]) = y_pos.1 ∧
      (∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
        φ_B (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B) ∧
      (∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
        φ_A (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_col ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![s, t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s]))) ∧
      (∀ y ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D,
        dist (r (B₀.disc.core x_pos)) (r y) < (1 / 10 : ℝ) * η_r2W (r (B₀.disc.core x_pos))) ∧
      (∀ j : Fin B_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p u) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ c : Fin C_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ s ∈ K_c c, W.wCore p ≠ curve c s) := by
  classical
  let p₀ : M := B₀.disc.core x_pos
  let R : ℝ := η_r2W (r p₀)
  have hR_pos : 0 < R := η_r2W.pos (r p₀)
  have hr1_eq : chainControlRadius η_r2W 3 (by omega) (r p₀) = R / 12 := by
    rw [chainControlRadius_eq_div_of_one_lipschitz _ hη_1lip]; norm_num [R]
  -- Closed shell obstacle `K_shell := {y | (1 / 10) * R ≤ dist (r p₀) (r y)}`!
  let K_shell : Set M := {y : M | (1 / 10 : ℝ) * R ≤ dist (r p₀) (r y)}
  have hKshell_cl : IsClosed K_shell := isClosed_le continuous_const (continuous_const.dist hr)
  let K_tot : Set M := K_fill ∪ K_shell
  have hKtot_cl : IsClosed K_tot := hK_fill.union hKshell_cl
  let V_shell : Set M := {y : M | dist (r p₀) (r y) < (1 / 10 : ℝ) * R}
  have hB_shell : ∀ u : ClosedD2, B₀.disc.core u ∈ V_shell := fun u => by
    have h := hB₀_small p₀ (B₀.disc.range_core_subset ⟨x_pos, rfl⟩)
      (B₀.disc.core u) (B₀.disc.range_core_subset ⟨u, rfl⟩)
    rw [hr1_eq] at h; change dist (r p₀) (r (B₀.disc.core u)) < (1 / 10 : ℝ) * R; linarith
  have hA_shell : ∀ u : ClosedD2, A₀.disc.core u ∈ V_shell := fun u => by
    have h := hA₀_small p₀ (A₀.disc.range_core_subset ⟨y_pos, hmeet_pos.symm⟩)
      (A₀.disc.core u) (A₀.disc.range_core_subset ⟨u, rfl⟩)
    rw [hr1_eq] at h; change dist (r p₀) (r (A₀.disc.core u)) < (1 / 10 : ℝ) * R; linarith
  have hDseg_shell : ∀ y ∈ Set.range D_seg, y ∈ V_shell := fun y hy => by
    let zpos : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    have hp₀_D : p₀ ∈ Set.range D_seg := by
      refine ⟨boundaryS1ToD2 zpos, ?_⟩
      rw [hDseg_bdy zpos]
      change (if (0 : ℝ) ≤ (0 : ℝ) then B₀.disc.core (closedD2Seg x_pos x_neg ((1 - 1) / 2) _ _) else _) = p₀
      simp [closedD2Seg, p₀]
    have h := hDseg_small p₀ hp₀_D y hy
    rw [hr1_eq] at h; change dist (r p₀) (r y) < (1 / 10 : ℝ) * R; linarith
  -- Normalize strip orientation signs just as in `Close3_04A`
  let φB_pre : Euc 2 ≃ₜ Euc 2 := (r2bStripAffHomeo false false).trans ΦB_raw
  let φ_A : Euc 2 ≃ₜ Euc 2 := (r2bStripAffHomeo true false).trans ΦA_raw
  have hφBpre_cd : ContDiff ℝ ∞ φB_pre := hΦB_cd.comp (r2bStripAff_contDiff false false)
  have hφBpre_inv : ContDiff ℝ ∞ φB_pre.symm := (r2bStripAffInv_contDiff false false).comp hΦB_inv
  have hφA_cd : ContDiff ℝ ∞ φ_A := hΦA_cd.comp (r2bStripAff_contDiff true false)
  have hφA_inv : ContDiff ℝ ∞ φ_A.symm := (r2bStripAffInv_contDiff true false).comp hΦA_inv
  obtain ⟨ε_B0, hεB0_pm, hdetB0⟩ := stage3_const_sign_of_regular_plane_map φB_pre hφBpre_cd
    (r2b_homeo_bij_fderiv φB_pre hφBpre_cd hφBpre_inv)
  obtain ⟨ε_A0, hεA0_pm, hdetA0⟩ := stage3_const_sign_of_regular_plane_map φ_A hφA_cd
    (r2b_homeo_bij_fderiv φ_A hφA_cd hφA_inv)
  let needFlip : Bool := decide (ε_B0 * ε_A0 = -1)
  let φ_B : Euc 2 ≃ₜ Euc 2 := (r2bStripAffHomeo false needFlip).trans ΦB_raw
  have hφB_cd : ContDiff ℝ ∞ φ_B := hΦB_cd.comp (r2bStripAff_contDiff false needFlip)
  have hφB_inv : ContDiff ℝ ∞ φ_B.symm := (r2bStripAffInv_contDiff false needFlip).comp hΦB_inv
  have hφB_neg : φ_B (WithLp.toLp 2 ![(-1 : ℝ), 0]) = x_neg.1 := by
    change ΦB_raw (r2bStripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0])) = x_neg.1
    have h0 : r2bStripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0]) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [r2bStripAff]
    rw [h0]; exact hΦB_0
  have hφB_pos : φ_B (WithLp.toLp 2 ![(1 : ℝ), 0]) = x_pos.1 := by
    change ΦB_raw (r2bStripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0])) = x_pos.1
    have h0 : r2bStripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [r2bStripAff]
    rw [h0]; exact hΦB_1
  have hφA_neg : φ_A (WithLp.toLp 2 ![(0 : ℝ), -1]) = y_neg.1 := by
    change ΦA_raw (r2bStripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1])) = y_neg.1
    have h0 : r2bStripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1]) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [r2bStripAff]
    rw [h0]; exact hΦA_0
  have hφA_pos : φ_A (WithLp.toLp 2 ![(0 : ℝ), 1]) = y_pos.1 := by
    change ΦA_raw (r2bStripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1])) = y_pos.1
    have h0 : r2bStripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [r2bStripAff]
    rw [h0]; exact hΦA_1
  let δ₀ : ℝ := min (min εB εA) (1 / 8)
  have hδ₀0 : 0 < δ₀ := lt_min (lt_min hεB0 hεA0) (by norm_num)
  have hδ₀_lt : δ₀ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ₀_B : δ₀ ≤ εB := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_A : δ₀ ≤ εA := (min_le_left _ _).trans (min_le_right _ _)
  have hStripB_mem : ∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
      φ_B (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B := by
    intro s t hs ht
    have hs' := abs_le.mp hs
    refine hStripB_raw (r2bStripAff false needFlip (WithLp.toLp 2 ![s, t])) ?_ ?_
    · cases needFlip <;> refine ⟨by change -εB ≤ (s + 1) / 2; linarith,
        by change (s + 1) / 2 ≤ 1 + εB; linarith⟩
    · cases needFlip
      · simpa [r2bStripAff] using ht.trans hδ₀_B
      · simpa [r2bStripAff, abs_neg] using ht.trans hδ₀_B
  have hStripA_mem : ∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
      φ_A (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A := by
    intro t s hs ht
    have hs' := abs_le.mp hs
    exact hStripA_raw (r2bStripAff true false (WithLp.toLp 2 ![t, s]))
      ⟨by change -εA ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + εA; linarith⟩
      (by simpa [r2bStripAff] using ht.trans hδ₀_A)
  -- Build 4D strip maps `f_A`, `f_B` and collar chart `Φ_col` inside `U_col`!
  let f_A : Euc4 → M := fun z => B₀.disc.extMap (euc2ProdToEuc4 (φ_B (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  let f_B : Euc4 → M := fun z => A₀.disc.extMap (euc2ProdToEuc4 (φ_A (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hfA_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_A :=
    B₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hφB_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hfB_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B :=
    A₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hφA_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hlift_bij : ∀ (ψ : Euc 2 ≃ₜ Euc 2) (hψ : ContDiff ℝ ∞ ψ) (hψi : ContDiff ℝ ∞ ψ.symm)
      (z : Euc4), Function.Bijective (fderiv ℝ (fun w : Euc4 =>
        euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)) z) := by
    intro ψ hψ hψi z
    let F : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    let G : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ.symm (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hF : ContDiff ℝ ∞ F := euc2ProdToEuc4CLM.contDiff.comp ((hψ.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hG : ContDiff ℝ ∞ G := euc2ProdToEuc4CLM.contDiff.comp ((hψi.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hc := fderiv_comp z (hG.differentiable (by simp) (F z)) (hF.differentiable (by simp) z)
    have hFG : G ∘ F = id := funext fun w => by
      dsimp only [Function.comp_def, G, F, id_eq]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hFG, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hnorm_v_le1 : ∀ z : Euc4, |z 2| < δ₀ → |z 3| < δ₀ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := fun z h2 h3 => by
    have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = |z 2| ^ 2 + |z 3| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    nlinarith [abs_nonneg (z 2), abs_nonneg (z 3), norm_nonneg (euc4ToEuc2Prod z).2, h2.trans hδ₀_lt, h3.trans hδ₀_lt]
  have hfA_bij : ∀ z, |z 0| < 1 + δ₀ → |z 1| < δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_A z) ∘ f_A) z) := by
    intro z h0 h1 h2 h3
    have hmem := (hStripB_mem (z 0) (z 1) h0.le h1.le).1
    have hu1 : ‖φ_B (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle := (⟨φ_B (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp B₀.disc.contMDiff_extMap.contMDiffAt (B₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp ((hφB_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable (by simp) z)
      (hlift_bij φ_B hφB_cd hφB_inv z)
  have hfB_bij : ∀ z, |z 0| < δ₀ → |z 1| < 1 + δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := by
    intro z h0 h1 h2 h3
    have hmem := (hStripA_mem (z 0) (z 1) h1.le h0.le).1
    have hu1 : ‖φ_A (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle := (⟨φ_A (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp A₀.disc.contMDiff_extMap.contMDiffAt (A₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp ((hφA_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable (by simp) z)
      (hlift_bij φ_A hφA_cd hφA_inv z)
  have hfA_core_eq : (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])) =
      discCoreMap4D B₀.disc ∘ φ_B := by funext p; dsimp only [f_A, Function.comp_def, discCoreMap4D]; congr 1
  have hfB_core_eq : (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])) =
      discCoreMap4D A₀.disc ∘ φ_A := by funext q; dsimp only [f_B, Function.comp_def, discCoreMap4D]; congr 1
  have hdetB_eq : ∀ p : Euc 2,
      (if 0 < LinearMap.det (fderiv ℝ (φ_B : Euc 2 → Euc 2) p).toLinearMap then (1 : ℤ) else -1) = ε_A0 := by
    have hflip_rel : (φ_B : Euc 2 → Euc 2) = (φB_pre : Euc 2 → Euc 2) ∘ (r2bFlipCLE needFlip : Euc 2 → Euc 2) := by
      funext p
      change ΦB_raw (r2bStripAff false needFlip p) = ΦB_raw (r2bStripAff false false (r2bFlipCLE needFlip p))
      congr 1; cases needFlip <;> ext i <;> fin_cases i <;> simp [r2bStripAff, r2bFlipCLE]
    intro p; rw [hflip_rel]
    have hchain := fderiv_comp p (hφBpre_cd.differentiable (by simp) (r2bFlipCLE needFlip p))
      (r2bFlipCLE needFlip).differentiableAt
    have hdet_mul : LinearMap.det (fderiv ℝ ((φB_pre : Euc 2 → Euc 2) ∘ (r2bFlipCLE needFlip : Euc 2 → Euc 2)) p).toLinearMap =
        LinearMap.det (fderiv ℝ (φB_pre : Euc 2 → Euc 2) (r2bFlipCLE needFlip p)).toLinearMap *
          LinearMap.det (fderiv ℝ (r2bFlipCLE needFlip : Euc 2 → Euc 2) p).toLinearMap := by
      rw [hchain]; exact LinearMap.det_comp _ _
    have hdet_fl : LinearMap.det (fderiv ℝ (r2bFlipCLE needFlip : Euc 2 → Euc 2) p).toLinearMap = if needFlip then -1 else 1 := by
      rw [(r2bFlipCLE needFlip).hasFDerivAt.fderiv]
      let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
      cases needFlip <;> simp [B, r2bFlipCLE, LinearMap.toMatrix_apply]
    set dB : ℝ := LinearMap.det (fderiv ℝ (φB_pre : Euc 2 → Euc 2) (r2bFlipCLE needFlip p)).toLinearMap
    have hdB_ne : dB ≠ 0 := det_ne_zero_of_bijective_euc2
      (r2b_homeo_bij_fderiv φB_pre hφBpre_cd hφBpre_inv (r2bFlipCLE needFlip p))
    have hdB_sgn : (if 0 < dB then (1 : ℤ) else -1) = ε_B0 := hdetB0 (r2bFlipCLE needFlip p)
    rw [hdet_mul, hdet_fl]
    rcases hεB0_pm with hB1 | hB1 <;> rcases hεA0_pm with hA1 | hA1
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by by_contra hle; push Not at hle; rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one, ite_eq_left hpos]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by by_contra hle; push Not at hle; rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_right (show ¬ (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by
        rcases lt_or_gt_of_ne hdB_ne with hlt | hgt
        · exact hlt
        · rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_left (show (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by
        rcases lt_or_gt_of_ne hdB_ne with hlt | hgt
        · exact hlt
        · rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one, ite_eq_right (not_lt.mpr hneg.le)]
  have hBcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D B₀.disc) :=
    B₀.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hAcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D A₀.disc) :=
    A₀.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsign_trans : ∀ (p q : Euc 2),
      discCoreMap4D B₀.disc (φ_B p) = discCoreMap4D A₀.disc (φ_A q) →
      manifoldTransverseSign4D orient (discCoreMap4D B₀.disc ∘ φ_B) (discCoreMap4D A₀.disc ∘ φ_A) p q =
        manifoldTransverseSign4D orient (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) (φ_B p) (φ_A q) := by
    intro p q heq
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (r2b_chart_diff_2d hBcore_sm (φ_B p))
        (hφB_cd.differentiable (by simp) p)
        (det_ne_zero_of_bijective_euc2 (r2b_homeo_bij_fderiv φ_B hφB_cd hφB_inv p)), hdetB_eq p]
    have hsw1 : manifoldTransverseSign4D orient (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc ∘ φ_A) (φ_B p) q =
        manifoldTransverseSign4D orient (discCoreMap4D A₀.disc ∘ φ_A) (discCoreMap4D B₀.disc) q (φ_B p) :=
      (manifoldTransverseSign4D_swap orient (show discCoreMap4D B₀.disc (φ_B p) = (discCoreMap4D A₀.disc ∘ φ_A) q from heq)).symm
    rw [hsw1, manifoldTransverseSign4D_comp_diffeo_left orient (r2b_chart_diff_2d hAcore_sm (φ_A q))
        (hφA_cd.differentiable (by simp) q)
        (det_ne_zero_of_bijective_euc2 (r2b_homeo_bij_fderiv φ_A hφA_cd hφA_inv q)),
      hdetA0 q, manifoldTransverseSign4D_swap orient heq]
    rcases hεA0_pm with hA | hA <;> simp [hA]
  have hfA_ev : ∀ s t : ℝ, f_A (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) =
      discCoreMap4D B₀.disc (φ_B (WithLp.toLp 2 ![s, t])) := fun s t =>
    congrFun hfA_core_eq (WithLp.toLp 2 ![s, t])
  have hfB_ev : ∀ t s : ℝ, f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) =
      discCoreMap4D A₀.disc (φ_A (WithLp.toLp 2 ![t, s])) := fun t s =>
    congrFun hfB_core_eq (WithLp.toLp 2 ![t, s])
  have hmeet_neg4 : f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
    rw [hfA_ev, hfB_ev, hφB_neg, hφA_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg
  have hmeet_pos4 : f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
    rw [hfA_ev, hfB_ev, hφB_pos, hφA_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos
  obtain ⟨ρ_c, Φ_col, hρc0, hρc_lt, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U, hΦ_F, hΦ_G⟩ :=
    exists_whitney_circle_collar_chart_4d orient hUcol_open hδ₀0 hδ₀_lt
      hfA_sm.contMDiffOn hfB_sm.contMDiffOn hfA_bij hfB_bij hmeet_neg4 hmeet_pos4
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        rw [hfA_ev s₁ 0, hfA_ev s₂ 0] at hEq
        have hφeq := hB_inj
          (hStripB_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
          (hStripB_mem s₂ 0 (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 0) (φ_B.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        rw [hfB_ev 0 s₁, hfB_ev 0 s₂] at hEq
        have hφeq := hA_inj
          (hStripA_mem 0 s₁ (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
          (hStripA_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 1) (φ_A.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        rw [hfA_ev s₁ 0, hfB_ev 0 s₂] at hEq
        rcases hBA_only _
            (hStripB_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
            _ (hStripA_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
            hEq with ⟨hB, hA⟩ | ⟨hB, hA⟩
        · right; rw [← hφB_pos] at hB; rw [← hφA_pos] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_B.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_A.injective hA)⟩
        · left; rw [← hφB_neg] at hB; rw [← hφA_neg] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_B.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_A.injective hA)⟩)
      (fun s hs => by
        rw [hfA_ev s 0]
        have harg : r2bStripAff false needFlip (WithLp.toLp 2 ![s, 0]) = WithLp.toLp 2 ![(s + 1) / 2, 0] := by
          cases needFlip <;> ext i <;> fin_cases i <;> simp [r2bStripAff]
        change discCoreMap4D B₀.disc (ΦB_raw (r2bStripAff false needFlip (WithLp.toLp 2 ![s, 0]))) ∈ U_col
        rw [harg]
        exact hArcB_Ucol ((s + 1) / 2) ⟨by linarith [hs.1, hδ₀_B], by linarith [hs.2, hδ₀_B]⟩)
      (fun s hs => by
        rw [hfB_ev 0 s]
        have harg : r2bStripAff true false (WithLp.toLp 2 ![0, s]) = WithLp.toLp 2 ![(s + 1) / 2, 0] := by
          ext i; fin_cases i <;> simp [r2bStripAff]
        change discCoreMap4D A₀.disc (ΦA_raw (r2bStripAff true false (WithLp.toLp 2 ![0, s]))) ∈ U_col
        rw [harg]
        exact hArcA_Ucol ((s + 1) / 2) ⟨by linarith [hs.1, hδ₀_A], by linarith [hs.2, hδ₀_A]⟩)
      (by
        rw [hfA_core_eq, hfB_core_eq, hsign_trans _ _ (by rw [hφB_pos, hφA_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos),
          hφB_pos, hφA_pos]; exact hsign_pos)
      (by
        rw [hfA_core_eq, hfB_core_eq, hsign_trans _ _ (by rw [hφB_neg, hφA_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg),
          hφB_neg, hφA_neg]; exact hsign_neg)
  -- Build convex boundary homotopy in `ball 0 (1/2)` (which lands in `V_shell ∩ K_fillᶜ`!)
  let refl2 : ClosedD2 → ClosedD2 := fun w =>
    ⟨WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1] : Euc 2)‖ ^ 2 = ‖(w.1 : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      nlinarith [mem_closedBall_zero_iff.mp w.2, norm_nonneg (WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1] : Euc 2),
        norm_nonneg (w.1 : Euc 2)]⟩
  have hrefl2_cont : Continuous refl2 :=
    Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).neg)) _
  let D_seg_r : C(ClosedD2, M) := ⟨fun w => D_seg (refl2 w), D_seg.continuous.comp hrefl2_cont⟩
  have hDsegr_sub : Set.range D_seg_r ⊆ Set.range D_seg := by rintro _ ⟨w, rfl⟩; exact ⟨refl2 w, rfl⟩
  let γ_col : C(BoundaryS1, M) :=
    ⟨fun z => Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0]),
      hΦ_sm.continuousOn.comp_continuous
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp close3ParabLensBdryParam_continuous
          · exact continuous_const))
        (fun z => Metric.self_subset_thickening hρc0 _
          ⟨rfl, rfl, (close3ParabLensBdryParam_mem z).1, (close3ParabLensBdryParam_mem z).2⟩)⟩
  let H_hom_fun : unitInterval × BoundaryS1 → M := fun p =>
    let s : ℝ := p.1
    let z : BoundaryS1 := p.2
    let x0 : ℝ := (z.1 : Euc 2) 0
    let tseg : ℝ := (1 - x0) / 2
    if 0 ≤ (z.1 : Euc 2) 1 then
      discCoreMap4D A₀.disc ((1 - s) • φ_A (WithLp.toLp 2 ![0, x0]) +
        s • ((1 - tseg) • y_pos.1 + tseg • y_neg.1))
    else
      discCoreMap4D B₀.disc ((1 - s) • φ_B (WithLp.toLp 2 ![x0, 0]) +
        s • ((1 - tseg) • x_pos.1 + tseg • x_neg.1))
  have hHhom_cont : Continuous H_hom_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | 0 ≤ (p.2.1 : Euc 2) 1}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | (p.2.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hz1_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hs_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have htop_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D A₀.disc ((1 - (p.1 : ℝ)) • φ_A (WithLp.toLp 2 ![0, (p.2.1 : Euc 2) 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • y_neg.1))) :=
      hAcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_A.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact hz0_c])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hbot_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D B₀.disc ((1 - (p.1 : ℝ)) • φ_B (WithLp.toLp 2 ![(p.2.1 : Euc 2) 0, 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • x_neg.1))) :=
      hBcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_B.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact hz0_c; exact continuous_const])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hz1_c) (isClosed_le hz1_c continuous_const)
    · exact htop_c.continuousOn.congr fun p hp => by dsimp only [H_hom_fun]; exact ite_eq_left hp
    · exact hbot_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]
        by_cases h1 : 0 ≤ (p.2.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (p.2.1 : Euc 2) 1 = 0 := le_antisymm hp h1
          have hsq : (p.2.1 : Euc 2) 0 ^ 2 + (p.2.1 : Euc 2) 1 ^ 2 = 1 := by
            have h2 : ‖(p.2.1 : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 p.2]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          rcases sq_eq_one_iff.mp (by linarith : (p.2.1 : Euc 2) 0 ^ 2 = 1) with hx1 | hx1
          · simp only [hx1, sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, hφA_pos, hφB_pos]
            rw [← add_smul, sub_add_cancel, one_smul, ← add_smul, sub_add_cancel, one_smul,
              discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos.symm
          · simp only [hx1, sub_neg_eq_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num, sub_self,
              zero_smul, one_smul, zero_add, hφA_neg, hφB_neg]
            rw [← add_smul, sub_add_cancel, one_smul, ← add_smul, sub_add_cancel, one_smul,
              discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg.symm
        · exact ite_eq_right h1
  let H_hom : C(unitInterval × BoundaryS1, M) := ⟨H_hom_fun, hHhom_cont⟩
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_col z := fun z => by
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    change H_hom_fun (0, z) = Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0])
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hG := hΦ_G 0 ((z.1 : Euc 2) 0) (by linarith) (by simp; positivity)
      have hpb : parabSheetG (WithLp.toLp 2 ![(0 : ℝ), (z.1 : Euc 2) 0]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetG, close3ParabLensBdryParam, hz1]
      rw [← hpb, hG]; exact (congrFun hfB_core_eq (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])).symm
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hF := hΦ_F ((z.1 : Euc 2) 0) 0 (by linarith) (by simp; positivity)
      have hpb : parabSheetF (WithLp.toLp 2 ![(z.1 : Euc 2) 0, (0 : ℝ)]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetF, close3ParabLensBdryParam, hz1]
      rw [← hpb, hF]; exact (congrFun hfA_core_eq (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])).symm
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_seg_r (boundaryS1ToD2 z) := fun z => by
    let zr : BoundaryS1 := ⟨(refl2 (boundaryS1ToD2 z)).1, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)‖ ^ 2 = ‖(z.1 : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      rw [norm_eq_one_of_boundaryS1 z] at hsq
      change ‖(WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)‖ = 1
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)]⟩
    have hD_eq : D_seg_r (boundaryS1ToD2 z) =
        whitneySegLoop B₀.disc.core A₀.disc.core x_pos x_neg y_pos y_neg hmeet_pos hmeet_neg zr := hDseg_bdy zr
    rw [hD_eq]
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    have hzr0 : (zr.1 : Euc 2) 0 = (z.1 : Euc 2) 0 := rfl
    have hzr1 : (zr.1 : Euc 2) 1 = -(z.1 : Euc 2) 1 := rfl
    change H_hom_fun (1, z) = _
    dsimp only [H_hom_fun, whitneySegLoop, ContinuousMap.coe_mk]
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, hzr0, hzr1]
    by_cases hz1 : 0 ≤ (z.1 : Euc 2) 1
    · rw [ite_eq_left hz1]
      by_cases hz1_0 : (z.1 : Euc 2) 1 = 0
      · have hsq : (z.1 : Euc 2) 0 ^ 2 + (z.1 : Euc 2) 1 ^ 2 = 1 := by
          have h2 : ‖(z.1 : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
        rw [hz1_0] at hsq
        rw [ite_eq_left (by linarith : (0 : ℝ) ≤ -(z.1 : Euc 2) 1)]
        rcases sq_eq_one_iff.mp (by linarith : (z.1 : Euc 2) 0 ^ 2 = 1) with hx1 | hx1
        · simp only [hx1, closedD2Seg, sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
          rw [discCoreMap4D_eq_core]; exact hmeet_pos.symm
        · simp only [hx1, closedD2Seg, sub_neg_eq_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num,
            sub_self, zero_smul, one_smul, zero_add]
          rw [discCoreMap4D_eq_core]; exact hmeet_neg.symm
      · rw [ite_eq_right (by linarith [lt_of_le_of_ne hz1 (Ne.symm hz1_0)] : ¬ (0 : ℝ) ≤ -(z.1 : Euc 2) 1)]
        exact discCoreMap4D_eq_core A₀.disc (closedD2Seg y_pos y_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
    · rw [ite_eq_right hz1, ite_eq_left (by linarith)]
      exact discCoreMap4D_eq_core B₀.disc (closedD2Seg x_pos x_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
  have hHhom_sub : Set.range H_hom ⊆ V_shell ∩ K_fillᶜ := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hconv : ∀ (t a b c : ℝ), 0 ≤ t → t ≤ 1 → a < c → b < c →
        (1 - t) * a + t * b < c := fun t a b c ht0' ht1' ha hb => by
      by_cases ht : t = 0
      · rw [ht]; linarith
      · nlinarith [lt_of_le_of_ne ht0' (Ne.symm ht)]
    change H_hom_fun (s, z) ∈ V_shell ∩ K_fillᶜ
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · have h1 : ‖φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hStripA_mem 0 ((z.1 : Euc 2) 0) (by linarith) (by simp [hδ₀0.le])).1
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖y_pos.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖y_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < 1 / 2 := hconv _ _ _ _ ht0 ht1 hy_pos_half hy_neg_half
      have h3 : ‖(1 - (s : ℝ)) • φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_A (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • y_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • y_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < 1 / 2 := hconv _ _ _ _ hs0 hs1 h1 h2
      let v : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core A₀.disc v]
      exact ⟨hA_shell v, hA₀_half_disjK v h3⟩
    · have h1 : ‖φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hStripB_mem ((z.1 : Euc 2) 0) 0 (by linarith) (by simp [hδ₀0.le])).1
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖x_pos.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖x_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < 1 / 2 := hconv _ _ _ _ ht0 ht1 hx_pos_half hx_neg_half
      have h3 : ‖(1 - (s : ℝ)) • φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_B (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • x_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • x_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < 1 / 2 := hconv _ _ _ _ hs0 hs1 h1 h2
      let u : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core B₀.disc u]
      exact ⟨hB_shell u, hB₀_half_disjK u h3⟩
  obtain ⟨D_bdry, hDbdry_bdy, hDbdry_sub⟩ := swarm_glue_disc_and_boundary_homotopy D_seg_r γ_col H_hom hH0 hH1
  have hDbdry_in_shell : ∀ y ∈ Set.range D_bdry, y ∈ V_shell ∧ y ∉ K_fill := by
    rintro _ ⟨w, rfl⟩
    rcases hDbdry_sub w with h1 | h2
    · exact ⟨hDseg_shell _ (hDsegr_sub h1), Set.disjoint_left.mp hDseg_disj (hDsegr_sub h1)⟩
    · exact hHhom_sub h2
  have hDbdry_disj_tot : Disjoint (Set.range D_bdry) K_tot := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hK with hKf | hKs
    · exact (hDbdry_in_shell y hy).2 hKf
    · exact not_lt_of_ge hKs (show dist (r p₀) (r y) < (1 / 10 : ℝ) * R from (hDbdry_in_shell y hy).1)
  have hΦ_disj_tot : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_tot := by
    rw [Set.disjoint_left]; intro y hy hK
    have hyU : y ∈ U_col := hΦ_U hy
    rcases hK with hKf | hKs
    · exact Set.disjoint_left.mp hUcol_disjK hyU hKf
    · exact not_lt_of_ge hKs (hUcol_shell y hyU)
  -- Invoke `exists_close3_framed_whitney_disc_of_bdry_fill` with constant control radii + `K_tot`!
  let δ₀_c := r2bConstRadius (R / 4) (by positivity)
  let δ₁_c := r2bConstRadius (2 * R) (by positivity)
  let δ₂_c := r2bConstRadius (16 * R) (by positivity)
  let δ₃_c := r2bConstRadius (128 * R) (by positivity)
  have hshell_diam : ∀ {S : Set M}, (∀ y ∈ S, y ∈ V_shell) → HasControlDiameter r δ₀_c S := by
    intro S hS x hx y hy
    have htri := dist_triangle (r x) (r p₀) (r y)
    rw [dist_comm (r x) (r p₀)] at htri
    have hx' : dist (r p₀) (r x) < (1 / 10 : ℝ) * R := hS x hx
    have hy' : dist (r p₀) (r y) < (1 / 10 : ℝ) * R := hS y hy
    change dist (r x) (r y) < R / 4; linarith
  have h12 : ∀ t, δ₀_c t ≤ chainControlRadius δ₁_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (R / 4) (by positivity) t
    have heq : 8 * (R / 4) = 2 * R := by ring
    simpa [δ₀_c, δ₁_c, r2bConstRadius, heq] using h.ge
  have h23 : ∀ t, δ₁_c t ≤ chainControlRadius δ₂_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (2 * R) (by positivity) t
    have heq : 8 * (2 * R) = 16 * R := by ring
    simpa [δ₁_c, δ₂_c, r2bConstRadius, heq] using h.ge
  have h34 : ∀ t, δ₂_c t ≤ chainControlRadius δ₃_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (16 * R) (by positivity) t
    have heq : 8 * (16 * R) = 128 * R := by ring
    simpa [δ₂_c, δ₃_c, r2bConstRadius, heq] using h.ge
  obtain ⟨W_raw, hW_surf, hW_pts, hW_cur⟩ :=
    exists_close3_framed_whitney_disc_of_bdry_fill hr (fun _ => le_rfl) h12
      (fun t => (h12 t).trans (chainControlRadius_le_self _ (by omega) t)) h23 h34
      hKtot_cl hρc0 (by linarith) hΦ_sm hΦ_inj hΦ_bij
      (hshell_diam fun y hy => hUcol_shell y (hΦ_U hy)) hΦ_disj_tot
      hsurf_sm hP_fin hKc_cpt hcurve_sm D_bdry hDbdry_bdy hDbdry_disj_tot
      (hshell_diam fun y hy => (hDbdry_in_shell y hy).1)
  have hW_in_shell : ∀ y ∈ W_raw.Ψ_W '' Metric.thickening W_raw.r_W parabLens4D,
      dist (r p₀) (r y) < (1 / 10 : ℝ) * R := fun y hy => by
    by_contra hge; push Not at hge
    exact Set.disjoint_left.mp W_raw.disj_K hy (Or.inr hge)
  let W : FramedWhitneyDiscOnCollar4D r (r2bScaleRadius (1 / 4) (by norm_num) η_r2W) K_fill ρ_c Φ_col :=
    r2b_repackage_whitney_disc W_raw subset_union_left
      (r2b_hasControlDiameter_quarter_of_tenth hη_1lip hW_in_shell)
  exact ⟨φ_B, φ_A, δ₀, ρ_c, Φ_col, W, hδ₀0, hδ₀_lt, hρc0, hρc_lt,
    hφB_cd, hφB_inv, hφA_cd, hφA_inv, hφB_neg, hφB_pos, hφA_neg, hφA_pos,
    hStripB_mem, hStripA_mem, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U,
    fun s t hs ht => (hΦ_F s t hs ht).trans (congrFun hfA_core_eq (WithLp.toLp 2 ![s, t])),
    fun t s hs ht => (hΦ_G t s hs ht).trans (congrFun hfB_core_eq (WithLp.toLp 2 ![t, s])),
    hW_in_shell, hW_surf, hW_pts, hW_cur⟩

end TightGivenStripsWhitney

/-! ## Section 4: Tight Re-Smoothing of Tubed Whitney Discs (Zero Blowup!) -/

section ResmoothTubedWhitney

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Zero-Blowup Re-Smoothing of a Tubed Whitney Core (`r2b_resmooth_tubed_whitney_tight`)**:
Given ANY collar chart `Φ_col` avoiding closed `K_full` inside
`{y | dist (r p₀) (r y) < (3 / 10) * η_r2W (r p₀)}` and ANY continuous tubed Whitney core
`f_core : Euc 2 → M` on `parabLens2D` matching `Φ_col ∘ (0, ·, ·, 0)` on `parabLensBdry2D`,
avoiding `K_full`, and staying inside `{y | dist (r p₀) (r y) < (3 / 10) * η_r2W (r p₀)}`,
re-smooths `f_core` via `close3_lens_to_bdry_fill` + `exists_close3_framed_whitney_disc_of_bdry_fill`
into a brand-new regular, globally self-transverse, `surf`-transverse
`W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_c Φ_col`! -/
theorem r2b_resmooth_tubed_whitney_tight
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius}
    (hη_1lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ dist x y)
    {p₀ : M}
    {K_full : Set M} (hK_full : IsClosed K_full)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (3 / 10 : ℝ) * η_r2W (r p₀))
    {f_core : Euc 2 → M}
    (hf_cont : ContinuousOn f_core parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (3 / 10 : ℝ) * η_r2W (r p₀))
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C_pr : ℕ} {K_c : Fin C_pr → Set (Euc 1)} {curve : Fin C_pr → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_c Φ_col,
      (∀ y ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D,
        dist (r p₀) (r y) < (3 / 10 : ℝ) * η_r2W (r p₀)) ∧
      (∀ j : Fin B_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p u) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ c : Fin C_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ s ∈ K_c c, W.wCore p ≠ curve c s) := by
  let R : ℝ := η_r2W (r p₀)
  have hR_pos : 0 < R := η_r2W.pos (r p₀)
  let K_shell : Set M := {y : M | (3 / 10 : ℝ) * R ≤ dist (r p₀) (r y)}
  have hKtot_cl : IsClosed (K_full ∪ K_shell) :=
    hK_full.union (isClosed_le continuous_const (continuous_const.dist hr))
  obtain ⟨D_bdry, hDbdry_bdy, hDbdry_sub⟩ := close3_lens_to_bdry_fill hf_cont hf_bdry
  have hDbdry_shell : ∀ y ∈ Set.range D_bdry, dist (r p₀) (r y) < (3 / 10 : ℝ) * R := by
    intro y hy; rcases hDbdry_sub hy with ⟨p, hp, rfl⟩; exact hf_shell p hp
  have hDbdry_disj : Disjoint (Set.range D_bdry) (K_full ∪ K_shell) := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hK with hKf | hKs
    · exact Set.disjoint_left.mp hf_disj (hDbdry_sub hy) hKf
    · exact not_lt_of_ge hKs (hDbdry_shell y hy)
  have hΦ_disj_tot : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_full ∪ K_shell) := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hK with hKf | hKs
    · exact Set.disjoint_left.mp hΦ_disj hy hKf
    · exact not_lt_of_ge hKs (hΦ_shell y hy)
  let δ₀_c := r2bConstRadius R hR_pos
  let δ₁_c := r2bConstRadius (8 * R) (by positivity)
  let δ₂_c := r2bConstRadius (64 * R) (by positivity)
  let δ₃_c := r2bConstRadius (512 * R) (by positivity)
  have hshell_diam : ∀ {S : Set M},
      (∀ y ∈ S, dist (r p₀) (r y) < (3 / 10 : ℝ) * R) → HasControlDiameter r δ₀_c S := by
    intro S hS x hx y hy
    have htri := dist_triangle (r x) (r p₀) (r y)
    rw [dist_comm (r x) (r p₀)] at htri
    change dist (r x) (r y) < R; linarith [hS x hx, hS y hy]
  have h12 : ∀ t, δ₀_c t ≤ chainControlRadius δ₁_c 2 (by omega) t := fun t => by
    simpa [δ₀_c, δ₁_c, r2bConstRadius] using (r2bConstRadius_chain2_eq R hR_pos t).ge
  have h23 : ∀ t, δ₁_c t ≤ chainControlRadius δ₂_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (8 * R) (by positivity) t
    have heq : 8 * (8 * R) = 64 * R := by ring
    simpa [δ₁_c, δ₂_c, r2bConstRadius, heq] using h.ge
  have h34 : ∀ t, δ₂_c t ≤ chainControlRadius δ₃_c 2 (by omega) t := fun t => by
    have h := r2bConstRadius_chain2_eq (64 * R) (by positivity) t
    have heq : 8 * (64 * R) = 512 * R := by ring
    simpa [δ₂_c, δ₃_c, r2bConstRadius, heq] using h.ge
  obtain ⟨W_raw, hW_surf, hW_pts, hW_cur⟩ :=
    exists_close3_framed_whitney_disc_of_bdry_fill hr (fun _ => le_rfl) h12
      (fun t => (h12 t).trans (chainControlRadius_le_self _ (by omega) t)) h23 h34
      hKtot_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (hshell_diam hΦ_shell) hΦ_disj_tot
      hsurf_sm hP_fin hKc_cpt hcurve_sm D_bdry hDbdry_bdy hDbdry_disj (hshell_diam hDbdry_shell)
  have hW_in_shell : ∀ y ∈ W_raw.Ψ_W '' Metric.thickening W_raw.r_W parabLens4D,
      dist (r p₀) (r y) < (3 / 10 : ℝ) * R := fun y hy => by
    by_contra hge; push Not at hge
    exact Set.disjoint_left.mp W_raw.disj_K hy (Or.inr hge)
  exact ⟨r2b_repackage_whitney_disc W_raw subset_union_left
      (r2b_hasControlDiameter_of_three_tenths hη_1lip hW_in_shell),
    hW_in_shell, hW_surf, hW_pts, hW_cur⟩

end ResmoothTubedWhitney

#print axioms r2b_hasControlDiameter_of_shell_ball
#print axioms r2b_voronoi_open_sep
#print axioms r2b_tight_given_strips_whitney
#print axioms r2b_resmooth_tubed_whitney_tight

end Poincare4DModern.Core
