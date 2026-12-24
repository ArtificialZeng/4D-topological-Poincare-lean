import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A0_TrimTorusAndSeamStrip4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B2B1: Disc-Wide Seam Transition Chart
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B1_SeamTransitionChart4D`)

Constructs the canonical `C^∞` chart transition `Φ_tr := (F_base)⁻¹ ∘ torusMap j ∘ s31cMerTubeChart4D isB`
on an open neighborhood `W_tr ⊆ Euc4` of the **entire compact 2-disc**
`K_disc := {euc2ProdToEuc4 (!₂[s31cMerTubeSeamAlpha, 0], v) | ‖v‖ ≤ 1}`:

1. Exact identity on the entire closed 2-disc:
   `Φ_tr (!₂[α_seam, 0], v) = (u_seam, v)` for ALL `‖v‖ ≤ 1` (`hseam_glue`).
2. Exact block-triangular `4 × 4` Jacobian at every `v ∈ ClosedD2`:
   - `fderiv ℝ Φ_tr (α_seam, 0, v) (0, dv) = (0, dv)` for all `dv ∈ Euc 2`;
   - Top-left `2 × 2` block `M_u v : Euc 2 →L[ℝ] Euc 2` is bijective for ALL `v ∈ ClosedD2`
     (hence `û ↦ M_u û` is smoothly null-homotopic on `ClosedD2` to the constant matrix `M_u 0`
     via `s ↦ M_u ((1 - s) • û)` — zero winding-number obstruction!);
   - Along the `ψ`-tangent direction `(0, 1)`, `inner ℝ (M_u v e₁) z_seam = 0` identically;
   - Along the `+α` exit direction `(1, 0)`, `0 < inner ℝ (M_u v e₀) z_seam` strictly for ALL
     `v ∈ ClosedD2` (including `‖v‖ = 1`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Seam Point, Smooth Seam Curve `s31cSeamAlphaOfPsi`, and Outward `Q < 1/16` -/

section SeamCurveHelpers

/-- The seam point `(θ_s, φ_s) := s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0` on `torusPuncturedBdry`. -/
def s31cMerTubeSeamPt (isB : Bool) : torusPuncturedBdry :=
  ⟨(⟨(s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).1,
      mem_sphere_zero_iff_norm.mpr (by
        cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩,
    ⟨(s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).2,
      mem_sphere_zero_iff_norm.mpr (by
        cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩),
   by
     change ‖(s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).1 - torusBaseE0‖ ^ 2 +
       ‖(s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).2 - torusBaseE0‖ ^ 2 = 1 / 16
     cases isB <;> simp [s31cMerTubeTorusPt, rotAngle2D_zero, s31cMerTubeSeamAlpha_dist_sq]⟩

/-- Smooth local seam curve `ψ ↦ α(ψ)` solving `‖rot(α)(-e₀) - e₀‖² + ‖rot(ψ)e₀ - e₀‖² = 1/16`
with `α(0) = s31cMerTubeSeamAlpha` and `α'(0) = 0`. -/
def s31cSeamAlphaOfPsi (ψ : ℝ) : ℝ :=
  Real.pi - Real.arccos ((31 / 32 : ℝ) + (1 - Real.cos ψ))

lemma s31cSeamAlphaOfPsi_zero : s31cSeamAlphaOfPsi 0 = s31cMerTubeSeamAlpha := by
  simp [s31cSeamAlphaOfPsi, s31cMerTubeSeamAlpha, s31cMerTubeSeamAngle]

lemma s31cSeamAlphaOfPsi_arg_mem {ψ : ℝ} (hψ : |ψ| < 1 / 8) :
    (31 / 32 : ℝ) ≤ (31 / 32 : ℝ) + (1 - Real.cos ψ) ∧
    (31 / 32 : ℝ) + (1 - Real.cos ψ) < 1 := by
  have h1mc_lo : 0 ≤ 1 - Real.cos ψ := sub_nonneg.mpr (Real.cos_le_one ψ)
  have h1mc_hi : 1 - Real.cos ψ ≤ ψ ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := ψ); linarith
  have hsq : ψ ^ 2 < (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs ψ]
    exact sq_lt_sq' (by linarith [abs_nonneg ψ]) hψ
  exact ⟨by linarith, by linarith⟩

lemma s31cSeamAlphaOfPsi_hasDerivAt_zero : HasDerivAt s31cSeamAlphaOfPsi 0 0 := by
  have harg : HasDerivAt (fun ψ : ℝ => (31 / 32 : ℝ) + (1 - Real.cos ψ)) 0 0 := by
    have h1 := ((Real.hasDerivAt_cos (0 : ℝ)).const_sub (1 : ℝ)).const_add (31 / 32 : ℝ)
    simpa [Real.sin_zero] using h1
  have hne1 : ((31 / 32 : ℝ) + (1 - Real.cos 0)) ≠ 1 := by norm_num
  have hne2 : ((31 / 32 : ℝ) + (1 - Real.cos 0)) ≠ -1 := by norm_num
  have harc := (Real.hasDerivAt_arccos hne2 hne1).comp (0 : ℝ) harg
  have htot := harc.const_sub Real.pi
  exact htot.congr_deriv (by ring)

lemma s31cSeamAlphaOfPsi_mem_bdry (isB : Bool) {ψ : ℝ} (hψ : |ψ| < 1 / 8) :
    ‖(s31cMerTubeTorusPt isB (s31cSeamAlphaOfPsi ψ) ψ).1 - torusBaseE0‖ ^ 2 +
      ‖(s31cMerTubeTorusPt isB (s31cSeamAlphaOfPsi ψ) ψ).2 - torusBaseE0‖ ^ 2 = 1 / 16 := by
  have harg := s31cSeamAlphaOfPsi_arg_mem hψ
  have hnorm_base (t : ℝ) : ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq t
    linarith [show (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 =
      (Real.cos t ^ 2 + Real.sin t ^ 2) + 1 - 2 * Real.cos t by ring]
  have hrot_anti (t : ℝ) : rotAngle2D (Real.pi - t) torusAntiE0 = rotAngle2D (-t) torusBaseE0 := by
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg]
  have hA : ‖rotAngle2D (s31cSeamAlphaOfPsi ψ) torusAntiE0 - torusBaseE0‖ ^ 2 =
      2 - 2 * ((31 / 32 : ℝ) + (1 - Real.cos ψ)) := by
    unfold s31cSeamAlphaOfPsi
    rw [hrot_anti, hnorm_base, Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]
  have hB : ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos ψ := hnorm_base ψ
  cases isB <;> simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true]
  · rw [hA, hB]; ring
  · rw [hB, hA]; ring

lemma s31c_torusDistSq_lt_of_gt_seamAlpha (isB : Bool) {t : ℝ}
    (ht0 : 0 < t) (ht_lt : t < s31cMerTubeSeamAngle) :
    ‖(s31cMerTubeTorusPt isB (s31cMerTubeSeamAlpha + t) 0).1 - torusBaseE0‖ ^ 2 +
      ‖(s31cMerTubeTorusPt isB (s31cMerTubeSeamAlpha + t) 0).2 - torusBaseE0‖ ^ 2 < 1 / 16 := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hrot : rotAngle2D (s31cMerTubeSeamAlpha + t) torusAntiE0 =
      rotAngle2D (-(s31cMerTubeSeamAngle - t)) torusBaseE0 := by
    have heq : s31cMerTubeSeamAlpha + t = Real.pi - (s31cMerTubeSeamAngle - t) := by
      unfold s31cMerTubeSeamAlpha; ring
    rw [heq, rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> dsimp <;>
      simp only [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg, neg_neg]
  have hnorm_base (u : ℝ) : ‖rotAngle2D u torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos u := by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq u
    linarith [show (Real.cos u - 1) ^ 2 + Real.sin u ^ 2 =
      (Real.cos u ^ 2 + Real.sin u ^ 2) + 1 - 2 * Real.cos u by ring]
  have hcos_gt : (31 / 32 : ℝ) < Real.cos (s31cMerTubeSeamAngle - t) := by
    have hlt : Real.cos s31cMerTubeSeamAngle < Real.cos (s31cMerTubeSeamAngle - t) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨hbd.1.le, by linarith [Real.pi_pos]⟩ (by linarith)
    have hcos_s : Real.cos s31cMerTubeSeamAngle = 31 / 32 := by
      unfold s31cMerTubeSeamAngle; exact Real.cos_arccos (by norm_num) (by norm_num)
    linarith
  have hA : ‖rotAngle2D (s31cMerTubeSeamAlpha + t) torusAntiE0 - torusBaseE0‖ ^ 2 < 1 / 16 := by
    rw [hrot, hnorm_base, Real.cos_neg]; linarith
  cases isB <;>
    simp only [s31cMerTubeTorusPt, ↓reduceIte, Bool.false_eq_true, rotAngle2D_zero, sub_self,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add] <;>
    exact hA

end SeamCurveHelpers

/-! ## Section 2: Disc-Wide Seam Transition Chart (`s31c_seam_transition_chart`) -/

section SeamTransitionChart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact seam 2-disc `{(α_seam, 0, v) | ‖v‖ ≤ 1}` in meridian-tube chart coordinates `Euc4`. -/
def s31cSeamDisc4D : Set Euc4 :=
  euc2ProdToEuc4 '' ({WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]} ×ˢ Metric.closedBall (0 : Euc 2) 1)

lemma s31cSeamDisc4D_isCompact : IsCompact s31cSeamDisc4D :=
  (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous

/-- Top-left `2 × 2` block of `fderiv ℝ Φ_tr q₀` (`d ↦ euc4FstCLM (fderiv ℝ Φ_tr q₀ (d, 0))`). -/
def s31cSeamBlockU (Φ_tr : Euc4 → Euc4) (q₀ : Euc4) : Euc 2 →L[ℝ] Euc 2 :=
  euc4FstCLM.comp ((fderiv ℝ Φ_tr q₀).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))))

lemma s31cSeamBlockU_apply (Φ_tr : Euc4 → Euc4) (q₀ : Euc4) (d : Euc 2) :
    s31cSeamBlockU Φ_tr q₀ d = euc4FstCLM (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, 0))) := rfl

private lemma s31c_euc4Fst_euc2Prod (u v : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (u, v)) = u :=
  congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, v))

set_option maxHeartbeats 1500000 in
/-- **Disc-Wide Seam Transition Chart (`s31c_seam_transition_chart`)**:
Builds the canonical `C^∞` inverse transition `Φ_tr = F_base⁻¹ ∘ torusMap j ∘ s31cMerTubeChart4D isB`
on an open neighborhood `W_tr` of the entire compact seam 2-disc `s31cSeamDisc4D`, with exact
identity `Φ_tr (α_seam, 0, v) = (u_seam, v)` on all of `ClosedD2`, exact `(0, I₂)` fiber derivative,
bijective `2 × 2` horizontal block `M_u v`, vanishing `ψ`-normal derivative, and STRICTLY POSITIVE
outward `+α`-derivative `0 < inner ℝ (M_u v e₀) z_seam` on ALL of `ClosedD2`! -/
theorem s31c_seam_transition_chart
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (isB : Bool) :
    let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
    let G_tor : Euc4 → M := (S1.t k).torusMap j ∘ s31cMerTubeChart4D isB
    let z_seam : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
    ∃ (V_F W_tr : Set Euc4) (Φ_tr : Euc4 → Euc4),
      IsOpen V_F ∧ V_F ⊆ (S1.B.base k).UF (S1.ρ k) ∧
      euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ
        Metric.closedBall (0 : Euc 2) 1) ⊆ V_F ∧
      Set.InjOn F_base V_F ∧
      IsOpen W_tr ∧ s31cSeamDisc4D ⊆ W_tr ∧
      ContDiffOn ℝ ∞ Φ_tr W_tr ∧
      (∀ q ∈ W_tr, Function.Bijective (fderiv ℝ Φ_tr q)) ∧
      Set.InjOn Φ_tr W_tr ∧
      (∀ q ∈ W_tr, Φ_tr q ∈ V_F ∧ F_base (Φ_tr q) = G_tor q) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) =
          euc2ProdToEuc4 (u_seam, v)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        let q₀ := euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)
        (∀ dv : Euc 2, fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv)) ∧
        Function.Bijective (s31cSeamBlockU Φ_tr q₀) ∧
        inner ℝ (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0 ∧
        0 < inner ℝ (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0])) z_seam.1) := by
  classical
  intro F_base G_tor z_seam u_seam
  let UF : Set Euc4 := (S1.B.base k).UF (S1.ρ k)
  have hOK := (S1.B.base k).chartOK (S1.ρ k)
  have hUF_open : IsOpen UF := hOK.1
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base UF := hOK.2.1
  have hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z) := hOK.2.2.1
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖}
  have hAret_cl : IsClosed A_ret := by
    have h2 : IsClosed (⋂ m : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖}) :=
      isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ m : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} := by
      ext u; simp [A_ret]
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter h2
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle |
      ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(p.1 : Euc 2) - (S1.C k).u m‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hum⟩, hv1⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv1⟩), hum, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_eq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F_base K_ret := by rw [hKret_eq]; exact hOK.2.2.2.2.1
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hKret_sub hF_cd hF_bij hKret_inj
  let V_F : Set Euc4 := Metric.thickening r_F K_ret
  have hVF_open : IsOpen V_F := Metric.isOpen_thickening
  -- Extend `torusMap j` injectively to an open thickening `V_G` of `modelPuncturedTorus4D`:
  have hMod_cpt : IsCompact modelPuncturedTorus4D := s32c_isCompact_modelPuncturedTorus4D
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) hMod_cpt ((S1.t k).htor_dom j)
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  have hVG_open : IsOpen V_G := Metric.isOpen_thickening
  -- Open injective chart domain `D_tor` for `s31cMerTubeChart4D isB`:
  let D_tor : Set Euc4 :=
    {z : Euc4 | -(1 / 2 : ℝ) < z 0 ∧ z 0 < Real.pi ∧ |z 1| < 1 / 2 ∧ ‖euc4SndCLM z‖ < 2} ∩
      (s31cMerTubeChart4D isB) ⁻¹' V_G
  have hDtor_open : IsOpen D_tor := by
    have hbox : IsOpen {z : Euc4 | -(1 / 2 : ℝ) < z 0 ∧ z 0 < Real.pi ∧ |z 1| < 1 / 2 ∧ ‖euc4SndCLM z‖ < 2} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
    exact hbox.inter (hVG_open.preimage (s31cMerTubeChart4D_contDiff isB).continuous)
  have hGtor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_tor D_tor :=
    (((S1.t k).htor_cd j).mono hrG_sub).comp (s31cMerTubeChart4D_contDiff isB).contMDiff.contMDiffOn
      (fun _ hz => hz.2)
  have hGtor_inj : Set.InjOn G_tor D_tor := fun z₁ hz₁ z₂ hz₂ hEq =>
    s31cMerTubeChart4D_injOn isB hz₁.1 hz₂.1 (hrG_inj hz₁.2 hz₂.2 hEq)
  have hGtor_bij : ∀ q ∈ D_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_tor q) ∘ G_tor) q) := fun q hq => by
    let e := chartAt Euc4 (G_tor q)
    have hq_tor : s31cMerTubeChart4D isB q ∈ (S1.t k).torusOpenDom j := hrG_sub hq.2
    have hD1 : DifferentiableAt ℝ (e ∘ (S1.t k).torusMap j) (s31cMerTubeChart4D isB q) :=
      ((contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (s31cMerTubeChart4D isB q)
          (((S1.t k).htor_cd j).contMDiffAt (((S1.t k).htor_open j).mem_nhds hq_tor))) :
          ContDiffAt ℝ ∞ _ _)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ (s31cMerTubeChart4D isB) q :=
      (s31cMerTubeChart4D_contDiff isB).differentiable (by simp) q
    change Function.Bijective (fderiv ℝ ((e ∘ (S1.t k).torusMap j) ∘ s31cMerTubeChart4D isB) q)
    rw [fderiv_comp q hD1 hD2]
    exact (((S1.t k).htor_bij j) _ hq_tor).comp (s31cMerTubeChart4D_bij_fderiv isB hq.1.2.2.2)
  -- Check seam point geometry & `hseam_glue` on ALL of `ClosedD2`:
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  have huseam_in_Aret : u_seam ∈ A_ret ∧ ‖u_seam‖ < 1 ∧
      ∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u_seam - (S1.C k).u m‖ := by
    have h1 : ‖u_seam‖ < 1 := by
      calc ‖u_seam‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z_seam.1‖ := norm_add_le _ _
        _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by
            rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
        _ < 1 := (S1.C k).size_in (S1.δ k) j
    have hdist_j : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
      dsimp only [u_seam]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
    have hm_gt : ∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u_seam - (S1.C k).u m‖ := fun m hmj => by
      have hgap := (S1.C k).size_gap (S1.δ k) hmj
      have htri : ‖(S1.C k).u m - (S1.C k).u j‖ - ‖u_seam - (S1.C k).u j‖ ≤
          ‖((S1.C k).u m - (S1.C k).u j) - (u_seam - (S1.C k).u j)‖ := norm_sub_norm_le _ _
      rw [show ((S1.C k).u m - (S1.C k).u j) - (u_seam - (S1.C k).u j) = (S1.C k).u m - u_seam by abel,
        norm_sub_rev ((S1.C k).u m) u_seam, hdist_j] at htri
      linarith
    refine ⟨⟨h1.le, fun m => ?_⟩, h1, hm_gt⟩
    by_cases hmj : m = j
    · subst hmj; exact hdist_j.ge
    · exact (hm_gt m hmj).le
  have hseam_glue_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F_base (euc2ProdToEuc4 (u_seam, v)) =
        G_tor (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) := fun v hv => by
    let p_att : attachingRegion :=
      ⟨(⟨z_seam.1, sphere_subset_closedBall z_seam.2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z_seam.2⟩
    have hgl := (S1.t k).hseam_glue j p_att
    have hpar : ((S1.t k).seamParam j ⟨z_seam.1, z_seam.2⟩) = s31cMerTubeSeamPt isB := by
      dsimp only [z_seam]; exact ((S1.t k).seamParam j).apply_symm_apply _
    change F_base (euc2ProdToEuc4 (u_seam, v)) = (S1.t k).torusMap j (s31cMerTubeChart4D isB _)
    rw [s31cMerTubeChart4D_apply]
    simpa [F_base, u_seam, handleToEuc4, p_att, hpar, s31cMerTubeSeamPt] using hgl
  have hDisc_sub_Dtor : s31cSeamDisc4D ⊆ D_tor := by
    rintro _ ⟨⟨p, v⟩, ⟨hp, hv⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hp; subst hp
    have hα_bd := s31cMerTubeSeamAngle_bounds
    have hα_lo : -(1 / 2 : ℝ) < s31cMerTubeSeamAlpha := by
      unfold s31cMerTubeSeamAlpha; linarith [hα_bd.2, Real.pi_pos]
    have hα_hi : s31cMerTubeSeamAlpha < Real.pi := by
      unfold s31cMerTubeSeamAlpha; linarith [hα_bd.1]
    refine ⟨⟨by simpa [euc2ProdToEuc4] using hα_lo, by simpa [euc2ProdToEuc4] using hα_hi,
      by simp [euc2ProdToEuc4],
      by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))).2‖ < 2
         rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp hv]⟩, ?_⟩
    have hmem_mod : s31cMerTubeChart4D isB (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v)) ∈
        modelPuncturedTorus4D := by
      rw [s31cMerTubeChart4D_apply]
      exact ⟨((s31cMerTubeSeamPt isB).1, ⟨v, hv⟩), ⟨le_of_eq (s31cMerTubeSeamPt isB).2.symm, trivial⟩, rfl⟩
    exact Metric.self_subset_thickening hrG0 modelPuncturedTorus4D hmem_mod
  -- Canonical global transition `Φ_tr := F_base⁻¹ ∘ G_tor` on `V_F`:
  let Φ_tr : Euc4 → Euc4 := fun q =>
    if h : ∃ y ∈ V_F, F_base y = G_tor q then Classical.choose h else 0
  have hΦ_unique : ∀ q y, y ∈ V_F → F_base y = G_tor q → Φ_tr q = y := fun q y hy hEq => by
    have hex : ∃ y' ∈ V_F, F_base y' = G_tor q := ⟨y, hy, hEq⟩
    dsimp only [Φ_tr]; rw [dite_eq_left hex]
    exact hrF_inj (Classical.choose_spec hex).1 hy ((Classical.choose_spec hex).2.trans hEq.symm)
  -- Build local smooth inverse neighborhood around every `q₀ ∈ s31cSeamDisc4D`:
  have hloc : ∀ q₀ ∈ s31cSeamDisc4D,
      ∃ W : Set Euc4, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ D_tor ∧
        ContDiffOn ℝ ∞ Φ_tr W ∧
        (∀ q ∈ W, Function.Bijective (fderiv ℝ Φ_tr q)) ∧
        (∀ q ∈ W, Φ_tr q ∈ V_F ∧ F_base (Φ_tr q) = G_tor q) := by
    rintro q₀ ⟨⟨p, v₀⟩, ⟨hp, hv₀⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hp; subst hp
    let q₀ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v₀)
    let y₀ : Euc4 := euc2ProdToEuc4 (u_seam, v₀)
    have hq₀_D : q₀ ∈ D_tor := hDisc_sub_Dtor ⟨(_, v₀), ⟨rfl, hv₀⟩, rfl⟩
    have hy₀_K : y₀ ∈ K_ret := ⟨(u_seam, v₀), ⟨huseam_in_Aret.1, hv₀⟩, rfl⟩
    have hy₀_VF : y₀ ∈ V_F := Metric.self_subset_thickening hrF0 K_ret hy₀_K
    have hy₀_UF : y₀ ∈ UF := hrF_sub hy₀_VF
    have hFG₀ : F_base y₀ = G_tor q₀ := hseam_glue_disc v₀ (mem_closedBall_zero_iff.mp hv₀)
    let e := chartAt Euc4 (G_tor q₀)
    have hG0_src : G_tor q₀ ∈ e.source := mem_chart_source Euc4 (G_tor q₀)
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F_base) y₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))).comp y₀
        (hF_cd.contMDiffAt (hUF_open.mem_nhds hy₀_UF)))
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G_tor) q₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hG0_src)).comp q₀
        (hGtor_cd.contMDiffAt (hDtor_open.mem_nhds hq₀_D)))
    let LF : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F_base) y₀).toLinearMap
        (by simpa [e, hFG₀] using hF_bij y₀ hy₀_UF)).toContinuousLinearEquiv
    have hLF_st : HasStrictFDerivAt (e ∘ F_base) (LF : Euc4 →L[ℝ] Euc4) y₀ := by
      have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F_base) y₀ := by ext z; rfl
      rw [this]; exact hfF_cd.hasStrictFDerivAt_fderiv (by simp)
    let phF := hfF_cd.toOpenPartialHomeomorph (e ∘ F_base) hLF_st.hasFDerivAt (by simp)
    have hy₀_src : y₀ ∈ phF.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
    have hphF_symm_cd : ContDiffAt ℝ ∞ phF.symm (e (G_tor q₀)) := by
      have heq : e (G_tor q₀) = (e ∘ F_base) y₀ := by simp [hFG₀]
      rw [heq]
      exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp)
    -- Shrink `phF.source` inside `V_F ∩ F_base ⁻¹' e.source` and pull back via `e ∘ G_tor`:
    have hSF_nhds : phF.source ∩ (V_F ∩ F_base ⁻¹' e.source) ∈ 𝓝 y₀ :=
      Filter.inter_mem (phF.open_source.mem_nhds hy₀_src)
        (Filter.inter_mem (hVF_open.mem_nhds hy₀_VF)
          (Filter.mem_of_superset
            ((hF_cd.continuousOn.isOpen_inter_preimage hUF_open e.open_source).mem_nhds
              ⟨hy₀_UF, by simpa [Set.mem_preimage, hFG₀] using hG0_src⟩)
            fun _ hz => hz.2))
    have hInv_cont : ContinuousAt phF.symm (e (G_tor q₀)) := hphF_symm_cd.continuousAt
    have hInv_val : phF.symm (e (G_tor q₀)) = y₀ := by
      have : e (G_tor q₀) = phF y₀ := by
        change e (G_tor q₀) = (e ∘ F_base) y₀; simp [hFG₀]
      rw [this]; exact phF.left_inv hy₀_src
    have hT_nhds : phF.target ∩ phF.symm ⁻¹' (phF.source ∩ (V_F ∩ F_base ⁻¹' e.source)) ∈ 𝓝 (e (G_tor q₀)) := by
      refine Filter.inter_mem (phF.open_target.mem_nhds ?_) (hInv_cont.preimage_mem_nhds (by rwa [hInv_val]))
      have : e (G_tor q₀) = phF y₀ := by change e (G_tor q₀) = (e ∘ F_base) y₀; simp [hFG₀]
      rw [this]; exact phF.map_source hy₀_src
    obtain ⟨U_inv, hUinv_sub, hUinv_open, hUinv_mem⟩ := _root_.mem_nhds_iff.mp hT_nhds
    -- Open neighborhood `W` of `q₀` inside `D_tor ∩ G_tor ⁻¹' e.source ∩ (e ∘ G_tor) ⁻¹' U_inv`:
    have hW_mem : D_tor ∩ (G_tor ⁻¹' e.source) ∩ ((e ∘ G_tor) ⁻¹' U_inv) ∈ 𝓝 q₀ := by
      have h1 : D_tor ∩ G_tor ⁻¹' e.source ∈ 𝓝 q₀ :=
        (hGtor_cd.continuousOn.isOpen_inter_preimage hDtor_open e.open_source).mem_nhds ⟨hq₀_D, hG0_src⟩
      have h2 : (e ∘ G_tor) ⁻¹' U_inv ∈ 𝓝 q₀ := hfG_cd.continuousAt.preimage_mem_nhds (hUinv_open.mem_nhds hUinv_mem)
      exact Filter.inter_mem h1 h2
    obtain ⟨W, hW_sub, hW_open, hq₀_W⟩ := _root_.mem_nhds_iff.mp hW_mem
    have hΦ_eq_W : ∀ q ∈ W, Φ_tr q = phF.symm (e (G_tor q)) ∧
        phF.symm (e (G_tor q)) ∈ V_F ∧ F_base (phF.symm (e (G_tor q))) = G_tor q := fun q hq => by
      have hq1 := hW_sub hq
      have hqU : e (G_tor q) ∈ U_inv := hq1.2
      have hT := hUinv_sub hqU
      let y := phF.symm (e (G_tor q))
      have hy_VF : y ∈ V_F := hT.2.2.1
      have hy_esrc : F_base y ∈ e.source := hT.2.2.2
      have he_eq : e (F_base y) = e (G_tor q) := by
        change phF (phF.symm (e (G_tor q))) = e (G_tor q)
        exact phF.right_inv hT.1
      have hFG : F_base y = G_tor q := e.injOn hy_esrc hq1.1.2 he_eq
      exact ⟨hΦ_unique q y hy_VF hFG, hy_VF, hFG⟩
    have hΦ_cont_W : ContinuousOn Φ_tr W := by
      have h1 : ContinuousOn (phF.symm ∘ (e ∘ G_tor)) W :=
        (phF.continuousOn_symm.mono fun z hz => (hUinv_sub hz).1).comp
          (e.continuousOn.comp (hGtor_cd.continuousOn.mono fun q hq => (hW_sub hq).1.1)
            fun q hq => (hW_sub hq).1.2)
          fun q hq => (hW_sub hq).2
      exact h1.congr fun q hq => (hΦ_eq_W q hq).1
    have hΦ_cd_W : ContDiffOn ℝ ∞ Φ_tr W := by
      intro q hq
      have hqD : q ∈ D_tor := (hW_sub hq).1.1
      let y := Φ_tr q
      have hy_VF : y ∈ V_F := by rw [show y = phF.symm (e (G_tor q)) from (hΦ_eq_W q hq).1]; exact (hΦ_eq_W q hq).2.1
      have hy_UF : y ∈ UF := hrF_sub hy_VF
      have hFGq : F_base y = G_tor q := by rw [show y = phF.symm (e (G_tor q)) from (hΦ_eq_W q hq).1]; exact (hΦ_eq_W q hq).2.2
      let eq := chartAt Euc4 (G_tor q)
      have hGq_src : G_tor q ∈ eq.source := mem_chart_source Euc4 (G_tor q)
      have heq_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eq eq.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      have hfFq_cd : ContDiffAt ℝ ∞ (eq ∘ F_base) y := contMDiffAt_iff_contDiffAt.mp
        ((heq_on.contMDiffAt (eq.open_source.mem_nhds (by simpa [hFGq] using hGq_src))).comp y
          (hF_cd.contMDiffAt (hUF_open.mem_nhds hy_UF)))
      have hfGq_cd : ContDiffAt ℝ ∞ (eq ∘ G_tor) q := contMDiffAt_iff_contDiffAt.mp
        ((heq_on.contMDiffAt (eq.open_source.mem_nhds hGq_src)).comp q
          (hGtor_cd.contMDiffAt (hDtor_open.mem_nhds hqD)))
      let LFq : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ (eq ∘ F_base) y).toLinearMap
          (by simpa [eq, hFGq] using hF_bij y hy_UF)).toContinuousLinearEquiv
      have hLFq_st : HasStrictFDerivAt (eq ∘ F_base) (LFq : Euc4 →L[ℝ] Euc4) y := by
        have : (LFq : Euc4 →L[ℝ] Euc4) = fderiv ℝ (eq ∘ F_base) y := by ext z; rfl
        rw [this]; exact hfFq_cd.hasStrictFDerivAt_fderiv (by simp)
      let phFq := hfFq_cd.toOpenPartialHomeomorph (eq ∘ F_base) hLFq_st.hasFDerivAt (by simp)
      have hy_srcq : y ∈ phFq.source := hfFq_cd.mem_toOpenPartialHomeomorph_source hLFq_st.hasFDerivAt (by simp)
      have hphFq_symm_cd : ContDiffAt ℝ ∞ phFq.symm (eq (G_tor q)) := by
        have heq1 : eq (G_tor q) = (eq ∘ F_base) y := by simp [hFGq]
        rw [heq1]; exact hfFq_cd.to_localInverse hLFq_st.hasFDerivAt (by simp)
      have hev : Φ_tr =ᶠ[𝓝 q] (phFq.symm ∘ (eq ∘ G_tor)) := by
        have h1 : ∀ᶠ q' in 𝓝 q, q' ∈ W := hW_open.mem_nhds hq
        have h2 : ∀ᶠ q' in 𝓝 q, Φ_tr q' ∈ phFq.source :=
          (hΦ_cont_W.continuousAt (hW_open.mem_nhds hq)).preimage_mem_nhds (phFq.open_source.mem_nhds hy_srcq)
        filter_upwards [h1, h2] with q' hq'W hq'src
        have hFG' : F_base (Φ_tr q') = G_tor q' := by
          rw [(hΦ_eq_W q' hq'W).1]; exact (hΦ_eq_W q' hq'W).2.2
        have heq' : eq (G_tor q') = phFq (Φ_tr q') := by
          change eq (G_tor q') = (eq ∘ F_base) (Φ_tr q'); simp [hFG']
        simp only [Function.comp_apply]
        rw [heq']
        exact (phFq.left_inv hq'src).symm
      exact ((hphFq_symm_cd.comp q hfGq_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    have hΦ_bij_W : ∀ q ∈ W, Function.Bijective (fderiv ℝ Φ_tr q) := fun q hq => by
      have hqD : q ∈ D_tor := (hW_sub hq).1.1
      have hq_VF : Φ_tr q ∈ V_F := by rw [(hΦ_eq_W q hq).1]; exact (hΦ_eq_W q hq).2.1
      have hq_FG : F_base (Φ_tr q) = G_tor q := by rw [(hΦ_eq_W q hq).1]; exact (hΦ_eq_W q hq).2.2
      let c := chartAt Euc4 (G_tor q)
      have hD_F : DifferentiableAt ℝ (c ∘ F_base) (Φ_tr q) :=
        ((contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (by rw [hq_FG]; exact mem_chart_source Euc4 (G_tor q)))).comp (Φ_tr q)
            (hF_cd.contMDiffAt (hUF_open.mem_nhds (hrF_sub hq_VF)))) :
            ContDiffAt ℝ ∞ _ _)).differentiableAt (by simp)
      have hD_Φ : DifferentiableAt ℝ Φ_tr q := (hΦ_cd_W.contDiffAt (hW_open.mem_nhds hq)).differentiableAt (by simp)
      have hcomp_ev : ((c ∘ F_base) ∘ Φ_tr) =ᶠ[𝓝 q] (c ∘ G_tor) :=
        Filter.eventually_of_mem (hW_open.mem_nhds hq) fun q' hq' => by
          simp only [Function.comp_apply]; rw [(hΦ_eq_W q' hq').1, (hΦ_eq_W q' hq').2.2]
      have hfd_eq : (fderiv ℝ (c ∘ F_base) (Φ_tr q)).comp (fderiv ℝ Φ_tr q) = fderiv ℝ (c ∘ G_tor) q := by
        rw [← fderiv_comp q hD_F hD_Φ]; exact hcomp_ev.fderiv_eq
      have hF_b : Function.Bijective (fderiv ℝ (c ∘ F_base) (Φ_tr q)) := by
        simpa [c, hq_FG] using hF_bij (Φ_tr q) (hrF_sub hq_VF)
      have hG_b : Function.Bijective (fderiv ℝ (c ∘ G_tor) q) := hGtor_bij q hqD
      have hinj : Function.Injective (fderiv ℝ Φ_tr q) := by
        intro v₁ v₂ hv
        have h1 : fderiv ℝ (c ∘ G_tor) q v₁ = fderiv ℝ (c ∘ G_tor) q v₂ := by
          rw [← hfd_eq]; simp [hv]
        exact hG_b.1 h1
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine ⟨W, hW_open, hq₀_W, fun q hq => (hW_sub hq).1.1, hΦ_cd_W, hΦ_bij_W, fun q hq => ?_⟩
    rw [(hΦ_eq_W q hq).1]; exact (hΦ_eq_W q hq).2
  -- Take union `W_tr := ⋃ q₀ ∈ s31cSeamDisc4D, W q₀`:
  choose W_of hW_open hW_mem hW_D hW_cd hW_bij hW_eq using hloc
  let W_tr : Set Euc4 := ⋃ (q₀ : Euc4) (hq₀ : q₀ ∈ s31cSeamDisc4D), W_of q₀ hq₀
  have hWtr_open : IsOpen W_tr := isOpen_iUnion fun q₀ => isOpen_iUnion fun hq₀ => hW_open q₀ hq₀
  have hWtr_disc : s31cSeamDisc4D ⊆ W_tr := fun q₀ hq₀ => mem_iUnion₂.mpr ⟨q₀, hq₀, hW_mem q₀ hq₀⟩
  have hWtr_D : W_tr ⊆ D_tor := fun q hq => by
    obtain ⟨q₀, hq₀, hqW⟩ := mem_iUnion₂.mp hq; exact hW_D q₀ hq₀ hqW
  have hWtr_cd : ContDiffOn ℝ ∞ Φ_tr W_tr := fun q hq => by
    obtain ⟨q₀, hq₀, hqW⟩ := mem_iUnion₂.mp hq
    exact ((hW_cd q₀ hq₀).contDiffAt ((hW_open q₀ hq₀).mem_nhds hqW)).contDiffWithinAt
  have hWtr_bij : ∀ q ∈ W_tr, Function.Bijective (fderiv ℝ Φ_tr q) := fun q hq => by
    obtain ⟨q₀, hq₀, hqW⟩ := mem_iUnion₂.mp hq; exact hW_bij q₀ hq₀ q hqW
  have hWtr_eq : ∀ q ∈ W_tr, Φ_tr q ∈ V_F ∧ F_base (Φ_tr q) = G_tor q := fun q hq => by
    obtain ⟨q₀, hq₀, hqW⟩ := mem_iUnion₂.mp hq; exact hW_eq q₀ hq₀ q hqW
  have hWtr_inj : Set.InjOn Φ_tr W_tr := fun q₁ hq₁ q₂ hq₂ hEq => by
    have hGeq : G_tor q₁ = G_tor q₂ := by
      rw [← (hWtr_eq q₁ hq₁).2, ← (hWtr_eq q₂ hq₂).2, hEq]
    exact hGtor_inj (hWtr_D hq₁) (hWtr_D hq₂) hGeq
  have hΦ_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) = euc2ProdToEuc4 (u_seam, v) := fun v hv =>
    hΦ_unique _ (euc2ProdToEuc4 (u_seam, v))
      (Metric.self_subset_thickening hrF0 K_ret ⟨(u_seam, v), ⟨huseam_in_Aret.1, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩)
      (hseam_glue_disc v hv)
  -- Compute exact `fderiv` properties on ALL of `ClosedD2`:
  have hderiv_v : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1) (dv : Euc 2),
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) (euc2ProdToEuc4 (0, dv)) =
        euc2ProdToEuc4 (0, dv) := by
    -- First prove on open ball `‖v‖ < 1`, then extend to `‖v‖ ≤ 1` by continuity of `fderiv ℝ Φ_tr`!
    have hopen_v : ∀ (v : Euc 2) (hv : ‖v‖ < 1) (dv : Euc 2),
        fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) (euc2ProdToEuc4 (0, dv)) =
          euc2ProdToEuc4 (0, dv) := fun v hv dv => by
      let q₀ := euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)
      have hq₀_W : q₀ ∈ W_tr := hWtr_disc ⟨(_, v), ⟨rfl, mem_closedBall_zero_iff.mpr hv.le⟩, rfl⟩
      let γ : ℝ → Euc4 := fun t => q₀ + t • euc2ProdToEuc4 (0, dv)
      have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (0, dv)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 (0, dv))).const_add q₀).congr_deriv (one_smul _ _)
      have hΦ_d : HasFDerivAt Φ_tr (fderiv ℝ Φ_tr q₀) (γ 0) := by
        simpa [γ] using (hWtr_cd.contDiffAt (hWtr_open.mem_nhds hq₀_W)).differentiableAt (by simp) |>.hasFDerivAt
      have h1 : HasDerivAt (Φ_tr ∘ γ) (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (0, dv))) 0 :=
        hΦ_d.comp_hasDerivAt 0 hγ_d
      have h2 : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u_seam, v + t • dv)) (euc2ProdToEuc4 (0, dv)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u_seam, v) + t • euc2ProdToEuc4 (0, dv))
            (euc2ProdToEuc4 (0, dv)) 0 :=
          (((hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 (0, dv))).const_add _).congr_deriv (one_smul _ _)
        exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4])
      have hev : (Φ_tr ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => euc2ProdToEuc4 (u_seam, v + t • dv) := by
        have hcont : Continuous (fun t : ℝ => ‖v + t • dv‖) :=
          (continuous_const.add (continuous_id.smul continuous_const)).norm
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (by simpa using hv)] with t ht
        change Φ_tr (q₀ + t • euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (u_seam, v + t • dv)
        have hq_eq : q₀ + t • euc2ProdToEuc4 (0, dv) =
            euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v + t • dv) := by
          ext i; fin_cases i <;> simp [q₀, euc2ProdToEuc4]
        rw [hq_eq, hΦ_disc (v + t • dv) ht.le]
      exact (h1.congr_of_eventuallyEq hev.symm).unique h2
    intro v hv dv
    -- Approach `v` along `n ↦ (1 - 1 / (n + 2)) • v ∈ OpenD2`!
    let seq : ℕ → Euc 2 := fun n => (1 - 1 / ((n : ℝ) + 2)) • v
    have hseq_lt : ∀ n : ℕ, ‖seq n‖ < 1 := fun n => by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn).mpr (by linarith)
        linarith
      have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [div_pos zero_lt_one hn]
      dsimp only [seq]; rw [norm_smul, Real.norm_of_nonneg h1]
      nlinarith [norm_nonneg v]
    have hseq_tend : Tendsto seq atTop (𝓝 v) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa [seq, one_smul] using h1.smul_const v
    let g : Euc 2 → Euc4 := fun w =>
      fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], w)) (euc2ProdToEuc4 (0, dv))
    have hg_cont : ContinuousAt g v := by
      let q_fn : Euc 2 → Euc4 := fun w => euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], w)
      have hq_cont : ContinuousAt q_fn v :=
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      have hfd_cont : ContinuousAt (fderiv ℝ Φ_tr) (q_fn v) :=
        (hWtr_cd.contDiffAt (hWtr_open.mem_nhds (hWtr_disc ⟨(_, v), ⟨rfl, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩))).continuousAt_fderiv (by simp)
      exact ((ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (0, dv))).continuous.continuousAt).comp
        (hfd_cont.comp (g := fderiv ℝ Φ_tr) hq_cont)
    have hlim1 : Tendsto (g ∘ seq) atTop (𝓝 (g v)) := hg_cont.tendsto.comp hseq_tend
    have hlim2 : Tendsto (g ∘ seq) atTop (𝓝 (euc2ProdToEuc4 (0, dv))) := by
      have hconst : g ∘ seq = fun _ => euc2ProdToEuc4 (0, dv) := funext fun n => hopen_v (seq n) (hseq_lt n) dv
      rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  -- Top-left `2 × 2` block `s31cSeamBlockU Φ_tr q₀` is bijective for all `‖v‖ ≤ 1`:
  have hM_bij : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1),
      Function.Bijective (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v))) := fun v hv => by
    let q₀ := euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)
    have hq₀_W : q₀ ∈ W_tr := hWtr_disc ⟨(_, v), ⟨rfl, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    suffices hinj : Function.Injective (s31cSeamBlockU Φ_tr q₀) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro d hd
    let dv : Euc 2 := euc4SndCLM (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, 0)))
    have hker : fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, -dv)) = 0 := by
      have hsplit : euc2ProdToEuc4 (d, -dv) = euc2ProdToEuc4 (d, 0) - euc2ProdToEuc4 (0, dv) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsplit, map_sub, hderiv_v v hv dv]
      have h1 : euc4FstCLM (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, 0))) = 0 := hd
      have h2 : euc4SndCLM (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, 0))) = dv := rfl
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, 0)))]
      change euc2ProdToEuc4 (euc4FstCLM (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, 0))),
        euc4SndCLM (fderiv ℝ Φ_tr q₀ (euc2ProdToEuc4 (d, 0)))) - euc2ProdToEuc4 (0, dv) = 0
      rw [h1, h2, sub_self]
    have hz0 : euc2ProdToEuc4 (d, -dv) = 0 := (injective_iff_map_eq_zero _).mp (hWtr_bij q₀ hq₀_W).1 _ hker
    have := congrArg euc4FstCLM hz0
    rwa [s31c_euc4Fst_euc2Prod, map_zero] at this
  -- Along the seam curve `ψ ↦ (s31cSeamAlphaOfPsi ψ, ψ, v)`, `‖U_tr - u_j‖² = δ_j²`, hence `inner (M_u v e₁) z_seam = 0`:
  have hM_psi_orth : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1),
      inner ℝ (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v))
        (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0 := fun v hv => by
    let q₀ := euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)
    have hq₀_W : q₀ ∈ W_tr := hWtr_disc ⟨(_, v), ⟨rfl, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    let γ : ℝ → Euc4 := fun ψ => euc2ProdToEuc4 (WithLp.toLp 2 ![s31cSeamAlphaOfPsi ψ, ψ], v)
    have hγ0 : γ 0 = q₀ := by simp [γ, q₀, s31cSeamAlphaOfPsi_zero]
    have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (WithLp.toLp 2 ![0, 1], 0)) 0 := by
      have h1 : HasDerivAt (fun ψ : ℝ => (WithLp.toLp 2 ![s31cSeamAlphaOfPsi ψ, ψ] : Euc 2))
          (WithLp.toLp 2 ![0, 1]) 0 := by
        have hpi : HasDerivAt (fun ψ : ℝ => fun i : Fin 2 => match i with | ⟨0, _⟩ => s31cSeamAlphaOfPsi ψ | ⟨1, _⟩ => ψ)
            (fun i : Fin 2 => match i with | ⟨0, _⟩ => (0 : ℝ) | ⟨1, _⟩ => 1) 0 := by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          · exact s31cSeamAlphaOfPsi_hasDerivAt_zero
          · exact hasDerivAt_id 0
        have heq1 : (fun ψ : ℝ => (WithLp.toLp 2 ![s31cSeamAlphaOfPsi ψ, ψ] : Euc 2)) =
            (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun ψ i => match i with | ⟨0, _⟩ => s31cSeamAlphaOfPsi ψ | ⟨1, _⟩ => ψ) := by
          funext ψ; ext i; fin_cases i <;> rfl
        rw [heq1]
        have h1' := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi
        have hval : (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
            (fun i : Fin 2 => match i with | ⟨0, _⟩ => (0 : ℝ) | ⟨1, _⟩ => 1) =
            WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> rfl
        rwa [hval] at h1'
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const 0 v))
    have hU_d : HasDerivAt (fun ψ : ℝ => euc4FstCLM (Φ_tr (γ ψ)) - (S1.C k).u j)
        (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1])) 0 := by
      have hΦ_d : HasFDerivAt Φ_tr (fderiv ℝ Φ_tr q₀) (γ 0) := by
        rw [hγ0]; exact ((hWtr_cd.contDiffAt (hWtr_open.mem_nhds hq₀_W)).differentiableAt (by simp)).hasFDerivAt
      exact ((euc4FstCLM.hasFDerivAt.comp (γ 0) hΦ_d).comp_hasDerivAt 0 hγ_d).sub_const ((S1.C k).u j)
    have hsq_d : HasDerivAt (fun ψ : ℝ => ‖euc4FstCLM (Φ_tr (γ ψ)) - (S1.C k).u j‖ ^ 2)
        (2 * inner ℝ (euc4FstCLM (Φ_tr (γ 0)) - (S1.C k).u j) (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1]))) 0 := by
      have hi := hU_d.inner ℝ hU_d
      refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ψ =>
        (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
      rw [real_inner_comm (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1]))]; ring
    have hev_const : (fun ψ : ℝ => ‖euc4FstCLM (Φ_tr (γ ψ)) - (S1.C k).u j‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => ((S1.δ k).1 j) ^ 2 := by
      have hW_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), γ ψ ∈ W_tr :=
        (hγ_d.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hWtr_open.mem_nhds hq₀_W))
      have h8_ev : ∀ᶠ ψ in 𝓝 (0 : ℝ), |ψ| < 1 / 8 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
      filter_upwards [hW_ev, h8_ev] with ψ hψW hψ8
      -- On the seam curve, `G_tor (γ ψ) = F_base (u_c + δ_c • α_ψ, v)` by `hseam_glue`!
      let pt : torusPuncturedBdry :=
        ⟨(⟨(s31cMerTubeTorusPt isB (s31cSeamAlphaOfPsi ψ) ψ).1,
            mem_sphere_zero_iff_norm.mpr (by
              cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩,
          ⟨(s31cMerTubeTorusPt isB (s31cSeamAlphaOfPsi ψ) ψ).2,
            mem_sphere_zero_iff_norm.mpr (by
              cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩),
         s31cSeamAlphaOfPsi_mem_bdry isB hψ8⟩
      let α_ψ : BoundaryS1 := ((S1.t k).seamParam j).symm pt
      let u_ψ : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • α_ψ.1
      have hu_ψ_Aret : u_ψ ∈ A_ret := by
        have h1 : ‖u_ψ‖ < 1 := by
          calc ‖u_ψ‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • α_ψ.1‖ := norm_add_le _ _
            _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by
                rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 α_ψ, mul_one]
            _ < 1 := (S1.C k).size_in (S1.δ k) j
        have hdj : ‖u_ψ - (S1.C k).u j‖ = (S1.δ k).1 j := by
          dsimp only [u_ψ]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 α_ψ, mul_one]
        refine ⟨h1.le, fun m => ?_⟩
        by_cases hmj : m = j
        · subst hmj; exact hdj.ge
        · have hgap := (S1.C k).size_gap (S1.δ k) hmj
          have htri : ‖(S1.C k).u m - (S1.C k).u j‖ - ‖u_ψ - (S1.C k).u j‖ ≤
              ‖((S1.C k).u m - (S1.C k).u j) - (u_ψ - (S1.C k).u j)‖ := norm_sub_norm_le _ _
          rw [show ((S1.C k).u m - (S1.C k).u j) - (u_ψ - (S1.C k).u j) = (S1.C k).u m - u_ψ by abel,
            norm_sub_rev ((S1.C k).u m) u_ψ, hdj] at htri
          linarith
      have hgl_ψ : F_base (euc2ProdToEuc4 (u_ψ, v)) = G_tor (γ ψ) := by
        let p_att : attachingRegion :=
          ⟨(⟨α_ψ.1, sphere_subset_closedBall α_ψ.2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), α_ψ.2⟩
        have hgl := (S1.t k).hseam_glue j p_att
        have hpar : ((S1.t k).seamParam j ⟨α_ψ.1, α_ψ.2⟩) = pt := by
          dsimp only [α_ψ]; exact ((S1.t k).seamParam j).apply_symm_apply _
        change F_base (euc2ProdToEuc4 (u_ψ, v)) = (S1.t k).torusMap j (s31cMerTubeChart4D isB (γ ψ))
        rw [show γ ψ = euc2ProdToEuc4 (WithLp.toLp 2 ![s31cSeamAlphaOfPsi ψ, ψ], v) from rfl,
          s31cMerTubeChart4D_apply]
        simpa [F_base, u_ψ, handleToEuc4, p_att, hpar, pt] using hgl
      have hΦ_ψ : Φ_tr (γ ψ) = euc2ProdToEuc4 (u_ψ, v) :=
        hΦ_unique (γ ψ) (euc2ProdToEuc4 (u_ψ, v))
          (Metric.self_subset_thickening hrF0 K_ret ⟨(u_ψ, v), ⟨hu_ψ_Aret, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩)
          hgl_ψ
      rw [hΦ_ψ, show euc4FstCLM (euc2ProdToEuc4 (u_ψ, v)) = u_ψ from euc4ToEuc2Prod_euc2ProdToEuc4 _ |> congrArg Prod.fst]
      dsimp only [u_ψ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 α_ψ, mul_one]
    have hzero := (hsq_d.congr_of_eventuallyEq hev_const.symm).unique (hasDerivAt_const (0 : ℝ) (((S1.δ k).1 j) ^ 2))
    have hval0 : euc4FstCLM (Φ_tr (γ 0)) - (S1.C k).u j = (S1.δ k).1 j • z_seam.1 := by
      rw [hγ0, hΦ_disc v hv, s31c_euc4Fst_euc2Prod]
      dsimp only [u_seam]; abel
    rw [hval0, inner_smul_left, RCLike.conj_to_real] at hzero
    have h2δ : 2 * (S1.δ k).1 j ≠ 0 := by positivity
    rw [real_inner_comm]
    have : (2 * (S1.δ k).1 j) * inner ℝ z_seam.1 (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1])) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h2δ
  -- Nonvanishing of `inner (M_u v e₀) z_seam` on ALL of `ClosedD2` (since `M_u v` is bijective and `inner (M_u v e₁) z_seam = 0`):
  have hM_alpha_ne : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1),
      inner ℝ (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v))
        (WithLp.toLp 2 ![1, 0])) z_seam.1 ≠ 0 := fun v hv h0 => by
    let q₀ := euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)
    obtain ⟨d, hd⟩ := (hM_bij v hv).2 z_seam.1
    have hd_decomp : d = d 0 • (WithLp.toLp 2 ![1, 0] : Euc 2) + d 1 • (WithLp.toLp 2 ![0, 1] : Euc 2) := by
      ext i; fin_cases i <;> simp
    have h1 : inner ℝ z_seam.1 z_seam.1 = 0 := by
      have hlin : s31cSeamBlockU Φ_tr q₀ d =
          d 0 • s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0]) +
          d 1 • s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1]) := by
        calc s31cSeamBlockU Φ_tr q₀ d
            = s31cSeamBlockU Φ_tr q₀ (d 0 • WithLp.toLp 2 ![1, 0] + d 1 • WithLp.toLp 2 ![0, 1]) :=
                congrArg (s31cSeamBlockU Φ_tr q₀) hd_decomp
          _ = _ := by rw [map_add, map_smul, map_smul]
      calc inner ℝ z_seam.1 z_seam.1
          = inner ℝ (s31cSeamBlockU Φ_tr q₀ d) z_seam.1 := by rw [hd]
        _ = inner ℝ (d 0 • s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0]) +
              d 1 • s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1])) z_seam.1 := by rw [hlin]
        _ = d 0 * inner ℝ (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0])) z_seam.1 +
              d 1 * inner ℝ (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![0, 1])) z_seam.1 := by
            rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
        _ = 0 := by rw [h0, hM_psi_orth v hv]; ring
    have h2 : inner ℝ z_seam.1 z_seam.1 = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_one_of_boundaryS1 z_seam, one_pow]
    linarith
  -- Positivity on `OpenD2` via `hseam_open` + `s31c_torusDistSq_lt_of_gt_seamAlpha`, then on ALL of `ClosedD2` by continuity!
  have hM_alpha_pos_open : ∀ (v : Euc 2) (hv : ‖v‖ < 1),
      0 < inner ℝ (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v))
        (WithLp.toLp 2 ![1, 0])) z_seam.1 := fun v hv => by
    let q₀ := euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)
    have hq₀_W : q₀ ∈ W_tr := hWtr_disc ⟨(_, v), ⟨rfl, mem_closedBall_zero_iff.mpr hv.le⟩, rfl⟩
    let p₀ : StandardHandle :=
      (⟨u_seam, mem_closedBall_zero_iff.mpr huseam_in_Aret.2.1.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩)
    have hp₀_seam : ‖(p₀.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j := by
      change ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j
      dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
    have hp₀_v : (p₀.2 : Euc 2) ∈ OpenD2 := by simpa [p₀, OpenD2, mem_ball_zero_iff] using hv
    obtain ⟨W_s, hWs_open, hp₀_Ws, hWs_sub⟩ := (S1.t k).hseam_open j p₀ hp₀_seam hp₀_v
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha + t, 0], v)
    have hγ0 : γ 0 = q₀ := by simp [γ, q₀]
    have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => q₀ + t • euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0))
          (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add q₀).congr_deriv (one_smul _ _)
      exact hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        ext i; fin_cases i <;> simp [γ, q₀, euc2ProdToEuc4])
    have hU_d : HasDerivAt (fun t : ℝ => euc4FstCLM (Φ_tr (γ t)) - (S1.C k).u j)
        (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0])) 0 := by
      have hΦ_d : HasFDerivAt Φ_tr (fderiv ℝ Φ_tr q₀) (γ 0) := by
        rw [hγ0]; exact ((hWtr_cd.contDiffAt (hWtr_open.mem_nhds hq₀_W)).differentiableAt (by simp)).hasFDerivAt
      exact ((euc4FstCLM.hasFDerivAt.comp (γ 0) hΦ_d).comp_hasDerivAt 0 hγ_d).sub_const ((S1.C k).u j)
    have hsq_d : HasDerivAt (fun t : ℝ => ‖euc4FstCLM (Φ_tr (γ t)) - (S1.C k).u j‖ ^ 2)
        (2 * inner ℝ (euc4FstCLM (Φ_tr (γ 0)) - (S1.C k).u j) (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0]))) 0 := by
      have hi := hU_d.inner ℝ hU_d
      refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
        (real_inner_self_eq_norm_sq _).symm)).congr_deriv ?_
      rw [real_inner_comm (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0]))]; ring
    have hval0 : euc4FstCLM (Φ_tr (γ 0)) - (S1.C k).u j = (S1.δ k).1 j • z_seam.1 := by
      rw [hγ0, hΦ_disc v hv.le, s31c_euc4Fst_euc2Prod]; dsimp only [u_seam]; abel
    rw [hval0, inner_smul_left, RCLike.conj_to_real] at hsq_d
    -- For all sufficiently small `t > 0`, `‖U_tr (γ t) - u_j‖ > δ_j`!
    have hgt_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ((S1.δ k).1 j) ^ 2 < ‖euc4FstCLM (Φ_tr (γ t)) - (S1.C k).u j‖ ^ 2 := by
      have hW_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ W_tr :=
        hγ_d.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hWtr_open.mem_nhds hq₀_W)
      have hG_cont0 : ContinuousAt G_tor (γ 0) := by
        rw [hγ0]; exact hGtor_cd.continuousOn.continuousAt (hDtor_open.mem_nhds (hWtr_D hq₀_W))
      have hWs_ev : ∀ᶠ t in 𝓝 (0 : ℝ), G_tor (γ t) ∈ W_s := by
        have h0mem : G_tor (γ 0) ∈ W_s := by
          rw [hγ0, ← hseam_glue_disc v hv.le]; exact hp₀_Ws
        exact (hG_cont0.comp hγ_d.continuousAt).preimage_mem_nhds (hWs_open.mem_nhds h0mem)
      filter_upwards [hW_ev.filter_mono nhdsWithin_le_nhds, hWs_ev.filter_mono nhdsWithin_le_nhds,
        Ioo_mem_nhdsGT s31cMerTubeSeamAngle_bounds.1] with t htW htWs ⟨ht0, ht_lt⟩
      have hnot_tor : G_tor (γ t) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
        rintro ⟨z_m, hzm, hEq⟩
        have hzm_VG : z_m ∈ V_G := Metric.self_subset_thickening hrG0 modelPuncturedTorus4D hzm
        have hγ_VG : s31cMerTubeChart4D isB (γ t) ∈ V_G := (hWtr_D htW).2
        have hchart_eq : s31cMerTubeChart4D isB (γ t) = z_m := hrG_inj hγ_VG hzm_VG hEq.symm
        rcases hzm with ⟨⟨⟨θ, φ⟩, w⟩, ⟨hQ, _⟩, rfl⟩
        rw [show γ t = euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha + t, 0], v) from rfl,
          s31cMerTubeChart4D_apply] at hchart_eq
        have hv_lt2 : |v 0| < 2 ∧ |v 1| < 2 :=
          ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)) (by linarith),
           lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)) (by linarith)⟩
        have hw_lt2 : |w.1 0| < 2 ∧ |w.1 1| < 2 :=
          ⟨lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w.1 (0 : Fin 2))
            (by linarith [mem_closedBall_zero_iff.mp w.2]),
           lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w.1 (1 : Fin 2))
            (by linarith [mem_closedBall_zero_iff.mp w.2])⟩
        have hn1 : ‖(s31cMerTubeTorusPt isB (s31cMerTubeSeamAlpha + t) 0).1‖ = 1 ∧
            ‖(s31cMerTubeTorusPt isB (s31cMerTubeSeamAlpha + t) 0).2‖ = 1 := by
          cases isB <;> simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        obtain ⟨h1a, h1b, _, _⟩ := torusThickInv_leftInverse_open hn1.1 hn1.2 hv_lt2.1 hv_lt2.2
        obtain ⟨h2a, h2b, _, _⟩ := torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 θ)
          (norm_eq_one_of_boundaryS1 φ) hw_lt2.1 hw_lt2.2
        have hθ_eq : (s31cMerTubeTorusPt isB (s31cMerTubeSeamAlpha + t) 0).1 = θ.1 := by
          rw [← h1a, ← h2a]; exact congrArg torusThickInvTheta hchart_eq
        have hφ_eq : (s31cMerTubeTorusPt isB (s31cMerTubeSeamAlpha + t) 0).2 = φ.1 := by
          rw [← h1b, ← h2b]; exact congrArg torusThickInvPhi hchart_eq
        have hlt := s31c_torusDistSq_lt_of_gt_seamAlpha isB ht0 ht_lt
        rw [hθ_eq, hφ_eq] at hlt
        exact not_lt_of_ge hQ hlt
      rcases hWs_sub htWs with (⟨z, ⟨q_h, ⟨_, hq_gt⟩, rfl⟩, hEq⟩ | ⟨z, hz_int, hEq⟩) | ⟨z, ⟨q_h, ⟨hq_seam, _⟩, rfl⟩, hEq⟩
      · have hq_K : handleToEuc4 q_h ∈ K_ret := by
          rw [hKret_eq]; exact ⟨q_h, fun m => (hq_gt m).le, rfl⟩
        have hΦ_eq : Φ_tr (γ t) = handleToEuc4 q_h :=
          hΦ_unique (γ t) (handleToEuc4 q_h) (Metric.self_subset_thickening hrF0 K_ret hq_K) hEq
        rw [hΦ_eq]
        change ((S1.δ k).1 j) ^ 2 < ‖euc4FstCLM (euc2ProdToEuc4 (q_h.1.1, q_h.2.1)) - (S1.C k).u j‖ ^ 2
        rw [s31c_euc4Fst_euc2Prod]
        exact sq_lt_sq' (by linarith [hq_gt j]) (hq_gt j)
      · exact False.elim (hnot_tor ⟨z, by
          rcases hz_int with ⟨p, ⟨hp1, _⟩, rfl⟩
          exact ⟨p, ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hp1, trivial⟩, rfl⟩, hEq⟩)
      · -- Seam points belong to `torusMap j '' modelPuncturedTorus4D` via `hbase_inter_torus`!
        have hmem_inter : G_tor (γ t) ∈ F_base '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) := ⟨handleToEuc4 q_h, ⟨q_h, hq_seam, rfl⟩, hEq⟩
        rw [← (S1.t k).hbase_inter_torus j] at hmem_inter
        exact False.elim (hnot_tor hmem_inter.2)
    have hnn : 0 ≤ inner ℝ (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0])) z_seam.1 := by
      by_contra hlt; push Not at hlt
      let slope := 2 * ((S1.δ k).1 j * inner ℝ z_seam.1 (s31cSeamBlockU Φ_tr q₀ (WithLp.toLp 2 ![1, 0])))
      have hslope_neg : slope < 0 := by
        dsimp only [slope]; rw [real_inner_comm]; nlinarith [hδj0]
      have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hsq_d))
        (show 0 < -slope / 2 by linarith)
      obtain ⟨t, ht_o, ht_gt, ht0⟩ := ((ho.filter_mono nhdsWithin_le_nhds).and
        (hgt_ev.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t))).exists
      have h0sq : ‖euc4FstCLM (Φ_tr (γ 0)) - (S1.C k).u j‖ ^ 2 = ((S1.δ k).1 j) ^ 2 := by
        rw [hval0, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
      have ht0' : (0 : ℝ) < t := ht0
      simp only [h0sq, sub_zero, Real.norm_eq_abs, abs_of_pos ht0', smul_eq_mul] at ht_o
      have := (abs_le.mp ht_o).2
      dsimp only [slope] at hslope_neg this
      nlinarith
    exact lt_of_le_of_ne hnn (Ne.symm (hM_alpha_ne v hv.le))
  -- Extend strict positivity `0 < inner (M_u v e₀) z_seam` to ALL `‖v‖ ≤ 1`:
  have hM_alpha_pos : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1),
      0 < inner ℝ (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v))
        (WithLp.toLp 2 ![1, 0])) z_seam.1 := fun v hv => by
    let g : Euc 2 → ℝ := fun w =>
      inner ℝ (s31cSeamBlockU Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], w))
        (WithLp.toLp 2 ![1, 0])) z_seam.1
    let seq : ℕ → Euc 2 := fun n => (1 - 1 / ((n : ℝ) + 2)) • v
    have hseq_lt : ∀ n : ℕ, ‖seq n‖ < 1 := fun n => by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hn).mpr (by linarith); linarith
      have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [div_pos zero_lt_one hn]
      dsimp only [seq]; rw [norm_smul, Real.norm_of_nonneg h1]; nlinarith [norm_nonneg v]
    have hseq_tend : Tendsto seq atTop (𝓝 v) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa [seq, one_smul] using h1.smul_const v
    have hg_cont : ContinuousAt g v := by
      let q_fn : Euc 2 → Euc4 := fun w => euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], w)
      have hq_cont : ContinuousAt q_fn v :=
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      have hfd_cont : ContinuousAt (fderiv ℝ Φ_tr) (q_fn v) :=
        (hWtr_cd.contDiffAt (hWtr_open.mem_nhds (hWtr_disc ⟨(_, v), ⟨rfl, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩))).continuousAt_fderiv (by simp)
      have hv_cont : ContinuousAt (fun w : Euc 2 =>
          s31cSeamBlockU Φ_tr (q_fn w) (WithLp.toLp 2 ![1, 0])) v :=
        euc4FstCLM.continuous.continuousAt.comp
          (((ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0))).continuous.continuousAt).comp
            (hfd_cont.comp (g := fderiv ℝ Φ_tr) hq_cont))
      exact (hv_cont.inner continuousAt_const)
    have hnn : 0 ≤ g v :=
      ge_of_tendsto (hg_cont.tendsto.comp hseq_tend) (Filter.Eventually.of_forall fun n => (hM_alpha_pos_open (seq n) (hseq_lt n)).le)
    exact lt_of_le_of_ne hnn (Ne.symm (hM_alpha_ne v hv))
  exact ⟨V_F, W_tr, Φ_tr, hVF_open, hrF_sub, Metric.self_subset_thickening hrF0 K_ret, hrF_inj,
    hWtr_open, hWtr_disc, hWtr_cd, hWtr_bij, hWtr_inj, hWtr_eq, hΦ_disc,
    fun v hv => ⟨hderiv_v v hv, hM_bij v hv, hM_psi_orth v hv, hM_alpha_pos v hv⟩⟩

end SeamTransitionChart

#print axioms s31cMerTubeSeamPt
#print axioms s31cSeamAlphaOfPsi_hasDerivAt_zero
#print axioms s31cSeamAlphaOfPsi_mem_bdry
#print axioms s31c_torusDistSq_lt_of_gt_seamAlpha
#print axioms s31c_seam_transition_chart

end Poincare4DModern.Core
