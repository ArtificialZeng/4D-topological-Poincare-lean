import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00A2_TwoBallPairing4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00C1_ShiftedGraphPullback4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_01_StereoPunctureModel4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module ChildBWire_02: Normal-Frame Alignment & Punctured Dual Sphere V2
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_02_FrameAlignAndPunctureCap4D`)

Converts any localized Round-1 dual-sphere bundle `ChildBWireRawDualSphere` + Euclidean
stereographic puncture model (`ChildBWire_01_StereoPunctureModel4D`) into a complete
`S31CSub25PuncturedDualSphereV2`:

1. **Contractible-Disc Normal-Frame Alignment (`childBWire_normal_deriv_matrix_family`)**:
   Since `S_fin.extMap (γ_punc v, w)` and `F_str (x_hit + w, v)` are both regular over the full
   contractible puncture disc `ball 0 (1 + 2 * ε_punc)`, the relative normal-frame Jacobian
   `A(v) : Euc 2 →L[ℝ] Euc 2` is globally smooth and invertible across the entire disc, with
   explicit smooth 2×2 Cramer inverse `A_inv(v) : Euc 2 →L[ℝ] Euc 2` (zero homotopy-group
   obstruction around the puncture circle!).
2. **Smooth Linear Collar Blend & Radial Clamp (`childBWire_puncturedDualSphereV2_of_raw`)**:
   Blends `S_fin.extMap (σ u, A_inv (v_safe u) w)` smoothly into `F_str (x_hit + w, v_col u)` across
   `[1 - 7*δ/12, 1 - 5*δ/12]`, extends globally via smooth radial clamps `clampU`, `clampW`, and
   selects a single small normal scale `ρ_punc = s_w > 0` certifying regularity (`bij_fderiv`),
   outer-collar injectivity (`hCollar_inj` via `r2b_injOn_open_nhds_of_compact`), all Stage-1 /
   Stage-2 / collar / `.localFill` / arrival-cylinder clearances, `hOpen_disj_innerShell`,
   `open_disj_bdy`, and paired transverse intersections via `s31s_twoBall_pairing_transport`!

All declarations depend strictly on standard Lean foundations.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

/-! ## Section 1: Localized Round-1 Dual-Sphere Input Bundle (`ChildBWireRawDualSphere`) -/

section ChildBWireRawStruct

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radii localized Round-1 dual-sphere bundle with straightened base crossing and embedded
equatorial puncture disc `γ_punc`, feeding `childBWire_puncturedDualSphereV2_of_raw`. -/
structure ChildBWireRawDualSphere
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ) where
  Th : S31SSheetPairingThresh η_sixth Qv hLift S1 sep k
  S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hFinDP : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2}.Finite
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_lt : r₀ < 1 / 4
  hr₀_le : r₀ ≤ Th.r_hit
  o_s : Bool → ClosedD2
  ho_pos : ∀ s, 0 < ‖(o_s s : Euc 2)‖
  ho_lt : ∀ s, ‖(o_s s : Euc 2)‖ < Th.ε_sheet
  hDP_in_sheets : ∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → S_fin.core p₁ = S_fin.core p₂ →
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u)
  hSheet_core_eq : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
    S_fin.core (swarmContractionCapParam s u) =
      (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u.1, (o_s s).1))
  hSheet_hits_only : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
    S_fin.core q = (sep.M_B1 m).disc.core v →
      ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q = swarmContractionCapParam s u
  hFraming_sub : Set.range S_fin.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hFraming_disj_body : Disjoint (Set.range S_fin.framing) Z_body
  hFraming_disj_foreignStage1 : ∀ l : Qv.Q.S.κ, l ≠ k →
    Disjoint (Set.range S_fin.framing) (S1.T l).stage.toThickened.thickening
  hFraming_disj_ownTori : ∀ j : Fin (S1.C k).g,
    Disjoint (Set.range S_fin.framing) ((S1.t k).torusMap j '' modelPuncturedTorus4D)
  hFraming_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range S_fin.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hFraming_disj_localFillGrope : Disjoint (Set.range S_fin.framing) (s2bLocalFillGropeUnion S1)
  hFraming_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hCore_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hCore_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  x_hit : ClosedD2
  hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2
  hx_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖
  Φ_str : SmoothEucDiffeo 4
  hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z
  r_str_box : ℝ
  hr_str_pos : 0 < r_str_box
  hΦ_fix_out : ∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
    Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)
  hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
    ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖
  ε_punc : ℝ
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  U_ret : Set Euc4
  hUret_open : IsOpen U_ret
  hUret_sub : euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
    Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret
  hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  hFstr_bij : ∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)
  hFstr_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  hRetBase_eq : ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
    (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
      Metric.closedBall (0 : Euc 2) 1)) = S1.B.swarmRetainedBase S1.ρ k
  γ_punc : Euc 2 → Euc 3
  hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc))
  hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1
  hγ_0 : γ_punc 0 = swarmContractionHitPole.1
  hγ_neck : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → |(γ_punc v) 2| < 1 / 2
  hγ_inj : Set.InjOn γ_punc (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc))
  hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v)
  hγ_core_eq : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1 + 2 * ε_punc),
    S_fin.core ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith [hε_pos]))⟩ =
      ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v))
  hγ_core_in_cball : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc →
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∈
      (Qv.Q.cornerChart k).chart.imgOpenBall
  hRet_graph_iff : ∀ (q : SphereS2) (u v : Euc 2),
    ‖u‖ ≤ 1 → (∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖) →
    ‖v‖ ≤ 1 + 2 * ε_punc →
    S_fin.core q = ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) →
      u = x_hit.1 ∧ q.1 = γ_punc v

end ChildBWireRawStruct

/-! ## Section 2: Elementary Differential-Topology Helpers -/

section ChildBWireDiffTopHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth radial clamp on `Euc 2`: equals `id` on `closedBall 0 r₁` and lands strictly inside
`ball 0 r₂` everywhere (whenever `0 < r₁ < r₂`). -/
def childBWireRadialClamp (r₁ r₂ : ℝ) (x : Euc 2) : Euc 2 :=
  let m := (r₁ + r₂) / 2
  let t := Real.smoothTransition ((‖x‖ ^ 2 - r₁ ^ 2) / (m ^ 2 - r₁ ^ 2))
  ((1 - t) + t * (m / Real.sqrt (‖x‖ ^ 2 + m ^ 2))) • x

lemma childBWireRadialClamp_contDiff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    ContDiff ℝ ∞ (childBWireRadialClamp r₁ r₂) := by
  unfold childBWireRadialClamp
  set m : ℝ := (r₁ + r₂) / 2
  have hm : 0 < m := by dsimp only [m]; linarith
  have hsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) := childBWire_contDiff_norm_sq_euc2
  have ht : ContDiff ℝ ∞ (fun x : Euc 2 => Real.smoothTransition ((‖x‖ ^ 2 - r₁ ^ 2) / (m ^ 2 - r₁ ^ 2))) :=
    Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _)
  have hrt : ContDiff ℝ ∞ (fun x : Euc 2 => Real.sqrt (‖x‖ ^ 2 + m ^ 2)) :=
    (hsq.add contDiff_const).sqrt fun x => by positivity
  have hfrac : ContDiff ℝ ∞ (fun x : Euc 2 => m / Real.sqrt (‖x‖ ^ 2 + m ^ 2)) :=
    contDiff_const.div hrt fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ((contDiff_const.sub ht).add (ht.mul hfrac)).smul contDiff_id

lemma childBWireRadialClamp_eq_self {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    {x : Euc 2} (hx : ‖x‖ ≤ r₁) : childBWireRadialClamp r₁ r₂ x = x := by
  unfold childBWireRadialClamp
  set m : ℝ := (r₁ + r₂) / 2
  have hden : 0 < m ^ 2 - r₁ ^ 2 := by dsimp only [m]; nlinarith
  have hle : (‖x‖ ^ 2 - r₁ ^ 2) / (m ^ 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle]; simp

lemma childBWireRadialClamp_norm_lt {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (x : Euc 2) :
    ‖childBWireRadialClamp r₁ r₂ x‖ < r₂ := by
  unfold childBWireRadialClamp
  set m : ℝ := (r₁ + r₂) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_lt : m < r₂ := by dsimp only [m]; linarith
  have hrt_pos : 0 < Real.sqrt (‖x‖ ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_gt_m : m ≤ Real.sqrt (‖x‖ ^ 2 + m ^ 2) := by
    rw [← Real.sqrt_sq hm_pos.le]; exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])
  have hrt_gt_x : ‖x‖ < Real.sqrt (‖x‖ ^ 2 + m ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by positivity)
  have hfrac_le : m / Real.sqrt (‖x‖ ^ 2 + m ^ 2) ≤ 1 := (div_le_one hrt_pos).mpr hrt_gt_m
  have hfrac_pos : 0 < m / Real.sqrt (‖x‖ ^ 2 + m ^ 2) := div_pos hm_pos hrt_pos
  set t := Real.smoothTransition ((‖x‖ ^ 2 - r₁ ^ 2) / (m ^ 2 - r₁ ^ 2))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  have hcoef_pos : 0 < (1 - t) + t * (m / Real.sqrt (‖x‖ ^ 2 + m ^ 2)) := by nlinarith
  rw [norm_smul, Real.norm_of_nonneg hcoef_pos.le]
  by_cases hxm : ‖x‖ ≤ m
  · have hcoef_le : (1 - t) + t * (m / Real.sqrt (‖x‖ ^ 2 + m ^ 2)) ≤ 1 := by nlinarith
    nlinarith [norm_nonneg x]
  · push Not at hxm
    have hden : 0 < m ^ 2 - r₁ ^ 2 := by dsimp only [m]; nlinarith
    have ht_one : t = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_le_div hden]; nlinarith [norm_nonneg x])
    rw [ht_one]; simp only [sub_self, zero_add, one_mul]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hrt_pos]
    calc m * ‖x‖ < m * Real.sqrt (‖x‖ ^ 2 + m ^ 2) := mul_lt_mul_of_pos_left hrt_gt_x hm_pos
      _ < r₂ * Real.sqrt (‖x‖ ^ 2 + m ^ 2) := mul_lt_mul_of_pos_right hm_lt hrt_pos

/-- Canonical linear embedding `w ↦ euc2ProdToEuc4 (0, w)`. -/
def childBWireSndInEuc4CLM : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))

lemma childBWireSndInEuc4CLM_apply (w : Euc 2) :
    childBWireSndInEuc4CLM w = euc2ProdToEuc4 (0, w) := rfl

lemma childBWire_fst_euc2Prod (u w : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, w)) = u := by
  ext i; fin_cases i <;> rfl

lemma childBWire_snd_euc2Prod (u w : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, w)) = w := by
  ext i; fin_cases i <;> rfl

/-- Regularity transfer from a regular `CInfFramedSphere` along any smooth `S²`-immersion `σ` and
any smooth family of invertible 2×2 normal frames `B : Euc 2 → (Euc 2 →L[ℝ] Euc 2)` at `(u₀, 0)`. -/
lemma childBWire_sphere_immersion_framed_reg
    {K_obs : Set M} (S : CInfFramedSphere M K_obs)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.framing (y, v)) ∘ sphereLocalFramedMap4D S y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {σ : Euc 2 → Euc 3} {B : Euc 2 → (Euc 2 →L[ℝ] Euc 2)} {u₀ : Euc 2}
    (hσ_cd : ContDiffAt ℝ ∞ σ u₀)
    (hσ_sph : ∀ᶠ u in 𝓝 u₀, ‖σ u‖ = 1)
    (hσ_imm : Function.Injective (fderiv ℝ σ u₀))
    (hB_cd : ContDiffAt ℝ ∞ B u₀)
    (hB_bij : Function.Bijective (B u₀)) :
    let F : Euc4 → M := fun z => S.extMap (σ (euc4FstCLM z), B (euc4FstCLM z) (euc4SndCLM z))
    let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
    Function.Bijective (fderiv ℝ (chartAt Euc4 (F z₀) ∘ F) z₀) := by
  intro F z₀
  let q₀ : SphereS2 := ⟨σ u₀, mem_sphere_zero_iff_norm.mpr hσ_sph.self_of_nhds⟩
  have hFz0 : F z₀ = S.core q₀ := by
    dsimp only [F, z₀]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
    exact S.extMap_eq q₀ ⟨0, mem_closedBall_self zero_le_one⟩
  let locS : Euc4 → M := sphereLocalFramedMap4D S q₀
  let e := chartAt Euc4 (S.core q₀)
  have hReg0 : Function.Bijective (fderiv ℝ (e ∘ locS) (euc2ProdToEuc4 (sphereLocalCoord4D q₀, 0))) :=
    hReg q₀ ⟨0, mem_closedBall_self zero_le_one⟩
  -- Explicit smooth stereographic coordinate inverse `uC : Euc 3 → Euc 2` near `q₀.1`
  let uC : Euc 3 → Euc 2 := fun p =>
    if 0 ≤ q₀.1 2 then WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]
    else WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]
  have huC_cd : ContDiffAt ℝ ∞ uC q₀.1 := by
    by_cases h0 : 0 ≤ q₀.1 2
    · have hden : 1 + q₀.1 2 ≠ 0 := by linarith
      have h0c : ContDiffAt ℝ ∞ (fun p : Euc 3 => p 0 / (1 + p 2)) q₀.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
      have h1c : ContDiffAt ℝ ∞ (fun p : Euc 3 => p 1 / (1 + p 2)) q₀.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
      have hpi : ContDiffAt ℝ ∞ (fun p : Euc 3 => fun i : Fin 2 => ![p 0 / (1 + p 2), p 1 / (1 + p 2)] i) q₀.1 :=
        contDiffAt_pi.mpr fun i => by fin_cases i; exact h0c; exact h1c
      have heq : uC = fun p : Euc 3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i : Fin 2 => ![p 0 / (1 + p 2), p 1 / (1 + p 2)] i) := by
        funext p; simp only [uC, h0, ↓reduceIte]; rfl
      rw [heq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp q₀.1 hpi
    · push Not at h0
      have hden : 1 - q₀.1 2 ≠ 0 := by linarith
      have h0c : ContDiffAt ℝ ∞ (fun p : Euc 3 => p 0 / (1 - p 2)) q₀.1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
      have h1c : ContDiffAt ℝ ∞ (fun p : Euc 3 => -(p 1 / (1 - p 2))) q₀.1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
          (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden).neg
      have hpi : ContDiffAt ℝ ∞ (fun p : Euc 3 => fun i : Fin 2 => ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))] i) q₀.1 :=
        contDiffAt_pi.mpr fun i => by fin_cases i; exact h0c; exact h1c
      have heq : uC = fun p : Euc 3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i : Fin 2 => ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))] i) := by
        funext p; simp only [uC, not_le.mpr h0, ↓reduceIte]; rfl
      rw [heq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp q₀.1 hpi
  have huC_q0 : uC q₀.1 = sphereLocalCoord4D q₀ := by
    by_cases h0 : 0 ≤ q₀.1 2 <;> simp [uC, sphereLocalCoord4D, h0]
  have huC_inv : ∀ᶠ p in 𝓝 q₀.1, ‖p‖ = 1 → sphereLocalParam4D q₀ (uC p) = p := by
    by_cases h0 : 0 ≤ q₀.1 2
    · filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
        (show (-1 : ℝ) < q₀.1 2 by linarith)] with p hp hnorm
      have hp' : -1 < p 2 := hp
      have hden : 1 + p 2 ≠ 0 := by linarith
      have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
        rw [← childBWire_euc3_norm_sq, hnorm]; norm_num
      have hst : stereoDenom (uC p) = 2 / (1 + p 2) := by
        simp only [stereoDenom, uC, h0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hden]; nlinarith
      simp only [sphereLocalParam4D, h0, ↓reduceIte, sphereS2HemispherePlus]
      ext i; fin_cases i
      · simp only [uC, h0, ↓reduceIte, hst, Matrix.cons_val_zero]; field_simp [hden]; ring
      · simp only [uC, h0, ↓reduceIte, hst, Matrix.cons_val_one]; field_simp [hden]; ring
      · simp only [uC, h0, ↓reduceIte, hst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        field_simp [hden]; nlinarith
    · push Not at h0
      filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const).mem_nhds
        (show q₀.1 2 < (1 : ℝ) by linarith)] with p hp hnorm
      have hp' : p 2 < 1 := hp
      have hden : 1 - p 2 ≠ 0 := by linarith
      have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
        rw [← childBWire_euc3_norm_sq, hnorm]; norm_num
      have hst : stereoDenom (WithLp.toLp 2 ![(uC p) 0, -(uC p) 1]) = 2 / (1 - p 2) := by
        simp only [stereoDenom, uC, not_le.mpr h0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
        field_simp [hden]; nlinarith
      simp only [sphereLocalParam4D, not_le.mpr h0, ↓reduceIte, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus]
      ext i; fin_cases i
      · simp only [uC, not_le.mpr h0, ↓reduceIte, hst, Matrix.cons_val_zero]; field_simp [hden]; ring
      · simp only [uC, not_le.mpr h0, ↓reduceIte, hst, Matrix.cons_val_one, neg_neg]; field_simp [hden]; ring
      · simp only [uC, not_le.mpr h0, ↓reduceIte, hst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, neg_neg]
        field_simp [hden]; nlinarith
  let h : Euc 2 → Euc 2 := fun u => uC (σ u)
  have hh_cd : ContDiffAt ℝ ∞ h u₀ := huC_cd.comp u₀ hσ_cd
  have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D q₀) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hparam_h_ev : (fun u => sphereLocalParam4D q₀ (h u)) =ᶠ[𝓝 u₀] σ := by
    filter_upwards [hσ_cd.continuousAt.preimage_mem_nhds huC_inv, hσ_sph] with u hu hnorm
    exact hu hnorm
  have hh_inj : Function.Injective (fderiv ℝ h u₀) := by
    have hcomp : fderiv ℝ σ u₀ = (fderiv ℝ (sphereLocalParam4D q₀) (h u₀)).comp (fderiv ℝ h u₀) := by
      rw [← hparam_h_ev.fderiv_eq]
      exact ((hparam_cd.differentiable (by simp) (h u₀)).hasFDerivAt.comp u₀
        (hh_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    intro a b hab
    apply hσ_imm
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
  let Ψ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (h (euc4FstCLM z), B (euc4FstCLM z) (euc4SndCLM z))
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ z₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun z : Euc4 => h (euc4FstCLM z)) z₀ := by
      have hf : euc4FstCLM z₀ = u₀ := childBWire_fst_euc2Prod u₀ 0
      exact (hf ▸ hh_cd).comp z₀ euc4FstCLM.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : Euc4 => B (euc4FstCLM z) (euc4SndCLM z)) z₀ := by
      have hf : euc4FstCLM z₀ = u₀ := childBWire_fst_euc2Prod u₀ 0
      exact ((hf ▸ hB_cd).comp z₀ euc4FstCLM.contDiff.contDiffAt).clm_apply euc4SndCLM.contDiff.contDiffAt
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z₀ (h1.prodMk h2)
  have hΨ_z0 : Ψ z₀ = euc2ProdToEuc4 (sphereLocalCoord4D q₀, 0) := by
    dsimp only [Ψ, z₀]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
    congr 1; exact Prod.ext huC_q0 rfl
  have hΨ_inj : Function.Injective (fderiv ℝ Ψ z₀) := by
    rw [injective_iff_map_eq_zero]; intro dz hdz
    let du := euc4FstCLM dz; let dw := euc4SndCLM dz
    have hdu0 : du = 0 := by
      have hfst_eq : (fun z : Euc4 => euc4FstCLM (Ψ z)) = fun z => h (euc4FstCLM z) := by
        funext z; exact childBWire_fst_euc2Prod _ _
      have hfd : fderiv ℝ (fun z => euc4FstCLM (Ψ z)) z₀ = (fderiv ℝ h u₀).comp euc4FstCLM := by
        rw [hfst_eq]
        have hf : euc4FstCLM z₀ = u₀ := childBWire_fst_euc2Prod u₀ 0
        exact ((hf ▸ (hh_cd.differentiableAt (by simp)).hasFDerivAt).comp z₀ euc4FstCLM.hasFDerivAt).fderiv
      have hfd2 : fderiv ℝ (fun z => euc4FstCLM (Ψ z)) z₀ = euc4FstCLM.comp (fderiv ℝ Ψ z₀) :=
        (euc4FstCLM.hasFDerivAt.comp z₀ (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hzero : fderiv ℝ h u₀ du = 0 := by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L dz) (hfd.symm.trans hfd2)
        simpa [du, hdz] using this
      exact hh_inj (hzero.trans (map_zero _).symm)
    have hdz_eq : dz = euc2ProdToEuc4 (0, dw) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dz]; exact congrArg euc2ProdToEuc4 (Prod.ext hdu0 rfl)
    have hdw0 : dw = 0 := by
      have hcurve : (fun t : ℝ => euc4SndCLM (Ψ (z₀ + t • dz))) = fun t : ℝ => t • B u₀ dw := by
        funext t
        have h1 : euc4FstCLM (z₀ + t • dz) = u₀ := by
          rw [map_add, map_smul, childBWire_fst_euc2Prod, show euc4FstCLM dz = 0 from hdu0, smul_zero, add_zero]
        have h2 : euc4SndCLM (z₀ + t • dz) = t • dw := by
          rw [map_add, map_smul, childBWire_snd_euc2Prod, zero_add]
        dsimp only [Ψ]; rw [childBWire_snd_euc2Prod, h1, h2, map_smul]
      have hd1 : HasDerivAt (fun t : ℝ => euc4SndCLM (Ψ (z₀ + t • dz))) (B u₀ dw) (0 : ℝ) := by
        rw [hcurve]; simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (B u₀ dw)
      have hd2 : HasDerivAt (fun t : ℝ => euc4SndCLM (Ψ (z₀ + t • dz))) (euc4SndCLM (fderiv ℝ Ψ z₀ dz)) (0 : ℝ) := by
        have hlin : HasDerivAt (fun t : ℝ => z₀ + t • dz) dz (0 : ℝ) := by
          simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z₀
        have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ z₀) (z₀ + (0 : ℝ) • dz) := by
          simp only [zero_smul, add_zero]; exact (hΨ_cd.differentiableAt (by simp)).hasFDerivAt
        exact euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hΨ0.comp_hasDerivAt (0 : ℝ) hlin)
      have hBw0 : B u₀ dw = 0 := (hd1.unique hd2).trans (by rw [hdz, map_zero])
      exact hB_bij.1 (hBw0.trans (map_zero _).symm)
    rw [hdz_eq, hdw0]; ext i; fin_cases i <;> rfl
  have hΨ_bij : Function.Bijective (fderiv ℝ Ψ z₀) :=
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hΨ_inj⟩
  have hF_ev : (chartAt Euc4 (F z₀) ∘ F) =ᶠ[𝓝 z₀] ((e ∘ locS) ∘ Ψ) := by
    rw [hFz0]
    filter_upwards [euc4FstCLM.continuous.continuousAt.preimage_mem_nhds
      (show {u : Euc 2 | sphereLocalParam4D q₀ (h u) = σ u} ∈ 𝓝 (euc4FstCLM z₀) by
        rw [childBWire_fst_euc2Prod]; exact hparam_h_ev)] with z hz
    change e (S.extMap (σ (euc4FstCLM z), B (euc4FstCLM z) (euc4SndCLM z))) =
      e (S.extMap (sphereLocalParam4D q₀ (euc4FstCLM (Ψ z)), euc4SndCLM (Ψ z)))
    dsimp only [Ψ]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, hz]
  have hlocS_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ locS :=
    S.contMDiff_extMap.comp
      ((hparam_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).contMDiff
  have he_locS_diff : DifferentiableAt ℝ (e ∘ locS) (Ψ z₀) := by
    have hloc_at : locS (Ψ z₀) = S.core q₀ := by
      rw [hΨ_z0]; dsimp only [locS, sphereLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
      exact S.extMap_eq q₀ ⟨0, mem_closedBall_self zero_le_one⟩
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (locS (Ψ z₀)) := by
      rw [hloc_at]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp (Ψ z₀) (hlocS_sm (Ψ z₀)))).differentiableAt (by simp)
  have hfd_eq : fderiv ℝ (chartAt Euc4 (F z₀) ∘ F) z₀ =
      (fderiv ℝ (e ∘ locS) (Ψ z₀)).comp (fderiv ℝ Ψ z₀) := by
    rw [hF_ev.fderiv_eq]
    exact (he_locS_diff.hasFDerivAt.comp z₀ (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hfd_eq, hΨ_z0]
  exact hReg0.comp hΨ_bij

/-- Local injectivity on `StandardHandle` from everywhere bijective `fderiv` of global smooth `E`. -/
lemma childBWire_locally_injective_of_bij_fderiv
    {E : Euc4 → M}
    (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    (hE_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)))
    (p₀ : StandardHandle) :
    ∃ U ∈ 𝓝 p₀, Set.InjOn (fun p : StandardHandle => E (handleToEuc4 p)) U := by
  let z₀ := handleToEuc4 p₀
  let e := chartAt Euc4 (E z₀)
  let g : Euc4 → Euc4 := e ∘ E
  have hg_cd : ContDiffAt ℝ ∞ g z₀ := by
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (E z₀) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    exact contMDiffAt_iff_contDiffAt.mp (he_at.comp z₀ (hE_sm z₀))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ g z₀).toLinearMap (hE_bij p₀)).toContinuousLinearEquiv
  have hfd : HasFDerivAt g (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ g z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [this]; exact (hg_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hg_cd.toOpenPartialHomeomorph g hfd (by simp)
  have hz0_src : z₀ ∈ ph.source := hg_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hph_coe : ∀ z, ph z = g z := fun z => congrFun (hg_cd.toOpenPartialHomeomorph_coe hfd (by simp)) z
  have hcont_h : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
    continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  refine ⟨handleToEuc4 ⁻¹' ph.source, (ph.open_source.preimage hcont_h).mem_nhds hz0_src,
    fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  have hph_eq : ph (handleToEuc4 p₁) = ph (handleToEuc4 p₂) := by
    rw [hph_coe, hph_coe]; exact congrArg e hEq
  have hz_eq : handleToEuc4 p₁ = handleToEuc4 p₂ := ph.injOn hp₁ hp₂ hph_eq
  have h1 : (p₁.1 : Euc 2) = (p₂.1 : Euc 2) := by
    simpa [handleToEuc4, childBWire_fst_euc2Prod] using congrArg euc4FstCLM hz_eq
  have h2 : (p₁.2 : Euc 2) = (p₂.2 : Euc 2) := by
    simpa [handleToEuc4, childBWire_snd_euc2Prod] using congrArg euc4SndCLM hz_eq
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Openness of regularity: if `E_1` is `ContMDiffOn ∞` on open `U` and has bijective `fderiv` at
every `(u, 0)` for `u` in compact `K_u`, then there exists `r_reg > 0` such that `E_1` has bijective
`fderiv` everywhere on `K_u × ball 0 r_reg` (in fact on `thickening r_reg (K_u × {0}) ⊆ U`). -/
lemma childBWire_exists_reg_tube
    {E₁ : Euc4 → M} {U : Set Euc4} {K_u : Set (Euc 2)}
    (hU_open : IsOpen U) (hKu_cpt : IsCompact K_u)
    (hSlice_sub : euc2ProdToEuc4 '' (K_u ×ˢ {(0 : Euc 2)}) ⊆ U)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₁ U)
    (hE_bij0 : ∀ u ∈ K_u, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (E₁ (euc2ProdToEuc4 (u, 0))) ∘ E₁) (euc2ProdToEuc4 (u, 0)))) :
    ∃ r_reg : ℝ, 0 < r_reg ∧
      Metric.thickening r_reg (euc2ProdToEuc4 '' (K_u ×ˢ {(0 : Euc 2)})) ⊆ U ∧
      ∀ z ∈ Metric.thickening r_reg (euc2ProdToEuc4 '' (K_u ×ˢ {(0 : Euc 2)})),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ z) ∘ E₁) z) := by
  classical
  -- At each `z₀ = (u, 0)`, `det (fderiv (e₀ ∘ E₁) z) ≠ 0` is open in `z`, and chart change preserves bijectivity!
  have hPt : ∀ u ∈ K_u, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball (euc2ProdToEuc4 (u, 0)) ρ ⊆ U ∧
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 (u, 0)) ρ,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ z) ∘ E₁) z) := by
    intro u hu
    let z₀ := euc2ProdToEuc4 (u, 0)
    have hz₀_U : z₀ ∈ U := hSlice_sub ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩
    let e₀ := chartAt Euc4 (E₁ z₀)
    have hW0_open : IsOpen (U ∩ E₁ ⁻¹' e₀.source) :=
      hE_cd.continuousOn.isOpen_inter_preimage hU_open e₀.open_source
    have hz₀_W0 : z₀ ∈ U ∩ E₁ ⁻¹' e₀.source := ⟨hz₀_U, mem_chart_source Euc4 _⟩
    have hg_cd : ContDiffOn ℝ ∞ (e₀ ∘ E₁) (U ∩ E₁ ⁻¹' e₀.source) := by
      intro z hz
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (E₁ z) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hz.2
      exact (contMDiffAt_iff_contDiffAt.mp
        (he_at.comp z (hE_cd.contMDiffAt (hU_open.mem_nhds hz.1)))).contDiffWithinAt
    let detF (z : Euc4) : ℝ := LinearMap.det (fderiv ℝ (e₀ ∘ E₁) z).toLinearMap
    have hdet_cont : ContinuousOn detF (U ∩ E₁ ⁻¹' e₀.source) := by
      have hfd_cont : ContinuousOn (fderiv ℝ (e₀ ∘ E₁)) (U ∩ E₁ ⁻¹' e₀.source) := by
        have h1 := hg_cd.continuousOn_fderivWithin hW0_open.uniqueDiffOn (by simp)
        refine h1.congr fun z hz => (fderivWithin_of_isOpen hW0_open hz).symm
      let b4 : Module.Basis (Fin 4) ℝ Euc4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      have hEq : detF = fun z => Matrix.det (fun i j : Fin 4 => ((fderiv ℝ (e₀ ∘ E₁) z) (b4 j)) i) := by
        funext z
        change LinearMap.det (fderiv ℝ (e₀ ∘ E₁) z).toLinearMap = _
        rw [← LinearMap.det_toMatrix b4]; congr 1; ext i j
        simp [b4, LinearMap.toMatrix_apply]
      rw [hEq]
      refine continuous_det.comp_continuousOn (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ Euc4 (b4 j)).continuous).comp_continuousOn hfd_cont
    have hdet0_ne : detF z₀ ≠ 0 := by
      let eq0 : Euc4 ≃ₗ[ℝ] Euc4 := LinearEquiv.ofBijective (fderiv ℝ (e₀ ∘ E₁) z₀).toLinearMap (hE_bij0 u hu)
      have h1 : LinearMap.det (eq0.symm.toLinearMap.comp eq0.toLinearMap) = 1 := by
        rw [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; exact LinearMap.det_id
      rw [LinearMap.det_comp] at h1; exact right_ne_zero_of_mul_eq_one h1
    have hOpen_good : IsOpen ((U ∩ E₁ ⁻¹' e₀.source) ∩ detF ⁻¹' {(0 : ℝ)}ᶜ) :=
      hdet_cont.isOpen_inter_preimage hW0_open isClosed_singleton.isOpen_compl
    obtain ⟨ρ, hρ0, hρ_sub⟩ := Metric.isOpen_iff.mp hOpen_good z₀ ⟨hz₀_W0, hdet0_ne⟩
    refine ⟨ρ, hρ0, fun z hz => (hρ_sub hz).1.1, fun z hz => ?_⟩
    have hz_W0 : z ∈ U ∩ E₁ ⁻¹' e₀.source := (hρ_sub hz).1
    have hdet_ne : LinearMap.det (fderiv ℝ (e₀ ∘ E₁) z).toLinearMap ≠ 0 := (hρ_sub hz).2
    have hbij_e0 : Function.Bijective (fderiv ℝ (e₀ ∘ E₁) z) := by
      have hu_det : IsUnit (LinearMap.det (fderiv ℝ (e₀ ∘ E₁) z).toLinearMap) := isUnit_iff_ne_zero.mpr hdet_ne
      exact (LinearMap.isUnit_iff_isUnit_det (fderiv ℝ (e₀ ∘ E₁) z).toLinearMap).mpr hu_det |> fun hu =>
        (Module.End.isUnit_iff.mp hu)
    -- Transfer bijectivity from `e₀` to `chartAt Euc4 (E₁ z)` via smooth chart transition!
    let ez := chartAt Euc4 (E₁ z)
    let tr : Euc4 → Euc4 := ez ∘ e₀.symm
    let trInv : Euc4 → Euc4 := e₀ ∘ ez.symm
    have htr_cd : ContDiffAt ℝ ∞ tr (e₀ (E₁ z)) := by
      have hmem : e₀ (E₁ z) ∈ (e₀.symm.trans ez).source := ⟨e₀.map_source hz_W0.2, by
        rw [e₀.left_inv hz_W0.2]; exact mem_chart_source Euc4 _⟩
      exact contDiffWithinAt_univ.mp ((IsManifold.maximalAtlas_mem_contDiffGroupoid (I := 𝓘(ℝ, Euc4)) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)).1.contDiffWithinAt hmem |>.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset ((e₀.symm.trans ez).open_source.mem_nhds hmem) (fun _ _ => trivial)))
    have htrInv_cd : ContDiffAt ℝ ∞ trInv (ez (E₁ z)) := by
      have hmem : ez (E₁ z) ∈ (ez.symm.trans e₀).source := ⟨ez.map_source (mem_chart_source Euc4 _), by
        rw [ez.left_inv (mem_chart_source Euc4 _)]; exact hz_W0.2⟩
      exact contDiffWithinAt_univ.mp ((IsManifold.maximalAtlas_mem_contDiffGroupoid (I := 𝓘(ℝ, Euc4)) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)).1.contDiffWithinAt hmem |>.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset ((ez.symm.trans e₀).open_source.mem_nhds hmem) (fun _ _ => trivial)))
    have htr_ev : (ez ∘ E₁) =ᶠ[𝓝 z] (tr ∘ (e₀ ∘ E₁)) := by
      filter_upwards [hW0_open.mem_nhds hz_W0] with y hy
      change ez (E₁ y) = ez (e₀.symm (e₀ (E₁ y))); rw [e₀.left_inv hy.2]
    have htr_bij : Function.Bijective (fderiv ℝ tr (e₀ (E₁ z))) := by
      have hcomp_id : (trInv ∘ tr) =ᶠ[𝓝 (e₀ (E₁ z))] id := by
        filter_upwards [(e₀.symm.trans ez).open_source.mem_nhds
          ⟨e₀.map_source hz_W0.2, by rw [e₀.left_inv hz_W0.2]; exact mem_chart_source Euc4 _⟩] with y hy
        change e₀ (ez.symm (ez (e₀.symm y))) = y
        rw [ez.left_inv hy.2, e₀.right_inv hy.1]
      have htr_val : tr (e₀ (E₁ z)) = ez (E₁ z) := by
        change ez (e₀.symm (e₀ (E₁ z))) = ez (E₁ z); rw [e₀.left_inv hz_W0.2]
      have hchain : (fderiv ℝ trInv (ez (E₁ z))).comp (fderiv ℝ tr (e₀ (E₁ z))) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_id (𝕜 := ℝ) (x := e₀ (E₁ z)), ← hcomp_id.fderiv_eq]
        exact ((htr_val ▸ htrInv_cd.differentiableAt (by simp)).hasFDerivAt.comp (e₀ (E₁ z))
          (htr_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hinj : Function.Injective (fderiv ℝ tr (e₀ (E₁ z))) := fun a b hab => by
        have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hchain
        have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hchain
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
        rw [← h, ← h', hab]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hfd_ez : fderiv ℝ (ez ∘ E₁) z = (fderiv ℝ tr (e₀ (E₁ z))).comp (fderiv ℝ (e₀ ∘ E₁) z) := by
      rw [htr_ev.fderiv_eq]
      exact ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp z
        ((hg_cd.contDiffAt (hW0_open.mem_nhds hz_W0)).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd_ez]; exact htr_bij.comp hbij_e0
  let K_sl : Set Euc4 := euc2ProdToEuc4 '' (K_u ×ˢ {(0 : Euc 2)})
  have hKsl_cpt : IsCompact K_sl := (hKu_cpt.prod isCompact_singleton).image continuous_euc2ProdToEuc4
  let U_reg : Set Euc4 := ⋃ (u : K_u), Metric.ball (euc2ProdToEuc4 (u.1, 0)) (Classical.choose (hPt u.1 u.2))
  have hUreg_open : IsOpen U_reg := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hKsl_sub : K_sl ⊆ U_reg := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (Classical.choose_spec (hPt u hu)).1⟩
  have hUreg_sub : U_reg ⊆ U := by
    rintro z hz; rcases Set.mem_iUnion.mp hz with ⟨u, hzu⟩
    exact (Classical.choose_spec (hPt u.1 u.2)).2.1 hzu
  have hUreg_bij : ∀ z ∈ U_reg, Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ z) ∘ E₁) z) := by
    intro z hz; rcases Set.mem_iUnion.mp hz with ⟨u, hzu⟩
    exact (Classical.choose_spec (hPt u.1 u.2)).2.2 z hzu
  obtain ⟨r_reg, hr0, hr_sub⟩ := hKsl_cpt.exists_thickening_subset_open hUreg_open hKsl_sub
  exact ⟨r_reg, hr0, hr_sub.trans hUreg_sub, fun z hz => hUreg_bij z (hr_sub hz)⟩

/-- Uniform small normal scale avoiding a closed obstacle `Z` over compact base `K_u`. -/
lemma childBWire_exists_small_scale_avoid_closed
    {F : Euc4 → M} {K_u : Set (Euc 2)} {r_w : ℝ} {Z : Set M}
    (hKu_cpt : IsCompact K_u) (hrw : 0 < r_w) (hZ_cl : IsClosed Z)
    (hF_cont : ContinuousOn F (euc2ProdToEuc4 '' (K_u ×ˢ Metric.ball (0 : Euc 2) r_w)))
    (h0 : ∀ u ∈ K_u, F (euc2ProdToEuc4 (u, 0)) ∉ Z) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < r_w ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → ∀ u ∈ K_u, ∀ w : Euc 2, ‖w‖ ≤ 1 →
        F (euc2ProdToEuc4 (u, s • w)) ∉ Z := by
  let r_half : ℝ := r_w / 2
  have hrh_pos : 0 < r_half := half_pos hrw
  let K_dom : Set (Euc 2 × Euc 2) := K_u ×ˢ Metric.closedBall (0 : Euc 2) r_half
  have hKdom_cpt : IsCompact K_dom := hKu_cpt.prod (isCompact_closedBall _ _)
  have hKdom_sub : euc2ProdToEuc4 '' K_dom ⊆ euc2ProdToEuc4 '' (K_u ×ˢ Metric.ball (0 : Euc 2) r_w) :=
    Set.image_mono (Set.prod_mono Subset.rfl (Metric.closedBall_subset_ball (by dsimp only [r_half]; linarith)))
  have hF_dom : ContinuousOn (fun p : Euc 2 × Euc 2 => F (euc2ProdToEuc4 p)) K_dom :=
    (hF_cont.mono hKdom_sub).comp continuous_euc2ProdToEuc4.continuousOn (Set.mapsTo_image _ _)
  let S_bad : Set (Euc 2 × Euc 2) := {p ∈ K_dom | F (euc2ProdToEuc4 p) ∈ Z}
  have hSbad_cpt : IsCompact S_bad :=
    hKdom_cpt.of_isClosed_subset (hF_dom.preimage_isClosed_of_isClosed hKdom_cpt.isClosed hZ_cl) fun _ h => h.1
  by_cases hne : S_bad.Nonempty
  · obtain ⟨pmin, hpmin, hmin⟩ := hSbad_cpt.exists_isMinOn hne (continuous_snd.norm).continuousOn
    have hp2_pos : 0 < ‖pmin.2‖ := lt_of_le_of_ne (norm_nonneg _) fun h => by
      have hp0 : pmin.2 = 0 := norm_eq_zero.mp h.symm
      have hbad : F (euc2ProdToEuc4 (pmin.1, 0)) ∈ Z := by rw [← hp0]; exact hpmin.2
      exact h0 pmin.1 hpmin.1.1 hbad
    refine ⟨min (r_half / 2) (‖pmin.2‖ / 2), lt_min (half_pos hrh_pos) (half_pos hp2_pos),
      lt_of_le_of_lt (min_le_left _ _) (by dsimp only [r_half]; linarith), fun s hs0 hsle u hu w hw hZ => ?_⟩
    have hsw_le : ‖s • w‖ ≤ r_half := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      have hs1 : s ≤ r_half / 2 := hsle.trans (min_le_left _ _)
      nlinarith [norm_nonneg w]
    have hge := hmin (show (u, s • w) ∈ S_bad from ⟨⟨hu, mem_closedBall_zero_iff.mpr hsw_le⟩, hZ⟩)
    have hsw_lt : ‖s • w‖ < ‖pmin.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      have hs2 : s ≤ ‖pmin.2‖ / 2 := hsle.trans (min_le_right _ _)
      nlinarith [norm_nonneg w]
    exact not_lt_of_ge hge hsw_lt
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨r_half / 2, half_pos hrh_pos, by dsimp only [r_half]; linarith, fun s hs0 hsle u hu w hw hZ => ?_⟩
    have hsw_le : ‖s • w‖ ≤ r_half := by
      rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [norm_nonneg w]
    have hm : (u, s • w) ∈ S_bad := ⟨⟨hu, mem_closedBall_zero_iff.mpr hsw_le⟩, hZ⟩
    rw [hne] at hm; exact hm

/-- Uniform small normal scale avoiding a closed obstacle `Z` on the first factor
`F (x_hit + s • w, v)` over compact `K_v`. -/
lemma childBWire_exists_small_scale_fst_avoid_closed
    {F : Euc4 → M} {x₀ : Euc 2} {r_u : ℝ} {K_v : Set (Euc 2)} {Z : Set M}
    (hKv_cpt : IsCompact K_v) (hru : 0 < r_u) (hZ_cl : IsClosed Z)
    (hF_cont : ContinuousOn F (euc2ProdToEuc4 '' (Metric.ball x₀ r_u ×ˢ K_v)))
    (h0 : ∀ v ∈ K_v, F (euc2ProdToEuc4 (x₀, v)) ∉ Z) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < r_u ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → ∀ w : Euc 2, ‖w‖ ≤ 1 → ∀ v ∈ K_v,
        F (euc2ProdToEuc4 (x₀ + s • w, v)) ∉ Z := by
  let G : Euc4 → M := fun z => F (euc2ProdToEuc4 (x₀ + euc4SndCLM z, euc4FstCLM z))
  have hG_cont : ContinuousOn G (euc2ProdToEuc4 '' (K_v ×ˢ Metric.ball (0 : Euc 2) r_u)) := by
    refine hF_cont.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_const.add euc4SndCLM.continuous).prodMk euc4FstCLM.continuous)).continuousOn ?_
    rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
    refine ⟨(x₀ + w, v), ⟨?_, hv⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hw
    · simp only [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
  obtain ⟨s₀, hs0, hslt, hok⟩ := childBWire_exists_small_scale_avoid_closed hKv_cpt hru hZ_cl hG_cont
    fun v hv => by
      dsimp only [G]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, add_zero]; exact h0 v hv
  refine ⟨s₀, hs0, hslt, fun s hs0' hsle w hw v hv => ?_⟩
  have := hok s hs0' hsle v hv w hw
  dsimp only [G] at this; rwa [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod] at this

/-- Radial collar coordinate map `u ↦ γ_rad ‖u‖ • (‖u‖⁻¹ • u)` has bijective `fderiv` wherever
`0 < ‖u‖`, `0 < γ_rad ‖u‖`, and `deriv γ_rad ‖u‖ < 0`. -/
lemma childBWire_radial_collar_bij_fderiv
    {γ_rad : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hγ_cd : ContDiffOn ℝ ∞ γ_rad I)
    {u : Euc 2} (hu0 : 0 < ‖u‖) (huI : ‖u‖ ∈ I)
    (hγ_pos : 0 < γ_rad ‖u‖) (hγ_neg : deriv γ_rad ‖u‖ < 0) :
    Function.Bijective (fderiv ℝ (fun x : Euc 2 => γ_rad ‖x‖ • (‖x‖⁻¹ • x)) u) := by
  let ρ : ℝ := ‖u‖
  let θ : Euc 2 := ρ⁻¹ • u
  let θp : Euc 2 := WithLp.toLp 2 ![-θ 1, θ 0]
  have hθ_norm : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne']
  have hθp_norm : ‖θp‖ = 1 := by
    have hsq : ‖θp‖ ^ 2 = ‖θ‖ ^ 2 := by rw [childBWire_euc2_norm_sq, childBWire_euc2_norm_sq]; simp [θp]; ring
    nlinarith [norm_nonneg θp, hθ_norm]
  have hθ_orth : ⟪θ, θp⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [θp]; ring
  let G (x : Euc 2) : Euc 2 := γ_rad ‖x‖ • (‖x‖⁻¹ • x)
  have hnorm_cdAt : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) u := by
    have h := (Real.contDiffAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)).comp u childBWire_contDiff_norm_sq_euc2.contDiffAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
  have hG_cd : ContDiffAt ℝ ∞ G u :=
    ((hγ_cd.contDiffAt (hI_open.mem_nhds huI)).comp u hnorm_cdAt).smul ((hnorm_cdAt.inv hu0.ne').smul contDiffAt_id)
  have hfd_θ : fderiv ℝ G u θ = deriv γ_rad ρ • θ := by
    have hγ_ev : (fun t : ℝ => G (u + t • θ)) =ᶠ[𝓝 0] fun t : ℝ => γ_rad (ρ + t) • θ := by
      filter_upwards [(continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show (0 : ℝ) < ρ + 0 by linarith))] with t ht
      have ht' : 0 < ρ + t := ht
      have hpt : u + t • θ = (ρ + t) • θ := by
        have hu_eq : u = ρ • θ := by dsimp only [θ, ρ]; rw [smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
        conv_lhs => rw [hu_eq]
        rw [← add_smul]
      have hn : ‖u + t • θ‖ = ρ + t := by
        rw [hpt, norm_smul, Real.norm_of_nonneg ht'.le, hθ_norm, mul_one]
      dsimp only [G]; rw [hn, hpt, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
    have h1 : HasDerivAt (fun t : ℝ => G (u + t • θ)) (deriv γ_rad ρ • θ) (0 : ℝ) := by
      have hadd : HasDerivAt (fun t : ℝ => ρ + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add ρ
      have hr : HasDerivAt γ_rad (deriv γ_rad ρ) (ρ + 0) := by
        rw [add_zero]; exact ((hγ_cd.contDiffAt (hI_open.mem_nhds huI)).differentiableAt (by simp)).hasDerivAt
      have hd : HasDerivAt (fun t : ℝ => γ_rad (ρ + t)) (deriv γ_rad ρ) (0 : ℝ) := by
        simpa using hr.comp (0 : ℝ) hadd
      exact (hd.smul_const θ).congr_of_eventuallyEq hγ_ev
    have h2 : HasDerivAt (fun t : ℝ => G (u + t • θ)) (fderiv ℝ G u θ) (0 : ℝ) := by
      have hlin : HasDerivAt (fun t : ℝ => u + t • θ) θ (0 : ℝ) := by
        simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const θ).const_add u
      have hG : HasFDerivAt G (fderiv ℝ G u) (u + (0 : ℝ) • θ) := by
        simp only [zero_smul, add_zero]; exact (hG_cd.differentiableAt (by simp)).hasFDerivAt
      exact hG.comp_hasDerivAt (0 : ℝ) hlin
    exact h2.unique h1
  have hfd_θp : fderiv ℝ G u θp = (γ_rad ρ / ρ) • θp := by
    have hγ_t (t : ℝ) : G (ρ • (Real.cos t • θ + Real.sin t • θp)) =
        γ_rad ρ • (Real.cos t • θ + Real.sin t • θp) := by
      have hcs := Real.cos_sq_add_sin_sq t
      have hunit : ‖Real.cos t • θ + Real.sin t • θp‖ = 1 := by
        have hnc : ‖Real.cos t • θ‖ = |Real.cos t| := by rw [norm_smul, Real.norm_eq_abs, hθ_norm, mul_one]
        have hns : ‖Real.sin t • θp‖ = |Real.sin t| := by rw [norm_smul, Real.norm_eq_abs, hθp_norm, mul_one]
        have hsq : ‖Real.cos t • θ + Real.sin t • θp‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, hnc, hns, inner_smul_left, inner_smul_right, hθ_orth]; simp [sq_abs]; linarith
        nlinarith [norm_nonneg (Real.cos t • θ + Real.sin t • θp)]
      have hn : ‖ρ • (Real.cos t • θ + Real.sin t • θp)‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg hu0.le, hunit, mul_one]
      dsimp only [G]; rw [hn, smul_smul, inv_mul_cancel₀ hu0.ne', one_smul]
    have hcur : HasDerivAt (fun t : ℝ => Real.cos t • θ + Real.sin t • θp) θp (0 : ℝ) := by
      simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using
        ((Real.hasDerivAt_cos 0).smul_const θ).add ((Real.hasDerivAt_sin 0).smul_const θp)
    have h1 : HasDerivAt (fun t : ℝ => G (ρ • (Real.cos t • θ + Real.sin t • θp))) (γ_rad ρ • θp) (0 : ℝ) := by
      simp_rw [hγ_t]; exact hcur.const_smul (γ_rad ρ)
    have h0 : ρ • (Real.cos 0 • θ + Real.sin 0 • θp) = u := by
      simp [θ, ρ, smul_smul, mul_inv_cancel₀ hu0.ne']
    have h2 : HasDerivAt (fun t : ℝ => G (ρ • (Real.cos t • θ + Real.sin t • θp))) (fderiv ℝ G u (ρ • θp)) (0 : ℝ) := by
      have hF : HasFDerivAt G (fderiv ℝ G u) (ρ • (Real.cos 0 • θ + Real.sin 0 • θp)) := by
        rw [h0]; exact (hG_cd.differentiableAt (by simp)).hasFDerivAt
      exact hF.comp_hasDerivAt (0 : ℝ) (hcur.const_smul ρ)
    have heq := h2.unique h1; rw [map_smul] at heq
    have hsc := congrArg (fun w : Euc 2 => ρ⁻¹ • w) heq
    dsimp only at hsc
    rw [smul_smul, inv_mul_cancel₀ hu0.ne', one_smul, smul_smul] at hsc
    rw [hsc, div_eq_mul_inv, mul_comm]
  have hinj : Function.Injective (fderiv ℝ G u) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    let α : ℝ := ⟪v, θ⟫; let β : ℝ := ⟪v, θp⟫
    have hv_dec : v = α • θ + β • θp := by
      ext i; fin_cases i
      · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.add_apply,
          PiLp.smul_apply, θp, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, star_trivial]
        have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
        nlinarith
      · simp only [α, β, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.add_apply,
          PiLp.smul_apply, θp, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, star_trivial]
        have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← childBWire_euc2_norm_sq, hθ_norm]; norm_num
        nlinarith
    have hv' : α • fderiv ℝ G u θ + β • fderiv ℝ G u θp = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, ← hv_dec]; exact hv
    rw [hfd_θ, hfd_θp] at hv'
    have hip1 := congrArg (fun w : Euc 2 => ⟪θ, w⟫) hv'
    have hip2 := congrArg (fun w : Euc 2 => ⟪θp, w⟫) hv'
    simp only [inner_zero_right, inner_add_right, inner_smul_right, hθ_orth, real_inner_comm θp θ,
      mul_zero, add_zero, zero_add, real_inner_self_eq_norm_sq, hθ_norm, hθp_norm, one_pow, mul_one] at hip1 hip2
    have hα0 : α = 0 := (mul_eq_zero.mp hip1).resolve_right hγ_neg.ne
    have hβ0 : β = 0 := (mul_eq_zero.mp hip2).resolve_right (div_pos hγ_pos hu0).ne'
    rw [hv_dec, hα0, hβ0]; simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Explicit smooth 2×2 Cramer inverse family `A_inv : ball 0 R → (Euc 2 →L[ℝ] Euc 2)` for the
normal derivative block `A(v) w := euc4FstCLM (fderiv ℝ P_loc (v, 0) (0, w))` on the entire
contractible puncture disc `ball 0 R`. -/
lemma childBWire_normal_deriv_matrix_family
    {P_loc : Euc4 → Euc4} {Ω_P : Set Euc4} {x_hit : Euc 2} {R : ℝ}
    (hΩ_open : IsOpen Ω_P) (hR_pos : 0 < R)
    (hSlice_sub : ∀ v ∈ Metric.ball (0 : Euc 2) R, euc2ProdToEuc4 (v, 0) ∈ Ω_P)
    (hPloc_cd : ContDiffOn ℝ ∞ P_loc Ω_P)
    (hPloc_zero : ∀ v ∈ Metric.ball (0 : Euc 2) R, P_loc (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (x_hit, v))
    (hPloc_bij : ∀ v ∈ Metric.ball (0 : Euc 2) R, Function.Bijective (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)))) :
    ∃ A_inv : Euc 2 → (Euc 2 →L[ℝ] Euc 2),
      ContDiffOn ℝ ∞ A_inv (Metric.ball (0 : Euc 2) R) ∧
      (∀ v ∈ Metric.ball (0 : Euc 2) R, Function.Bijective (A_inv v)) ∧
      (∀ v ∈ Metric.ball (0 : Euc 2) R, ∀ w : Euc 2,
        euc4FstCLM (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)) (euc2ProdToEuc4 (0, A_inv v w))) = w) := by
  let A : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    (euc4FstCLM.comp (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)))).comp childBWireSndInEuc4CLM
  have hA_cd : ContDiffOn ℝ ∞ A (Metric.ball (0 : Euc 2) R) := by
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ P_loc) Ω_P := fun z hz =>
      ((hPloc_cd.contDiffAt (hΩ_open.mem_nhds hz)).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffWithinAt
    have hcomp_fd : ContDiffOn ℝ ∞ (fun v : Euc 2 => fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0))) (Metric.ball (0 : Euc 2) R) :=
      hfd_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun v hv => hSlice_sub v hv
    have hL1 : ContDiff ℝ ∞ (fun L : Euc4 →L[ℝ] Euc4 => euc4FstCLM.comp L) :=
      ((ContinuousLinearMap.compL ℝ Euc4 Euc4 (Euc 2)) euc4FstCLM).contDiff
    have hL2 : ContDiff ℝ ∞ (fun L : Euc4 →L[ℝ] Euc 2 => L.comp childBWireSndInEuc4CLM) :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)).flip childBWireSndInEuc4CLM).contDiff
    exact hL2.comp_contDiffOn (hL1.comp_contDiffOn hcomp_fd)
  have hPloc_fst_zero (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R) (dv : Euc 2) :
      fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)) (euc2ProdToEuc4 (dv, 0)) = euc2ProdToEuc4 (0, dv) := by
    have hev : (fun t : ℝ => P_loc (euc2ProdToEuc4 (v + t • dv, 0))) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => euc2ProdToEuc4 (x_hit, v + t • dv) := by
      filter_upwards [(continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by simpa using hv))] with t ht
      exact hPloc_zero (v + t • dv) ht
    have h1 : HasDerivAt (fun t : ℝ => P_loc (euc2ProdToEuc4 (v + t • dv, 0))) (euc2ProdToEuc4 (0, dv)) (0 : ℝ) := by
      have hlin : HasDerivAt (fun t : ℝ => (x_hit, v + t • dv)) (0, dv) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) x_hit).prodMk
          (by simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add v)
      exact (euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlin).congr_of_eventuallyEq hev
    have h2 : HasDerivAt (fun t : ℝ => P_loc (euc2ProdToEuc4 (v + t • dv, 0)))
        (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)) (euc2ProdToEuc4 (dv, 0))) (0 : ℝ) := by
      have hlin : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (v + t • dv, 0)) (euc2ProdToEuc4 (dv, 0)) (0 : ℝ) := by
        have hp : HasDerivAt (fun t : ℝ => (v + t • dv, (0 : Euc 2))) (dv, 0) (0 : ℝ) :=
          (by simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add v).prodMk
            (hasDerivAt_const (0 : ℝ) 0)
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
      have hP0 : HasFDerivAt P_loc (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0))) (euc2ProdToEuc4 (v + (0 : ℝ) • dv, 0)) := by
        simp only [zero_smul, add_zero]
        exact ((hPloc_cd.contDiffAt (hΩ_open.mem_nhds (hSlice_sub v hv))).differentiableAt (by simp)).hasFDerivAt
      exact hP0.comp_hasDerivAt (0 : ℝ) hlin
    exact h2.unique h1
  have hA_bij (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R) : Function.Bijective (A v) := by
    have hinj : Function.Injective (A v) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      let dv : Euc 2 := euc4SndCLM (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)) (euc2ProdToEuc4 (0, w)))
      have hEq1 : fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)) (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, dv) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0)) (euc2ProdToEuc4 (0, w)))]
        exact congrArg euc2ProdToEuc4 (Prod.ext hw rfl)
      have hEq2 := hPloc_fst_zero v hv dv
      have hz := (hPloc_bij v hv).1 (hEq1.trans hEq2.symm)
      simpa [childBWire_snd_euc2Prod] using congrArg euc4SndCLM hz
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Explicit 2×2 Cramer inverse of `A v`
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let a00 (v : Euc 2) : ℝ := (A v e0) 0
  let a10 (v : Euc 2) : ℝ := (A v e0) 1
  let a01 (v : Euc 2) : ℝ := (A v e1) 0
  let a11 (v : Euc 2) : ℝ := (A v e1) 1
  let detA (v : Euc 2) : ℝ := a00 v * a11 v - a01 v * a10 v
  have hA_eq_mat (v : Euc 2) : A v = childBWireMat2 (a00 v) (a01 v) (a10 v) (a11 v) := by
    ext w i
    have hw : w = w 0 • e0 + w 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    fin_cases i <;> (simp [childBWireMat2_apply, a00, a01, a10, a11]; ring)
  have hdet_ne (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R) : detA v ≠ 0 := by
    let b2 : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb0 : b2 0 = e0 := by ext i; fin_cases i <;> simp [b2, e0, EuclideanSpace.basisFun_apply]
    have hb1 : b2 1 = e1 := by ext i; fin_cases i <;> simp [b2, e1, EuclideanSpace.basisFun_apply]
    have hdv : LinearMap.det (A v).toLinearMap = detA v := by
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      simp only [LinearMap.toMatrix_apply, b2]
      change (A v (b2 0)) 0 * (A v (b2 1)) 1 - (A v (b2 1)) 0 * (A v (b2 0)) 1 = detA v
      rw [hb0, hb1]
    let eqv : Euc 2 ≃ₗ[ℝ] Euc 2 := LinearEquiv.ofBijective (A v).toLinearMap (hA_bij v hv)
    have h1 : LinearMap.det (eqv.symm.toLinearMap.comp eqv.toLinearMap) = 1 := by
      rw [LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; exact LinearMap.det_id
    rw [LinearMap.det_comp] at h1
    rw [← hdv]; exact right_ne_zero_of_mul_eq_one h1
  let A_inv : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    (detA v)⁻¹ • childBWireMat2 (a11 v) (-(a01 v)) (-(a10 v)) (a00 v)
  have hent_cd (j : Euc 2) (i : Fin 2) : ContDiffOn ℝ ∞ (fun v : Euc 2 => (A v j) i) (Metric.ball (0 : Euc 2) R) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (ContinuousLinearMap.apply ℝ (Euc 2) j).contDiff).comp_contDiffOn hA_cd
  have hdet_cd : ContDiffOn ℝ ∞ detA (Metric.ball (0 : Euc 2) R) :=
    ((hent_cd e0 0).mul (hent_cd e1 1)).sub ((hent_cd e1 0).mul (hent_cd e0 1))
  have hAinv_cd : ContDiffOn ℝ ∞ A_inv (Metric.ball (0 : Euc 2) R) := by
    have hmat_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => childBWireMat2 (a11 v) (-(a01 v)) (-(a10 v)) (a00 v))
        (Metric.ball (0 : Euc 2) R) := by
      intro v hv
      have h0 := (hent_cd e1 1).contDiffAt (Metric.isOpen_ball.mem_nhds hv)
      have h1 := (hent_cd e1 0).neg.contDiffAt (Metric.isOpen_ball.mem_nhds hv)
      have h2 := (hent_cd e0 1).neg.contDiffAt (Metric.isOpen_ball.mem_nhds hv)
      have h3 := (hent_cd e0 0).contDiffAt (Metric.isOpen_ball.mem_nhds hv)
      -- Express `childBWireMat2` as a fixed linear combination of 4 basis CLMs
      let E00 := childBWireMat2 1 0 0 0
      let E01 := childBWireMat2 0 1 0 0
      let E10 := childBWireMat2 0 0 1 0
      let E11 := childBWireMat2 0 0 0 1
      have hEq : (fun x : Euc 2 => childBWireMat2 (a11 x) (-(a01 x)) (-(a10 x)) (a00 x)) =
          fun x => a11 x • E00 + (-(a01 x)) • E01 + (-(a10 x)) • E10 + a00 x • E11 := by
        funext x; ext w i; fin_cases i <;> (simp [E00, E01, E10, E11, childBWireMat2_apply]; ring)
      rw [hEq]
      exact (((h0.smul contDiffAt_const).add (h1.smul contDiffAt_const)).add
        (h2.smul contDiffAt_const)).add (h3.smul contDiffAt_const) |>.contDiffWithinAt
    exact (hdet_cd.inv hdet_ne).smul hmat_cd
  have hRight (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R) (w : Euc 2) :
      A v (A_inv v w) = w := by
    have hd := hdet_ne v hv
    rw [hA_eq_mat v]
    ext i; fin_cases i
    · simp only [A_inv, ContinuousLinearMap.smul_apply, map_smul, childBWireMat2_apply,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
      dsimp only [detA] at hd ⊢; field_simp [hd]; ring
    · simp only [A_inv, ContinuousLinearMap.smul_apply, map_smul, childBWireMat2_apply,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
      dsimp only [detA] at hd ⊢; field_simp [hd]; ring
  have hLeft (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R) (w : Euc 2) :
      A_inv v (A v w) = w := by
    have hd := hdet_ne v hv
    rw [hA_eq_mat v]
    ext i; fin_cases i
    · simp only [A_inv, ContinuousLinearMap.smul_apply, childBWireMat2_apply,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
      dsimp only [detA] at hd ⊢; field_simp [hd]; ring
    · simp only [A_inv, ContinuousLinearMap.smul_apply, childBWireMat2_apply,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
      dsimp only [detA] at hd ⊢; field_simp [hd]; ring
  exact ⟨A_inv, hAinv_cd, fun v hv => ⟨Function.LeftInverse.injective (hRight v hv),
    Function.RightInverse.surjective (hLeft v hv)⟩, hRight⟩

end ChildBWireDiffTopHelpers

/-! ## Section 3: Master Punctured Dual Sphere V2 Builder (`childBWire_puncturedDualSphereV2_of_raw`) -/

section ChildBWirePunctureCapAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Closed `.localFill` union helper matching `S31S_00D1`. -/
private lemma childBWire_localFillClosed_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    IsClosed (⋃ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (_ : ¬ S1.isParTorus l j),
      (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j})) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcont_h : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
    continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hbase_cont (l : Qv.Q.S.κ) : Continuous ((S1.B.base l).F (S1.ρ l)) := by
    have ha0 : 0 < S1.B.a l := lt_trans (Qv.Q.bandStart_pos l) (S1.B.a_room l).1
    have ha1 : S1.B.a l < 1 / 2 := (S1.B.a_room l).2
    exact (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      ((contDiff_affDisc4DInv 0 2).continuous.comp
        ((contDiff_thinNormalMap4D (by linarith only [ha0]) (by linarith only [ha1])).continuous.comp
          (contDiff_affDisc4D 0 2).continuous))
  have hSub : ∀ l : Qv.Q.S.κ,
      (⋃ (j : Fin (S1.C l).g) (_ : ¬ S1.isParTorus l j),
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j})) ⊆
        Set.range (Qv.Q.S.whitney l).framing := fun l =>
    Set.iUnion₂_subset fun j _ => by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
      have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
      have hsc := thinNormalScale_bounds hρ1 (r₀ := 2 * S1.B.a l) (r := 2 * ‖(p.1 : Euc 2)‖)
      let w' : ClosedD2 := ⟨thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖) • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hsc.1)]
        have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        nlinarith only [hρ0, hsc.1, hsc.2, hp2, norm_nonneg (p.2 : Euc 2)]⟩
      refine ⟨(p.1, w'), ?_⟩
      change (Qv.Q.S.whitney l).framing (p.1, w') =
        (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (p.1.1, p.2.1)))
      rw [preparedThinMap_product_eq_v3]
      exact ((Qv.Q.S.whitney l).extMap_eq (p.1, w')).symm
  refine (Qv.Q.S.whitney_lf.subset hSub).isClosed_iUnion fun l =>
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_
  have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j} :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
  exact ((hcl.isCompact.image hcont_h).image (hbase_cont l)).isClosed

set_option maxHeartbeats 2400000 in
/-- **Master Punctured Dual Sphere V2 Theorem (`childBWire_puncturedDualSphereV2_of_raw`)**:
Given any `Raw : ChildBWireRawDualSphere` (with closed `Z_body`), constructs a complete
`S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k`! -/
theorem childBWire_puncturedDualSphereV2_of_raw
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {Z_body : Set M} (hZbody_cl : IsClosed Z_body)
    (k : Qv.Q.S.κ)
    (Raw : ChildBWireRawDualSphere (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep Z_body k) :
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let F_str : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Raw.Φ_str.toEquiv
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
  have hA_cpt : IsCompact A_ret := by
    have hcl : IsClosed A_ret := by
      have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
          ⋂ j : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} := by ext u; simp [A_ret]
      rw [hEq]
      exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun u hu => mem_closedBall_zero_iff.mpr hu.1
  have hxhit_A : Raw.x_hit.1 ∈ A_ret :=
    ⟨mem_closedBall_zero_iff.mp Raw.x_hit.2, fun j => (Raw.hx_ret j).le⟩
  have hBox_sub_A : Metric.closedBall Raw.x_hit.1 Raw.r_str_box ⊆ A_ret := fun u hu =>
    ⟨(Raw.hBox_ret u hu).1.le, fun j => ((Raw.hBox_ret u hu).2 j).le⟩
  -- Step 1: Stereographic sphere-puncturing diffeomorphism `Punc` from `ChildBWire_01`
  obtain ⟨Punc⟩ := childBWire_exists_sphere_stereo_puncture Raw.hε_pos Raw.hε_lt Raw.hr₀_pos Raw.hr₀_lt
    Raw.hγ_cd Raw.hγ_sphere Raw.hγ_0 Raw.hγ_neck Raw.hγ_inj Raw.hγ_imm
  -- Step 2: Smooth local inverse `F_inv` on open `F_str '' Raw.U_ret` and smooth normal-frame inverse `A_inv` on `ball 0 (1 + 2 * ε_punc)`
  obtain ⟨F_inv, hIm_open, hFinv_cd, hFinv_left, hFinv_right⟩ :=
    s31s_exists_open_localInv Raw.hUret_open Raw.hFstr_cd Raw.hFstr_bij Raw.hFstr_inj
  let R_p : ℝ := 1 + 2 * Raw.ε_punc
  have hRp_pos : 0 < R_p := by dsimp only [R_p]; linarith [Raw.hε_pos]
  let G_punc : Euc4 → M := fun z => Raw.S_fin.extMap (Raw.γ_punc (euc4FstCLM z), euc4SndCLM z)
  let P_loc : Euc4 → Euc4 := F_inv ∘ G_punc
  let Ω_P : Set Euc4 := (euc4FstCLM ⁻¹' Metric.ball (0 : Euc 2) R_p) ∩ (G_punc ⁻¹' (F_str '' Raw.U_ret))
  have hGpunc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_punc (euc4FstCLM ⁻¹' Metric.ball (0 : Euc 2) R_p) := by
    have hγ_sub : ContDiffOn ℝ ∞ Raw.γ_punc (Metric.ball (0 : Euc 2) R_p) :=
      Raw.hγ_cd.mono (Metric.ball_subset_ball (by dsimp only [R_p]; linarith [Raw.hε_pos]))
    have harg : ContDiffOn ℝ ∞ (fun z : Euc4 => (Raw.γ_punc (euc4FstCLM z), euc4SndCLM z))
        (euc4FstCLM ⁻¹' Metric.ball (0 : Euc 2) R_p) :=
      (hγ_sub.comp euc4FstCLM.contDiff.contDiffOn (fun _ hz => hz)).prodMk euc4SndCLM.contDiff.contDiffOn
    exact Raw.S_fin.contMDiff_extMap.comp_contMDiffOn harg.contMDiffOn
  have hΩP_open : IsOpen Ω_P :=
    hGpunc_cd.continuousOn.isOpen_inter_preimage (Metric.isOpen_ball.preimage euc4FstCLM.continuous) hIm_open
  have hSlice_ΩP (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R_p) : euc2ProdToEuc4 (v, 0) ∈ Ω_P := by
    refine ⟨by simpa [childBWire_fst_euc2Prod] using hv, ?_⟩
    change Raw.S_fin.extMap (Raw.γ_punc (euc4FstCLM (euc2ProdToEuc4 (v, 0))), euc4SndCLM (euc2ProdToEuc4 (v, 0))) ∈ F_str '' Raw.U_ret
    rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
    have hv_le : ‖v‖ ≤ 1 + 2 * Raw.ε_punc := (mem_ball_zero_iff.mp hv).le
    have hv_lt : ‖v‖ < 1 + (5 / 2) * Raw.ε_punc := by linarith [Raw.hε_pos]
    let q : SphereS2 := ⟨Raw.γ_punc v, mem_sphere_zero_iff_norm.mpr (Raw.hγ_sphere v hv_lt)⟩
    have hEq : Raw.S_fin.extMap (Raw.γ_punc v, 0) = F_str (euc2ProdToEuc4 (Raw.x_hit.1, v)) :=
      (Raw.S_fin.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩).trans (Raw.hγ_core_eq v hv_le)
    rw [hEq]
    exact ⟨euc2ProdToEuc4 (Raw.x_hit.1, v), Raw.hUret_sub ⟨(Raw.x_hit.1, v), ⟨hxhit_A, mem_closedBall_zero_iff.mpr hv_le⟩, rfl⟩, rfl⟩
  have hPloc_cd : ContDiffOn ℝ ∞ P_loc Ω_P :=
    contMDiffOn_iff_contDiffOn.mp (hFinv_cd.comp (hGpunc_cd.mono Set.inter_subset_left) fun _ hz => hz.2)
  have hPloc_zero (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R_p) :
      P_loc (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v) := by
    have hv_le : ‖v‖ ≤ 1 + 2 * Raw.ε_punc := (mem_ball_zero_iff.mp hv).le
    have hv_lt : ‖v‖ < 1 + (5 / 2) * Raw.ε_punc := by linarith [Raw.hε_pos]
    let q : SphereS2 := ⟨Raw.γ_punc v, mem_sphere_zero_iff_norm.mpr (Raw.hγ_sphere v hv_lt)⟩
    change F_inv (Raw.S_fin.extMap (Raw.γ_punc (euc4FstCLM (euc2ProdToEuc4 (v, 0))), euc4SndCLM (euc2ProdToEuc4 (v, 0)))) = _
    rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod,
      Raw.S_fin.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩, Raw.hγ_core_eq v hv_le]
    exact hFinv_left _ (Raw.hUret_sub ⟨(Raw.x_hit.1, v), ⟨hxhit_A, mem_closedBall_zero_iff.mpr hv_le⟩, rfl⟩)
  have hPloc_bij (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) R_p) :
      Function.Bijective (fderiv ℝ P_loc (euc2ProdToEuc4 (v, 0))) := by
    have hv_lt : ‖v‖ < 1 + (5 / 2) * Raw.ε_punc := by dsimp only [R_p] at hv; linarith [mem_ball_zero_iff.mp hv, Raw.hε_pos]
    have hReg_G : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_punc (euc2ProdToEuc4 (v, 0))) ∘ G_punc) (euc2ProdToEuc4 (v, 0))) := by
      have hsph : ∀ᶠ w in 𝓝 v, ‖Raw.γ_punc w‖ = 1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv_lt)] with w hw
        exact Raw.hγ_sphere w (mem_ball_zero_iff.mp hw)
      exact childBWire_sphere_immersion_framed_reg Raw.S_fin Raw.hReg
        (Raw.hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv_lt)))
        hsph (Raw.hγ_imm v hv_lt) contDiffAt_const Function.bijective_id
    let z₀ := euc2ProdToEuc4 (v, 0)
    have hEv : (chartAt Euc4 (G_punc z₀) ∘ G_punc) =ᶠ[𝓝 z₀] ((chartAt Euc4 (G_punc z₀) ∘ F_str) ∘ P_loc) := by
      filter_upwards [hΩP_open.mem_nhds (hSlice_ΩP v hv)] with z hz
      change chartAt Euc4 (G_punc z₀) (G_punc z) = chartAt Euc4 (G_punc z₀) (F_str (F_inv (G_punc z)))
      rw [hFinv_right _ hz.2]
    have hPz0_U : P_loc z₀ ∈ Raw.U_ret := by
      rw [hPloc_zero v hv]
      exact Raw.hUret_sub ⟨(Raw.x_hit.1, v), ⟨hxhit_A, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hv).le⟩, rfl⟩
    have hFstr_Pz0 : F_str (P_loc z₀) = G_punc z₀ := hFinv_right _ (hSlice_ΩP v hv).2
    have hFstr_diff : DifferentiableAt ℝ (chartAt Euc4 (G_punc z₀) ∘ F_str) (P_loc z₀) := by
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G_punc z₀)) (F_str (P_loc z₀)) := by
        rw [hFstr_Pz0]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp
        (he_at.comp (P_loc z₀) (Raw.hFstr_cd.contMDiffAt (Raw.hUret_open.mem_nhds hPz0_U)))).differentiableAt (by simp)
    have hchain : fderiv ℝ (chartAt Euc4 (G_punc z₀) ∘ G_punc) z₀ =
        (fderiv ℝ (chartAt Euc4 (G_punc z₀) ∘ F_str) (P_loc z₀)).comp (fderiv ℝ P_loc z₀) := by
      rw [hEv.fderiv_eq]
      exact (hFstr_diff.hasFDerivAt.comp z₀
        ((hPloc_cd.contDiffAt (hΩP_open.mem_nhds (hSlice_ΩP v hv))).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hinj : Function.Injective (fderiv ℝ P_loc z₀) := fun a b hab => by
      apply hReg_G.1
      rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨A_inv, hAinv_cd, hAinv_bij, hAinv_right⟩ :=
    childBWire_normal_deriv_matrix_family hΩP_open hRp_pos hSlice_ΩP hPloc_cd hPloc_zero hPloc_bij
  -- Step 3: Build unscaled smooth collar-blended map `E_1 : Euc4 → M` on open `ball 0 (1 + δ_σ/2) × ball 0 r_B`
  let δ : ℝ := Punc.δ_col
  have hδ_pos : 0 < δ := Punc.hδcol_pos
  have hδ_le8 : δ ≤ 1 / 8 := Punc.hδcol_lt
  let v_col (u : Euc 2) : Euc 2 := Punc.γ_rad ‖u‖ • (‖u‖⁻¹ • u)
  have hvcol_norm {u : Euc 2} (hlo : 1 - δ ≤ ‖u‖) (hhi : ‖u‖ ≤ 1 + Punc.δ_σ / 2) :
      ‖v_col u‖ = Punc.γ_rad ‖u‖ := by
    have hu0 : 0 < ‖u‖ := by linarith
    have hγp : 0 < Punc.γ_rad ‖u‖ := (Punc.hγrad_ext_bounds ‖u‖ hlo hhi).1
    dsimp only [v_col]
    rw [norm_smul, Real.norm_of_nonneg hγp.le, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),
      inv_mul_cancel₀ hu0.ne', mul_one]
  have hvcol_lt_Rp {u : Euc 2} (hlo : 1 - δ ≤ ‖u‖) (hhi : ‖u‖ ≤ 1 + Punc.δ_σ / 2) :
      ‖v_col u‖ < R_p := by
    rw [hvcol_norm hlo hhi]; dsimp only [R_p]
    linarith [(Punc.hγrad_ext_bounds ‖u‖ hlo hhi).2, Raw.hε_pos]
  have hvcol_cd : ContDiffOn ℝ ∞ v_col {u : Euc 2 | 1 - δ < ‖u‖ ∧ ‖u‖ < 1 + Punc.δ_σ} := by
    intro u hu
    have hu0 : 0 < ‖u‖ := by linarith [hu.1]
    have hnorm_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) u := by
      have h := (Real.contDiffAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)).comp u childBWire_contDiff_norm_sq_euc2.contDiffAt
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
    have hγ_at : ContDiffAt ℝ ∞ Punc.γ_rad ‖u‖ :=
      Punc.hγrad_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], hu.2⟩)
    exact ((hγ_at.comp u hnorm_at).smul ((hnorm_at.inv hu0.ne').smul contDiffAt_id)).contDiffWithinAt
  let τ₁ (ρ : ℝ) : ℝ := Real.smoothTransition ((ρ - (1 - 11 * δ / 12)) / (δ / 6))
  let τ₂ (ρ : ℝ) : ℝ := Real.smoothTransition ((ρ - (1 - 7 * δ / 12)) / (δ / 6))
  have hτ₁_cd : ContDiff ℝ ∞ τ₁ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hτ₂_cd : ContDiff ℝ ∞ τ₂ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let v_safe (u : Euc 2) : Euc 2 := if ‖u‖ ≤ 1 - δ then 0 else τ₁ ‖u‖ • v_col u
  have hvsafe_lt_Rp (u : Euc 2) (hu : ‖u‖ ≤ 1 + Punc.δ_σ / 2) : ‖v_safe u‖ < R_p := by
    dsimp only [v_safe]; split_ifs with hle
    · rw [norm_zero]; exact hRp_pos
    · push Not at hle
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      have hle1 : τ₁ ‖u‖ ≤ 1 := Real.smoothTransition.le_one _
      have hvlt := hvcol_lt_Rp hle.le hu
      nlinarith [norm_nonneg (v_col u), hRp_pos]
  have hvsafe_cd : ContDiffOn ℝ ∞ v_safe (Metric.ball (0 : Euc 2) (1 + Punc.δ_σ)) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    by_cases h1 : ‖u‖ < 1 - 11 * δ / 12
    · have hev : v_safe =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with x hx
        have hx' : ‖x‖ < 1 - 11 * δ / 12 := hx
        dsimp only [v_safe]; split_ifs with hle
        · rfl
        · have h0 : τ₁ ‖x‖ = 0 := Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
          rw [h0, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · push Not at h1
      have hgt : 1 - δ < ‖u‖ := by linarith
      have hopen : IsOpen {x : Euc 2 | 1 - δ < ‖x‖ ∧ ‖x‖ < 1 + Punc.δ_σ} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hev : v_safe =ᶠ[𝓝 u] fun x => τ₁ ‖x‖ • v_col x := by
        filter_upwards [hopen.mem_nhds ⟨hgt, hu⟩] with x hx
        dsimp only [v_safe]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hx.1)]
      have hnorm_at : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) u := by
        have h := (Real.contDiffAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)).comp u childBWire_contDiff_norm_sq_euc2.contDiffAt
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
      have hcd : ContDiffAt ℝ ∞ (fun x => τ₁ ‖x‖ • v_col x) u :=
        (hτ₁_cd.contDiffAt.comp u hnorm_at).smul (hvcol_cd.contDiffAt (hopen.mem_nhds ⟨hgt, hu⟩))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hvsafe_eq_vcol {u : Euc 2} (hge : 1 - 9 * δ / 12 ≤ ‖u‖) : v_safe u = v_col u := by
    have hgt : 1 - δ < ‖u‖ := by linarith
    have h1 : τ₁ ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by positivity : (0 : ℝ) < δ / 6)]; linarith)
    dsimp only [v_safe]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hgt), h1, one_smul]
  -- Define Piece A and Piece B
  let E_A : Euc4 → M := fun z => Raw.S_fin.extMap (Punc.σ (euc4FstCLM z), A_inv (v_safe (euc4FstCLM z)) (euc4SndCLM z))
  let Φ_0_raw : Euc4 → Euc4 := fun z =>
    P_loc (euc2ProdToEuc4 (v_col (euc4FstCLM z), A_inv (v_col (euc4FstCLM z)) (euc4SndCLM z)))
  let Φ_1_raw : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Raw.x_hit.1 + euc4SndCLM z, v_col (euc4FstCLM z))
  let Φ_blend : Euc4 → Euc4 := fun z =>
    (1 - τ₂ ‖euc4FstCLM z‖) • Φ_0_raw z + τ₂ ‖euc4FstCLM z‖ • Φ_1_raw z
  let E_B : Euc4 → M := F_str ∘ Φ_blend
  let E₁ : Euc4 → M := fun z => if ‖euc4FstCLM z‖ < 1 - 8 * δ / 12 then E_A z else E_B z
  -- Choose `r_B > 0` so that on `K_colB := {1 - 9*δ/12 ≤ ‖u‖ ≤ 1 + δ_σ/2}` and `‖w‖ < r_B`:
  -- `(v_col u, A_inv (v_col u) w) ∈ Ω_P` AND `Φ_blend (u, w) ∈ Raw.U_ret`!
  let K_colB : Set (Euc 2) := {u : Euc 2 | 1 - 10 * δ / 12 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + Punc.δ_σ / 2}
  have hKcolB_cpt : IsCompact K_colB :=
    (isCompact_closedBall (0 : Euc 2) (1 + Punc.δ_σ / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  -- Cleanly get `r_B1 > 0` for `(v_col u, A_inv (v_col u) w) ∈ Ω_P` on `K_colB × ball 0 r_B1`,
  -- then `r_B > 0` for `Φ_blend (u, w) ∈ Raw.U_ret` on `K_colB × ball 0 r_B`!
  have hArgB_contK : ContinuousOn (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (v_col p.1, A_inv (v_col p.1) p.2))
      (K_colB ×ˢ (Set.univ : Set (Euc 2))) := by
    have hv_c : ContinuousOn (fun p : Euc 2 × Euc 2 => v_col p.1) (K_colB ×ˢ Set.univ) :=
      (hvcol_cd.continuousOn.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2, Punc.hδσ_pos]⟩).comp
        continuous_fst.continuousOn fun p hp => hp.1
    have hAi_c : ContinuousOn (fun p : Euc 2 × Euc 2 => A_inv (v_col p.1) p.2) (K_colB ×ˢ Set.univ) :=
      (hAinv_cd.continuousOn.comp hv_c fun p hp => mem_ball_zero_iff.mpr (hvcol_lt_Rp (by linarith [hp.1.1]) hp.1.2)).clm_apply
        continuous_snd.continuousOn
    exact continuous_euc2ProdToEuc4.comp_continuousOn (hv_c.prodMk hAi_c)
  obtain ⟨r_B1, hrB1_pos, hrB1_in⟩ : ∃ r_B1 : ℝ, 0 < r_B1 ∧
      ∀ u ∈ K_colB, ∀ w : Euc 2, ‖w‖ < r_B1 → euc2ProdToEuc4 (v_col u, A_inv (v_col u) w) ∈ Ω_P := by
    have h1 : IsOpen (K_colB ×ˢ Set.univ ∩ (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (v_col p.1, A_inv (v_col p.1) p.2)) ⁻¹' Ω_P) →
        True := fun _ => trivial
    -- Direct tube lemma on `K_colB × {0}`!
    have hOpen_pre : ∃ r_1 : ℝ, 0 < r_1 ∧ ∀ u ∈ K_colB, ∀ w : Euc 2, ‖w‖ < r_1 →
        euc2ProdToEuc4 (v_col u, A_inv (v_col u) w) ∈ Ω_P := by
      have hPt : ∀ u ∈ K_colB, ∃ ρ : ℝ, 0 < ρ ∧ ∀ u' ∈ K_colB, ‖u' - u‖ < ρ → ∀ w : Euc 2, ‖w‖ < ρ →
          euc2ProdToEuc4 (v_col u', A_inv (v_col u') w) ∈ Ω_P := fun u hu => by
        have hmem : euc2ProdToEuc4 (v_col u, A_inv (v_col u) 0) ∈ Ω_P := by
          rw [map_zero]; exact hSlice_ΩP (v_col u) (mem_ball_zero_iff.mpr (hvcol_lt_Rp (by linarith [hu.1]) hu.2))
        have hcont_at := hArgB_contK (u, 0) ⟨hu, trivial⟩
        rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont_at
        obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hΩP_open _ hmem
        obtain ⟨ρ, hρ, hρ_ok⟩ := hcont_at ε hε
        refine ⟨ρ, hρ, fun u' hu' hdu w hw => hε_sub (hρ_ok ⟨hu', trivial⟩ ?_)⟩
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]; exact ⟨hdu, hw⟩
      choose ρ hρ_pos hρ_ok using fun u : K_colB => hPt u.1 u.2
      obtain ⟨s, hs⟩ := hKcolB_cpt.elim_finite_subcover (fun u : K_colB => Metric.ball u.1 (ρ u))
        (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos _)⟩)
      by_cases hne : s.Nonempty
      · refine ⟨s.inf' hne ρ, (Finset.lt_inf'_iff hne).mpr fun u _ => hρ_pos u, fun u hu w hw => ?_⟩
        rcases Set.mem_iUnion₂.mp (hs hu) with ⟨u₀, hu₀s, hbu⟩
        rw [Metric.mem_ball, dist_eq_norm] at hbu
        exact hρ_ok u₀ u hu hbu w (lt_of_lt_of_le hw (Finset.inf'_le ρ hu₀s))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun u hu _ _ => by have := hs hu; simp [hne] at this⟩
    exact hOpen_pre
  obtain ⟨r_B, hrB_pos, hrB_lt1, hrB_Uret⟩ : ∃ r_B : ℝ, 0 < r_B ∧ r_B ≤ r_B1 ∧
      ∀ u ∈ K_colB, ∀ w : Euc 2, ‖w‖ < r_B → Φ_blend (euc2ProdToEuc4 (u, w)) ∈ Raw.U_ret := by
    have hΦ0_cont : ContinuousOn (fun p : Euc 2 × Euc 2 => Φ_0_raw (euc2ProdToEuc4 p)) (K_colB ×ˢ Metric.ball (0 : Euc 2) r_B1) := by
      have harg : ContinuousOn (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (v_col p.1, A_inv (v_col p.1) p.2))
          (K_colB ×ˢ Metric.ball (0 : Euc 2) r_B1) := hArgB_contK.mono (Set.prod_mono Subset.rfl (subset_univ _))
      have h1 := hPloc_cd.continuousOn.comp harg fun p hp => hrB1_in p.1 hp.1 p.2 (mem_ball_zero_iff.mp hp.2)
      refine h1.congr fun p _ => ?_
      dsimp only [Φ_0_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
    have hΦ1_cont : ContinuousOn (fun p : Euc 2 × Euc 2 => Φ_1_raw (euc2ProdToEuc4 p)) (K_colB ×ˢ Metric.ball (0 : Euc 2) r_B1) := by
      have hv_c : ContinuousOn (fun p : Euc 2 × Euc 2 => v_col p.1) (K_colB ×ˢ Metric.ball (0 : Euc 2) r_B1) :=
        (hvcol_cd.continuousOn.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2, Punc.hδσ_pos]⟩).comp
          continuous_fst.continuousOn fun p hp => hp.1
      have h1 := continuous_euc2ProdToEuc4.comp_continuousOn ((continuous_const.add continuous_snd).continuousOn.prodMk hv_c)
      refine h1.congr fun p _ => ?_
      dsimp only [Φ_1_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
    have hΦb_cont : ContinuousOn (fun p : Euc 2 × Euc 2 => Φ_blend (euc2ProdToEuc4 p)) (K_colB ×ˢ Metric.ball (0 : Euc 2) r_B1) := by
      have hτ_c : Continuous (fun p : Euc 2 × Euc 2 => τ₂ ‖p.1‖) := hτ₂_cd.continuous.comp continuous_fst.norm
      have h1 := ((continuous_const.sub hτ_c).continuousOn.smul hΦ0_cont).add (hτ_c.continuousOn.smul hΦ1_cont)
      refine h1.congr fun p _ => ?_
      dsimp only [Φ_blend]; rw [childBWire_fst_euc2Prod]
    have hΦb_zero (u : Euc 2) (hu : u ∈ K_colB) : Φ_blend (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
      have hv_lt : v_col u ∈ Metric.ball (0 : Euc 2) R_p := mem_ball_zero_iff.mpr (hvcol_lt_Rp (by linarith [hu.1]) hu.2)
      have h0 : Φ_0_raw (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_0_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
        exact hPloc_zero (v_col u) hv_lt
      have h1 : Φ_1_raw (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_1_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, add_zero]
      dsimp only [Φ_blend]; rw [h0, h1, ← add_smul, sub_add_cancel, one_smul]
    have hPt : ∀ u ∈ K_colB, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r_B1 ∧ ∀ u' ∈ K_colB, ‖u' - u‖ < ρ → ∀ w : Euc 2, ‖w‖ < ρ →
        Φ_blend (euc2ProdToEuc4 (u', w)) ∈ Raw.U_ret := fun u hu => by
      have hmem : Φ_blend (euc2ProdToEuc4 (u, 0)) ∈ Raw.U_ret := by
        rw [hΦb_zero u hu]
        exact Raw.hUret_sub ⟨(Raw.x_hit.1, v_col u), ⟨hxhit_A, mem_closedBall_zero_iff.mpr (hvcol_lt_Rp (by linarith [hu.1]) hu.2).le⟩, rfl⟩
      have hcont_at := hΦb_cont (u, 0) ⟨hu, Metric.mem_ball_self hrB1_pos⟩
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont_at
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp Raw.hUret_open _ hmem
      obtain ⟨ρ, hρ, hρ_ok⟩ := hcont_at ε hε
      refine ⟨min ρ r_B1, lt_min hρ hrB1_pos, min_le_right _ _, fun u' hu' hdu w hw =>
        hε_sub (hρ_ok ⟨hu', mem_ball_zero_iff.mpr (lt_of_lt_of_le hw (min_le_right _ _))⟩ ?_)⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      exact ⟨lt_of_lt_of_le hdu (min_le_left _ _), lt_of_lt_of_le hw (min_le_left _ _)⟩
    choose ρ hρ_pos hρ_le hρ_ok using fun u : K_colB => hPt u.1 u.2
    obtain ⟨s, hs⟩ := hKcolB_cpt.elim_finite_subcover (fun u : K_colB => Metric.ball u.1 (ρ u))
      (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos _)⟩)
    by_cases hne : s.Nonempty
    · refine ⟨s.inf' hne ρ, (Finset.lt_inf'_iff hne).mpr fun u _ => hρ_pos u, ?_, fun u hu w hw => ?_⟩
      · rcases hne with ⟨u₀, hu₀⟩; exact (Finset.inf'_le ρ hu₀).trans (hρ_le u₀)
      · rcases Set.mem_iUnion₂.mp (hs hu) with ⟨u₀, hu₀s, hbu⟩
        rw [Metric.mem_ball, dist_eq_norm] at hbu
        exact hρ_ok u₀ u hu hbu w (lt_of_lt_of_le hw (Finset.inf'_le ρ hu₀s))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨r_B1, hrB1_pos, le_rfl, fun u hu _ _ => by have := hs hu; simp [hne] at this⟩
  -- Verify `E₁` is `ContMDiffOn ∞` on `U_E1 := {‖u‖ < 1 + δ_σ/2 ∧ ‖w‖ < r_B}`, agrees with `E_A` on `< 1 - 7*δ/12`
  -- and `E_B` on `> 1 - 9*δ/12`, equals `S_fin.core (σ u)` at `(u, 0)`, and is regular at EVERY `(u, 0)`!
  let U_E1 : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 1 + Punc.δ_σ / 2 ∧ ‖euc4SndCLM z‖ < r_B}
  have hUE1_open : IsOpen U_E1 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hOverlap_eq {z : Euc4} (hz : z ∈ U_E1) (hlo : 1 - 9 * δ / 12 < ‖euc4FstCLM z‖)
      (hhi : ‖euc4FstCLM z‖ < 1 - 7 * δ / 12) : E_B z = E_A z := by
    have hu_K : euc4FstCLM z ∈ K_colB := ⟨by linarith, hz.1.le⟩
    have hτ2_0 : τ₂ ‖euc4FstCLM z‖ = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hvs : v_safe (euc4FstCLM z) = v_col (euc4FstCLM z) := hvsafe_eq_vcol hlo.le
    have hσ_eq : Punc.σ (euc4FstCLM z) = Raw.γ_punc (v_col (euc4FstCLM z)) :=
      Punc.hσ_collar (euc4FstCLM z) (by linarith) hz.1.le
    have hmem : euc2ProdToEuc4 (v_col (euc4FstCLM z), A_inv (v_col (euc4FstCLM z)) (euc4SndCLM z)) ∈ Ω_P :=
      hrB1_in _ hu_K _ (hz.2.trans_le hrB_lt1)
    dsimp only [E_B, Function.comp_apply, Φ_blend, E_A]
    rw [hτ2_0, sub_zero, one_smul, zero_smul, add_zero, hvs, hσ_eq]
    dsimp only [Φ_0_raw, P_loc, Function.comp_apply]
    have h1 := hFinv_right _ hmem.2
    dsimp only [G_punc] at h1
    rwa [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod] at h1
  have hEA_sm {z : Euc4} (hz : z ∈ U_E1) : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_A z := by
    have hu_lt : ‖euc4FstCLM z‖ < 1 + Punc.δ_σ := by linarith [hz.1, Punc.hδσ_pos]
    have hσ_at : ContDiffAt ℝ ∞ (fun y : Euc4 => Punc.σ (euc4FstCLM y)) z :=
      (Punc.hσ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt))).comp z euc4FstCLM.contDiff.contDiffAt
    have hvs_at : ContDiffAt ℝ ∞ (fun y : Euc4 => v_safe (euc4FstCLM y)) z :=
      (hvsafe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt))).comp z euc4FstCLM.contDiff.contDiffAt
    have hAi_at : ContDiffAt ℝ ∞ (fun y : Euc4 => A_inv (v_safe (euc4FstCLM y)) (euc4SndCLM y)) z :=
      ((hAinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hvsafe_lt_Rp _ hz.1.le)))).comp z hvs_at).clm_apply
        euc4SndCLM.contDiff.contDiffAt
    exact Raw.S_fin.contMDiff_extMap.contMDiffAt.comp z (hσ_at.prodMk hAi_at).contMDiffAt
  have hΦblend_cdAt {z : Euc4} (hz : z ∈ U_E1) (hlo : 1 - 10 * δ / 12 < ‖euc4FstCLM z‖) :
      ContDiffAt ℝ ∞ Φ_blend z := by
    have hu_K : euc4FstCLM z ∈ K_colB := ⟨hlo.le, hz.1.le⟩
    have hu_open : IsOpen {u : Euc 2 | 1 - δ < ‖u‖ ∧ ‖u‖ < 1 + Punc.δ_σ} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hv_at : ContDiffAt ℝ ∞ (fun y : Euc4 => v_col (euc4FstCLM y)) z :=
      (hvcol_cd.contDiffAt (hu_open.mem_nhds ⟨by linarith, by linarith [hz.1, Punc.hδσ_pos]⟩)).comp z
        euc4FstCLM.contDiff.contDiffAt
    have hAi_at : ContDiffAt ℝ ∞ (fun y : Euc4 => A_inv (v_col (euc4FstCLM y)) (euc4SndCLM y)) z :=
      ((hAinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (hvcol_lt_Rp (by linarith) hz.1.le)))).comp z hv_at).clm_apply
        euc4SndCLM.contDiff.contDiffAt
    have harg_at : ContDiffAt ℝ ∞ (fun y : Euc4 => euc2ProdToEuc4 (v_col (euc4FstCLM y), A_inv (v_col (euc4FstCLM y)) (euc4SndCLM y))) z :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (hv_at.prodMk hAi_at)
    have hΦ0_at : ContDiffAt ℝ ∞ Φ_0_raw z :=
      (hPloc_cd.contDiffAt (hΩP_open.mem_nhds (hrB1_in _ hu_K _ (hz.2.trans_le hrB_lt1)))).comp z harg_at
    have hΦ1_at : ContDiffAt ℝ ∞ Φ_1_raw z :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z ((contDiffAt_const.add euc4SndCLM.contDiff.contDiffAt).prodMk hv_at)
    have hnorm_at : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖euc4FstCLM y‖) z := by
      have hu0 : 0 < ‖euc4FstCLM z‖ := by linarith
      have h := (Real.contDiffAt_sqrt (by positivity : ‖euc4FstCLM z‖ ^ 2 ≠ 0)).comp z
        (childBWire_contDiff_norm_sq_euc2.comp euc4FstCLM.contDiff).contDiffAt
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg _)).symm)
    have hτ_at : ContDiffAt ℝ ∞ (fun y : Euc4 => τ₂ ‖euc4FstCLM y‖) z := hτ₂_cd.contDiffAt.comp z hnorm_at
    exact ((contDiffAt_const.sub hτ_at).smul hΦ0_at).add (hτ_at.smul hΦ1_at)
  have hE1_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₁ U_E1 := by
    intro z hz
    by_cases hlt : ‖euc4FstCLM z‖ < 1 - 7 * δ / 12
    · have hev : E₁ =ᶠ[𝓝 z] E_A := by
        filter_upwards [(hUE1_open.inter (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).mem_nhds ⟨hz, hlt⟩]
          with y ⟨hyU, hylt⟩
        dsimp only [E₁]; split_ifs with h8
        · rfl
        · push Not at h8; exact hOverlap_eq hyU (by linarith) hylt
      exact ((hEA_sm hz).congr_of_eventuallyEq hev).contMDiffWithinAt
    · push Not at hlt
      have hgt : 1 - 8 * δ / 12 < ‖euc4FstCLM z‖ := by linarith
      have hev : E₁ =ᶠ[𝓝 z] E_B := by
        filter_upwards [(hUE1_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)).mem_nhds ⟨hz, hgt⟩]
          with y ⟨_, hygt⟩
        dsimp only [E₁]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hygt.le)]
      have hΦ_at := hΦblend_cdAt hz (by linarith)
      have hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_str (Φ_blend z) :=
        Raw.hFstr_cd.contMDiffAt (Raw.hUret_open.mem_nhds (hrB_Uret _ ⟨by linarith, hz.1.le⟩ _ hz.2))
      exact ((hF_at.comp z hΦ_at.contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hE1_zero {u : Euc 2} (hu : ‖u‖ < 1 + Punc.δ_σ / 2) :
      E₁ (euc2ProdToEuc4 (u, 0)) =
        Raw.S_fin.core ⟨Punc.σ u, mem_sphere_zero_iff_norm.mpr (Punc.hσ_sphere u (by linarith [Punc.hδσ_pos]))⟩ := by
    let q : SphereS2 := ⟨Punc.σ u, mem_sphere_zero_iff_norm.mpr (Punc.hσ_sphere u (by linarith [Punc.hδσ_pos]))⟩
    dsimp only [E₁]; rw [childBWire_fst_euc2Prod]
    split_ifs with h8
    · dsimp only [E_A]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
      exact Raw.S_fin.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩
    · push Not at h8
      have hlo : 1 - δ ≤ ‖u‖ := by linarith
      have hv_lt : v_col u ∈ Metric.ball (0 : Euc 2) R_p := mem_ball_zero_iff.mpr (hvcol_lt_Rp hlo hu.le)
      have h0 : Φ_0_raw (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_0_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
        exact hPloc_zero (v_col u) hv_lt
      have h1 : Φ_1_raw (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_1_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, add_zero]
      have hbl : Φ_blend (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_blend]; rw [h0, h1, ← add_smul, sub_add_cancel, one_smul]
      dsimp only [E_B, Function.comp_apply]; rw [hbl]
      have hσ_eq : Punc.σ u = Raw.γ_punc (v_col u) := Punc.hσ_collar u hlo hu.le
      have hq_eq : q = ⟨Raw.γ_punc (v_col u), mem_sphere_zero_iff_norm.mpr
          (Raw.hγ_sphere (v_col u) (by have := mem_ball_zero_iff.mp hv_lt; dsimp only [R_p] at this; linarith [Raw.hε_pos]))⟩ :=
        Subtype.ext hσ_eq
      rw [hq_eq, Raw.hγ_core_eq (v_col u) (mem_ball_zero_iff.mp hv_lt).le]
  -- Regularity of `E₁` at EVERY `(u, 0)` with `‖u‖ ≤ 1 + δ_σ/4`!
  have hE1_bij0 : ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + Punc.δ_σ / 4),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ (euc2ProdToEuc4 (u, 0))) ∘ E₁) (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    let z₀ := euc2ProdToEuc4 (u, 0)
    have hz₀_U : z₀ ∈ U_E1 := ⟨by rw [childBWire_fst_euc2Prod]; linarith [Punc.hδσ_pos],
      by rw [childBWire_snd_euc2Prod, norm_zero]; exact hrB_pos⟩
    by_cases hlt : ‖u‖ < 1 - 7 * δ / 12
    · have hev : E₁ =ᶠ[𝓝 z₀] E_A := by
        filter_upwards [(hUE1_open.inter (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).mem_nhds
          ⟨hz₀_U, by simpa [z₀, childBWire_fst_euc2Prod] using hlt⟩] with y ⟨hyU, hylt⟩
        dsimp only [E₁]; split_ifs with h8
        · rfl
        · push Not at h8; exact hOverlap_eq hyU (by linarith) hylt
      have heq0 : E₁ z₀ = E_A z₀ := hev.self_of_nhds
      have hfd_eq : fderiv ℝ (chartAt Euc4 (E₁ z₀) ∘ E₁) z₀ = fderiv ℝ (chartAt Euc4 (E_A z₀) ∘ E_A) z₀ := by
        rw [heq0]; exact (hev.fun_comp _).fderiv_eq
      rw [hfd_eq]
      have hu_lt : ‖u‖ < 1 + Punc.δ_σ := by linarith [Punc.hδσ_pos]
      have hsph : ∀ᶠ x in 𝓝 u, ‖Punc.σ x‖ = 1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt)] with x hx
        exact Punc.hσ_sphere x (mem_ball_zero_iff.mp hx)
      have hB_cd : ContDiffAt ℝ ∞ (fun x => A_inv (v_safe x)) u :=
        (hAinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hvsafe_lt_Rp u (by linarith [Punc.hδσ_pos]))))).comp u
          (hvsafe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt)))
      exact childBWire_sphere_immersion_framed_reg Raw.S_fin Raw.hReg
        (Punc.hσ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt)))
        hsph (Punc.hσ_imm u hu_lt) hB_cd
        (hAinv_bij _ (mem_ball_zero_iff.mpr (hvsafe_lt_Rp u (by linarith [Punc.hδσ_pos]))))
    · push Not at hlt
      have hgt : 1 - 8 * δ / 12 < ‖u‖ := by linarith
      have hev : E₁ =ᶠ[𝓝 z₀] E_B := by
        filter_upwards [(hUE1_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)).mem_nhds
          ⟨hz₀_U, by simpa [z₀, childBWire_fst_euc2Prod] using hgt⟩] with y ⟨_, hygt⟩
        dsimp only [E₁]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hygt.le)]
      have heq0 : E₁ z₀ = E_B z₀ := hev.self_of_nhds
      have hfd_eq : fderiv ℝ (chartAt Euc4 (E₁ z₀) ∘ E₁) z₀ = fderiv ℝ (chartAt Euc4 (E_B z₀) ∘ E_B) z₀ := by
        rw [heq0]; exact (hev.fun_comp _).fderiv_eq
      rw [hfd_eq]
      -- Prove `fderiv ℝ Φ_blend z₀` is bijective!
      have hlo : 1 - δ ≤ ‖u‖ := by linarith
      have hhi : ‖u‖ ≤ 1 + Punc.δ_σ / 2 := by linarith [Punc.hδσ_pos]
      have hv_lt : v_col u ∈ Metric.ball (0 : Euc 2) R_p := mem_ball_zero_iff.mpr (hvcol_lt_Rp hlo hhi)
      have hΦ0_z0 : Φ_0_raw z₀ = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_0_raw, z₀]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
        exact hPloc_zero (v_col u) hv_lt
      have hΦ1_z0 : Φ_1_raw z₀ = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_1_raw, z₀]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, add_zero]
      have hΦb_z0 : Φ_blend z₀ = euc2ProdToEuc4 (Raw.x_hit.1, v_col u) := by
        dsimp only [Φ_blend]; rw [hΦ0_z0, hΦ1_z0, ← add_smul, sub_add_cancel, one_smul]
      have hΦb_cd := hΦblend_cdAt hz₀_U (by linarith)
      have hΦb_inj : Function.Injective (fderiv ℝ Φ_blend z₀) := by
        rw [injective_iff_map_eq_zero]; intro dz hdz
        let du := euc4FstCLM dz; let dw := euc4SndCLM dz
        -- Step A: `euc4FstCLM (fderiv ℝ Φ_blend z₀ dz) = dw`, so `dw = 0`!
        have hdw0 : dw = 0 := by
          have hhu_open : IsOpen {x : Euc 2 | 1 - δ < ‖x‖ ∧ ‖x‖ < 1 + Punc.δ_σ} :=
            (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
          have hv_at : ContDiffAt ℝ ∞ (fun y : Euc4 => v_col (euc4FstCLM y)) z₀ :=
            (hvcol_cd.contDiffAt (hhu_open.mem_nhds ⟨by linarith, by linarith [Punc.hδσ_pos]⟩)).comp z₀
              euc4FstCLM.contDiff.contDiffAt
          have hAi_at : ContDiffAt ℝ ∞ (fun y : Euc4 => A_inv (v_col (euc4FstCLM y)) (euc4SndCLM y)) z₀ :=
            ((hAinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_lt)).comp z₀ hv_at).clm_apply
              euc4SndCLM.contDiff.contDiffAt
          have harg_at : ContDiffAt ℝ ∞ (fun y : Euc4 => euc2ProdToEuc4 (v_col (euc4FstCLM y), A_inv (v_col (euc4FstCLM y)) (euc4SndCLM y))) z₀ :=
            euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z₀ (hv_at.prodMk hAi_at)
          have hΦ0_at : ContDiffAt ℝ ∞ Φ_0_raw z₀ :=
            (hPloc_cd.contDiffAt (hΩP_open.mem_nhds (hrB1_in _ ⟨by linarith, hhi⟩ _ (hrB_pos.trans_le hrB_lt1)))).comp z₀ harg_at
          have hΦ1_at : ContDiffAt ℝ ∞ Φ_1_raw z₀ :=
            euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z₀ ((contDiffAt_const.add euc4SndCLM.contDiff.contDiffAt).prodMk hv_at)
          have hnorm_at : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖euc4FstCLM y‖) z₀ := by
            have hu0 : 0 < ‖euc4FstCLM z₀‖ := by rw [childBWire_fst_euc2Prod]; linarith
            have h := (Real.contDiffAt_sqrt (by positivity : ‖euc4FstCLM z₀‖ ^ 2 ≠ 0)).comp z₀
              (childBWire_contDiff_norm_sq_euc2.comp euc4FstCLM.contDiff).contDiffAt
            exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (Real.sqrt_sq (norm_nonneg _)).symm)
          have hτ_at : ContDiffAt ℝ ∞ (fun y : Euc4 => τ₂ ‖euc4FstCLM y‖) z₀ := hτ₂_cd.contDiffAt.comp z₀ hnorm_at
          have hΦb_fd : HasFDerivAt Φ_blend
              ((1 - τ₂ ‖u‖) • fderiv ℝ Φ_0_raw z₀ + τ₂ ‖u‖ • fderiv ℝ Φ_1_raw z₀) z₀ := by
            have h1 := ((hasFDerivAt_const (1 : ℝ) z₀).sub (hτ_at.differentiableAt (by simp)).hasFDerivAt).smul
              (hΦ0_at.differentiableAt (by simp)).hasFDerivAt
            have h2 := (hτ_at.differentiableAt (by simp)).hasFDerivAt.smul
              (hΦ1_at.differentiableAt (by simp)).hasFDerivAt
            have hsum := h1.add h2
            refine hsum.congr_fderiv ?_; ext x
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, zero_sub, neg_smul,
              ContinuousLinearMap.smul_apply, childBWire_fst_euc2Prod, hΦ0_z0, hΦ1_z0]
            module
          have hfst_Φ1 : euc4FstCLM (fderiv ℝ Φ_1_raw z₀ dz) = dw := by
            have heq : (fun y : Euc4 => euc4FstCLM (Φ_1_raw y)) = fun y => Raw.x_hit.1 + euc4SndCLM y := by
              funext y; exact childBWire_fst_euc2Prod _ _
            have hfd1 : HasFDerivAt (fun y => euc4FstCLM (Φ_1_raw y)) euc4SndCLM z₀ := by
              rw [heq]; simpa using (hasFDerivAt_const Raw.x_hit.1 z₀).add euc4SndCLM.hasFDerivAt
            have hfd2 := euc4FstCLM.hasFDerivAt.comp z₀ (hΦ1_at.differentiableAt (by simp)).hasFDerivAt
            exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L dz) (hfd2.unique hfd1)
          have hfst_Φ0 : euc4FstCLM (fderiv ℝ Φ_0_raw z₀ dz) = dw := by
            let Ψ_in : Euc4 → Euc4 := fun y =>
              euc2ProdToEuc4 (v_col (euc4FstCLM y), A_inv (v_col (euc4FstCLM y)) (euc4SndCLM y))
            have hΨin_z0 : Ψ_in z₀ = euc2ProdToEuc4 (v_col u, 0) := by
              dsimp only [Ψ_in, z₀]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
            have hΨin_snd : euc4SndCLM (fderiv ℝ Ψ_in z₀ dz) = A_inv (v_col u) dw := by
              have hA_d : HasFDerivAt (fun y : Euc4 => A_inv (v_col (euc4FstCLM y)) (euc4SndCLM y))
                  ((A_inv (v_col u)).comp euc4SndCLM) z₀ := by
                have h1 := ((hAinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv_lt)).comp z₀ hv_at).differentiableAt (by simp)
                have h2 := h1.hasFDerivAt.clm_apply euc4SndCLM.hasFDerivAt
                refine h2.congr_fderiv ?_; ext x
                simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
                  ContinuousLinearMap.comp_apply, childBWire_fst_euc2Prod, childBWire_snd_euc2Prod,
                  map_zero, add_zero]
              have heq : (fun y => euc4SndCLM (Ψ_in y)) = fun y => A_inv (v_col (euc4FstCLM y)) (euc4SndCLM y) := by
                funext y; exact childBWire_snd_euc2Prod _ _
              have hfd1 : HasFDerivAt (fun y => euc4SndCLM (Ψ_in y)) ((A_inv (v_col u)).comp euc4SndCLM) z₀ := by
                rw [heq]; exact hA_d
              have hfd2 := euc4SndCLM.hasFDerivAt.comp z₀ (harg_at.differentiableAt (by simp)).hasFDerivAt
              exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L dz) (hfd2.unique hfd1)
            have hPloc_fd : HasFDerivAt Φ_0_raw
                ((fderiv ℝ P_loc (euc2ProdToEuc4 (v_col u, 0))).comp (fderiv ℝ Ψ_in z₀)) z₀ := by
              have hP0 : HasFDerivAt P_loc (fderiv ℝ P_loc (euc2ProdToEuc4 (v_col u, 0))) (Ψ_in z₀) := by
                rw [hΨin_z0]
                exact ((hPloc_cd.contDiffAt (hΩP_open.mem_nhds (hSlice_ΩP _ hv_lt))).differentiableAt (by simp)).hasFDerivAt
              exact hP0.comp z₀ (harg_at.differentiableAt (by simp)).hasFDerivAt
            rw [hPloc_fd.fderiv, ContinuousLinearMap.comp_apply]
            set dΨ := fderiv ℝ Ψ_in z₀ dz
            have hdΨ_split : dΨ = euc2ProdToEuc4 (euc4FstCLM dΨ, 0) + euc2ProdToEuc4 (0, A_inv (v_col u) dw) := by
              rw [← hΨin_snd, ← euc2ProdToEuc4_euc4ToEuc2Prod dΨ]
              ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM]
            rw [hdΨ_split, map_add, map_add]
            have hfst_tang0 : euc4FstCLM (fderiv ℝ P_loc (euc2ProdToEuc4 (v_col u, 0))
                (euc2ProdToEuc4 (euc4FstCLM dΨ, 0))) = 0 := by
              set dv := euc4FstCLM dΨ
              have hev : (fun t : ℝ => euc4FstCLM (P_loc (euc2ProdToEuc4 (v_col u + t • dv, 0)))) =ᶠ[𝓝 (0 : ℝ)]
                  fun _ => Raw.x_hit.1 := by
                filter_upwards [(continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
                  (Metric.isOpen_ball.mem_nhds (by simpa using hv_lt))] with t ht
                rw [hPloc_zero _ ht, childBWire_fst_euc2Prod]
              have hd1 : HasDerivAt (fun t : ℝ => euc4FstCLM (P_loc (euc2ProdToEuc4 (v_col u + t • dv, 0)))) 0 (0 : ℝ) :=
                (hasDerivAt_const (0 : ℝ) Raw.x_hit.1).congr_of_eventuallyEq hev
              have hd2 : HasDerivAt (fun t : ℝ => euc4FstCLM (P_loc (euc2ProdToEuc4 (v_col u + t • dv, 0))))
                  (euc4FstCLM (fderiv ℝ P_loc (euc2ProdToEuc4 (v_col u, 0)) (euc2ProdToEuc4 (dv, 0)))) (0 : ℝ) := by
                have hlin : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (v_col u + t • dv, 0)) (euc2ProdToEuc4 (dv, 0)) (0 : ℝ) :=
                  euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
                    ((by simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add (v_col u)).prodMk
                      (hasDerivAt_const (0 : ℝ) 0))
                have hP0 : HasFDerivAt P_loc (fderiv ℝ P_loc (euc2ProdToEuc4 (v_col u, 0)))
                    (euc2ProdToEuc4 (v_col u + (0 : ℝ) • dv, 0)) := by
                  simp only [zero_smul, add_zero]
                  exact ((hPloc_cd.contDiffAt (hΩP_open.mem_nhds (hSlice_ΩP _ hv_lt))).differentiableAt (by simp)).hasFDerivAt
                exact euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hP0.comp_hasDerivAt (0 : ℝ) hlin)
              exact hd2.unique hd1
            rw [hfst_tang0, zero_add]
            exact hAinv_right (v_col u) hv_lt dw
          have hsum0 := congrArg euc4FstCLM (hΦb_fd.fderiv ▸ hdz)
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul, map_zero,
            hfst_Φ0, hfst_Φ1, ← add_smul, sub_add_cancel, one_smul] at hsum0
          exact hsum0
        -- Step B: With `dw = 0`, `Φ_blend (u + t • du, 0) = (x_hit, v_col (u + t • du))`, so `du = 0`!
        have hdz_eq : dz = euc2ProdToEuc4 (du, 0) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod dz]; exact congrArg euc2ProdToEuc4 (Prod.ext rfl hdw0)
        have hdu0 : du = 0 := by
          have hev : (fun t : ℝ => euc4SndCLM (Φ_blend (z₀ + t • dz))) =ᶠ[𝓝 (0 : ℝ)]
              fun t : ℝ => v_col (u + t • du) := by
            have hopen_u : IsOpen {x : Euc 2 | 1 - δ < ‖x‖ ∧ ‖x‖ < 1 + Punc.δ_σ / 2} :=
              (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
            filter_upwards [(continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
              (hopen_u.mem_nhds (by simp only [zero_smul, add_zero]; exact ⟨by linarith, by linarith [Punc.hδσ_pos]⟩))]
              with t ht
            have hpt : z₀ + t • dz = euc2ProdToEuc4 (u + t • du, 0) := by
              rw [hdz_eq]; ext i; fin_cases i <;> simp [z₀, euc2ProdToEuc4, PiLp.add_apply, PiLp.smul_apply]
            rw [hpt]
            have hvl : v_col (u + t • du) ∈ Metric.ball (0 : Euc 2) R_p :=
              mem_ball_zero_iff.mpr (hvcol_lt_Rp ht.1.le ht.2.le)
            have h0 : Φ_0_raw (euc2ProdToEuc4 (u + t • du, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col (u + t • du)) := by
              dsimp only [Φ_0_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, map_zero]
              exact hPloc_zero _ hvl
            have h1 : Φ_1_raw (euc2ProdToEuc4 (u + t • du, 0)) = euc2ProdToEuc4 (Raw.x_hit.1, v_col (u + t • du)) := by
              dsimp only [Φ_1_raw]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod, add_zero]
            dsimp only [Φ_blend]; rw [h0, h1, ← add_smul, sub_add_cancel, one_smul, childBWire_snd_euc2Prod]
          have hhu_open : IsOpen {x : Euc 2 | 1 - δ < ‖x‖ ∧ ‖x‖ < 1 + Punc.δ_σ} :=
            (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
          have hd1 : HasDerivAt (fun t : ℝ => euc4SndCLM (Φ_blend (z₀ + t • dz))) (fderiv ℝ v_col u du) (0 : ℝ) := by
            have hlin : HasDerivAt (fun t : ℝ => u + t • du) du (0 : ℝ) := by
              simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u
            have hv0 : HasFDerivAt v_col (fderiv ℝ v_col u) (u + (0 : ℝ) • du) := by
              simp only [zero_smul, add_zero]
              exact ((hvcol_cd.contDiffAt (hhu_open.mem_nhds ⟨by linarith, by linarith [Punc.hδσ_pos]⟩)).differentiableAt (by simp)).hasFDerivAt
            exact (hv0.comp_hasDerivAt (0 : ℝ) hlin).congr_of_eventuallyEq hev
          have hd2 : HasDerivAt (fun t : ℝ => euc4SndCLM (Φ_blend (z₀ + t • dz)))
              (euc4SndCLM (fderiv ℝ Φ_blend z₀ dz)) (0 : ℝ) := by
            have hlin : HasDerivAt (fun t : ℝ => z₀ + t • dz) dz (0 : ℝ) := by
              simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z₀
            have hΦ0 : HasFDerivAt Φ_blend (fderiv ℝ Φ_blend z₀) (z₀ + (0 : ℝ) • dz) := by
              simp only [zero_smul, add_zero]; exact (hΦb_cd.differentiableAt (by simp)).hasFDerivAt
            exact euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hΦ0.comp_hasDerivAt (0 : ℝ) hlin)
          have hdv0 : fderiv ℝ v_col u du = 0 := (hd1.unique hd2).trans (by rw [hdz, map_zero])
          have hv_bij := childBWire_radial_collar_bij_fderiv isOpen_Ioo Punc.hγrad_cd
            (by linarith : 0 < ‖u‖) ⟨by linarith, by linarith [Punc.hδσ_pos]⟩
            (Punc.hγrad_ext_bounds ‖u‖ hlo hhi).1 (Punc.hγrad_deriv_neg ‖u‖ hlo hhi)
          exact hv_bij.1 (hdv0.trans (map_zero _).symm)
        rw [hdz_eq, hdu0]; ext i; fin_cases i <;> rfl
      have hΦb_bij : Function.Bijective (fderiv ℝ Φ_blend z₀) :=
        ⟨hΦb_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hΦb_inj⟩
      have hΦz0_U : Φ_blend z₀ ∈ Raw.U_ret :=
        hrB_Uret u ⟨by linarith, hhi⟩ 0 hrB_pos
      have hFstr_diff : DifferentiableAt ℝ (chartAt Euc4 (E_B z₀) ∘ F_str) (Φ_blend z₀) := by
        have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E_B z₀)) (F_str (Φ_blend z₀)) :=
          contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
        exact (contMDiffAt_iff_contDiffAt.mp
          (he_at.comp (Φ_blend z₀) (Raw.hFstr_cd.contMDiffAt (Raw.hUret_open.mem_nhds hΦz0_U)))).differentiableAt (by simp)
      have hchain : fderiv ℝ (chartAt Euc4 (E_B z₀) ∘ E_B) z₀ =
          (fderiv ℝ (chartAt Euc4 (E_B z₀) ∘ F_str) (Φ_blend z₀)).comp (fderiv ℝ Φ_blend z₀) :=
        (hFstr_diff.hasFDerivAt.comp z₀ (hΦb_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hchain]
      exact (Raw.hFstr_bij (Φ_blend z₀) hΦz0_U).comp hΦb_bij
  -- Step 4: Regularity tube `r_reg`, collar injectivity `r_inj`, and all closed-obstacle / chart-ball scales!
  obtain ⟨r_reg, hrreg_pos, hTh_reg_sub, hTh_reg_bij⟩ := childBWire_exists_reg_tube
    hUE1_open (isCompact_closedBall (0 : Euc 2) (1 + Punc.δ_σ / 4))
    (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      rcases Set.mem_singleton_iff.mp hw with rfl
      exact ⟨by rw [childBWire_fst_euc2Prod]; linarith [mem_closedBall_zero_iff.mp hu, Punc.hδσ_pos],
        by rw [childBWire_snd_euc2Prod, norm_zero]; exact hrB_pos⟩)
    hE1_sm hE1_bij0
  let U_reg : Set Euc4 := Metric.thickening r_reg (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) (1 + Punc.δ_σ / 4) ×ˢ {(0 : Euc 2)}))
  -- Outer-collar injectivity on `{1/2 ≤ ‖u‖ ≤ 1} × {0}` → `r_inj > 0` via `r2b_injOn_open_nhds_of_compact`!
  let K_col : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc 2 | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc 2)})
  have hKcol_cpt : IsCompact K_col :=
    (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKcol_sub : K_col ⊆ U_reg := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
      ⟨(u, 0), ⟨mem_closedBall_zero_iff.mpr (by linarith [hu.2, Punc.hδσ_pos]), rfl⟩, rfl⟩, by simp [hrreg_pos]⟩
  have hKcol_inj : Set.InjOn E₁ K_col := by
    rintro _ ⟨⟨u₁, w₁⟩, ⟨hu₁, hw₁⟩, rfl⟩ _ ⟨⟨u₂, w₂⟩, ⟨hu₂, hw₂⟩, rfl⟩ hEq
    rcases Set.mem_singleton_iff.mp hw₁ with rfl; rcases Set.mem_singleton_iff.mp hw₂ with rfl
    rw [hE1_zero (by linarith [hu₁.2, Punc.hδσ_pos]), hE1_zero (by linarith [hu₂.2, Punc.hδσ_pos])] at hEq
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      have hσ_ne : (⟨Punc.σ u₁, mem_sphere_zero_iff_norm.mpr (Punc.hσ_sphere u₁ (by linarith [hu₁.2, Punc.hδσ_pos]))⟩ : SphereS2) ≠
          ⟨Punc.σ u₂, mem_sphere_zero_iff_norm.mpr (Punc.hσ_sphere u₂ (by linarith [hu₂.2, Punc.hδσ_pos]))⟩ := fun h =>
        hne (Punc.hσ_inj (mem_closedBall_zero_iff.mpr (by linarith [hu₁.2, Punc.hδσ_pos]))
          (mem_closedBall_zero_iff.mpr (by linarith [hu₂.2, Punc.hδσ_pos])) (congrArg Subtype.val h))
      obtain ⟨⟨s, v, hv_lt, hq1⟩, _⟩ := Raw.hDP_in_sheets _ _ hσ_ne hEq
      have hu1_ball := (Punc.hCap_mem_iff s ⟨u₁, mem_closedBall_zero_iff.mpr hu₁.2⟩ v
        (congrArg Subtype.val hq1)).mp hv_lt
      have hu1_half := mem_ball_zero_iff.mp (Punc.hBall_half s (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [Punc.hδ_pos s]) hu1_ball)))
      linarith [hu₁.1]
    rw [hu_eq]
  obtain ⟨r_inj, hrinj_pos, _, hInj_col⟩ := r2b_injOn_open_nhds_of_compact
    Metric.isOpen_thickening hKcol_cpt hKcol_sub (hE1_sm.mono hTh_reg_sub) hTh_reg_bij hKcol_inj
  -- Operator-norm bound `M_A` of `A_inv (v_safe u)` on `closedBall 0 (1 - 7*δ/12)` (for `hFraming_sub` on Piece A)
  have hAi_safe_cont : ContinuousOn (fun u : Euc 2 => ‖A_inv (v_safe u)‖) (Metric.closedBall (0 : Euc 2) 1) :=
    continuous_norm.comp_continuousOn (hAinv_cd.continuousOn.comp
      (hvsafe_cd.continuousOn.mono (Metric.closedBall_subset_ball (by linarith [Punc.hδσ_pos])))
      fun u hu => mem_ball_zero_iff.mpr (hvsafe_lt_Rp u (by linarith [mem_closedBall_zero_iff.mp hu, Punc.hδσ_pos])))
  obtain ⟨u_max, _, hu_max⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) hAi_safe_cont
  let M_A : ℝ := max 1 ‖A_inv (v_safe u_max)‖
  have hMA_pos : 0 < M_A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Closed obstacle sets for `E₁` and arrival cylinder `C_arr`
  let Z_forStage1 : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening
  have hZforS1_cl : IsClosed Z_forStage1 :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
  let Z_ownTori : Set M := ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D
  have hZownTori_cl : IsClosed Z_ownTori :=
    isClosed_iUnion_of_finite fun j =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed
  let Z_locFill : Set M := ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (_ : ¬ S1.isParTorus l j),
    (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j})
  have hZlocFill_cl : IsClosed Z_locFill := childBWire_localFillClosed_isClosed S1
  have hGrope_sub_loc : s2bLocalFillGropeUnion S1 ⊆ Z_locFill := by
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨⟨l, j⟩, hxj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hxj
    | localFill _ fill _ _ _ _ _ _ =>
      simp only [hk] at hxj
      have hnot : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion₂.mpr ⟨j, hnot, ?_⟩⟩
      obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := (Set.union_subset fill.hGA_sub fill.hGB_sub) hxj
      exact ⟨handleToEuc4 p, ⟨p, hp.1.le, rfl⟩, rfl⟩
  let Z_collars : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  have hZcol_cl : IsClosed Z_collars := SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv
  have hRetBase_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ k) := by
    rw [← Raw.hRetBase_eq]
    have hKcpt : IsCompact (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      (hA_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4
    have hsub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ Raw.U_ret :=
      (Set.image_mono (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos])))).trans Raw.hUret_sub
    exact (hKcpt.image_of_continuousOn (Raw.hFstr_cd.continuousOn.mono hsub)).isClosed
  let Z_dualAll : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  have hZdual_cl : IsClosed Z_dualAll := by
    have hNS_eq (m : Qv.Q.S.κ) : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m =
        (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelNeckAndSlab := by
      ext x; constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
        · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
        · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hNS_cpt (m : Qv.Q.S.κ) : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      rw [hNS_eq m]
      exact s31s_v0ModelNeckAndSlab_isCompact.image_of_continuousOn
        (((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le).mono fun z hz =>
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hz)))
    have hNS_sub (m : Qv.Q.S.κ) : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
      rw [hNS_eq m]; rintro _ ⟨z, hz, rfl⟩
      exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
        ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hz)), rfl⟩
    have hEq : Z_dualAll = (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) := by
      ext x; simp only [Z_dualAll, SwarmV5.swarmRound2ExactDualCore, Set.mem_union, Set.mem_iUnion]; tauto
    rw [hEq]
    exact ((Qv.swarm_corner_balls_lf.subset hNS_sub).isClosed_iUnion fun m => (hNS_cpt m).isClosed).union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion fun m =>
        (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  let Z_common : Set M :=
    stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪ Z_forStage1 ∪ Z_ownTori ∪ Z_locFill ∪ Z_collars
  have hZcom_cl : IsClosed Z_common :=
    ((((Qv.Q.S.isClosed_obstacleW.union hZbody_cl).union hZforS1_cl).union hZownTori_cl).union hZlocFill_cl).union hZcol_cl
  have hSfin_disj_Zcom : Disjoint (Set.range Raw.S_fin.framing) Z_common := by
    refine (((((Raw.S_fin.disjoint_K.union_right Raw.hFraming_disj_body).union_right
      (disjoint_iUnion_right.mpr fun l => Raw.hFraming_disj_foreignStage1 l.1 l.2)).union_right
      (disjoint_iUnion_right.mpr Raw.hFraming_disj_ownTori)).union_right
      (disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        disjoint_iUnion_right.mpr fun hnot => Raw.hFraming_disj_localFill l j hnot)).union_right
      (disjoint_iUnion_right.mpr Raw.hFraming_disj_collar))
  -- 4A: `s_obs` so `E₁ (u, s • w)` avoids `Z_common ∪ S1.B.swarmRetainedBase S1.ρ k` for all `‖u‖ ≤ 1, ‖w‖ ≤ 1`!
  have hE1_cont_D2 : ContinuousOn E₁ (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) r_B)) :=
    hE1_sm.continuousOn.mono (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      exact ⟨by rw [childBWire_fst_euc2Prod]; linarith [mem_closedBall_zero_iff.mp hu, Punc.hδσ_pos],
        by rw [childBWire_snd_euc2Prod]; exact mem_ball_zero_iff.mp hw⟩)
  obtain ⟨s_obs, hsobs_pos, _, hsobs_ok⟩ := childBWire_exists_small_scale_avoid_closed
    (isCompact_closedBall (0 : Euc 2) 1) hrB_pos (hZcom_cl.union hRetBase_cl) hE1_cont_D2
    fun u hu => by
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      rw [hE1_zero (by linarith [Punc.hδσ_pos])]
      rintro (hcom | hret)
      · exact Set.disjoint_left.mp hSfin_disj_Zcom (Raw.S_fin.range_core_subset ⟨_, rfl⟩) hcom
      · rw [← Raw.hRetBase_eq] at hret
        rcases hret with ⟨_, ⟨⟨u_b, v_b⟩, ⟨hub, hvb⟩, rfl⟩, hEq⟩
        have hgr := Raw.hRet_graph_iff _ u_b v_b hub.1 hub.2 (by linarith [mem_closedBall_zero_iff.mp hvb, Raw.hε_pos]) hEq.symm
        have hnot := (Punc.hσ_range (Punc.σ u) (Punc.hσ_sphere u (by linarith [Punc.hδσ_pos]))).mp ⟨u, hu, rfl⟩
        exact hnot ⟨v_b, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hvb, Raw.hε_pos]), hgr.2.symm⟩
  -- 4B: `s_cball_B` so `E₁ (u, s • w) ∈ C.imgOpenBall` on `{1 - 9*δ/12 ≤ ‖u‖ ≤ 1}`!
  let K_B1 : Set (Euc 2) := {u : Euc 2 | 1 - 9 * δ / 12 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hKB1_cpt : IsCompact K_B1 :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  obtain ⟨s_cbB, hscbB_pos, _, hscbB_ok⟩ := childBWire_exists_small_scale_avoid_closed
    hKB1_cpt hrB_pos (Qv.Q.cornerChart k).chart.isOpen_imgOpenBall.isClosed_compl
    (hE1_cont_D2.mono (Set.image_mono (Set.prod_mono (fun _ h => mem_closedBall_zero_iff.mpr h.2) Subset.rfl)))
    fun u hu => by
      rw [hE1_zero (by linarith [hu.2, Punc.hδσ_pos])]
      have hlo : 1 - δ ≤ ‖u‖ := by linarith [hu.1]
      have hhi : ‖u‖ ≤ 1 + Punc.δ_σ / 2 := by linarith [hu.2, Punc.hδσ_pos]
      have hσ_eq : Punc.σ u = Raw.γ_punc (v_col u) := Punc.hσ_collar u hlo hhi
      have hvl : ‖v_col u‖ ≤ 1 + 2 * Raw.ε_punc := (hvcol_lt_Rp hlo hhi).le
      have hq_eq : (⟨Punc.σ u, mem_sphere_zero_iff_norm.mpr (Punc.hσ_sphere u (by linarith [hu.2, Punc.hδσ_pos]))⟩ : SphereS2) =
          ⟨Raw.γ_punc (v_col u), mem_sphere_zero_iff_norm.mpr (Raw.hγ_sphere _ (by linarith [Raw.hε_pos]))⟩ :=
        Subtype.ext hσ_eq
      rw [hq_eq, Raw.hγ_core_eq _ hvl]
      exact not_not.mpr (Raw.hγ_core_in_cball _ hvl)
  -- 4C: `s_shell` so `E₁ (u, s • w)` avoids compact `K_shell_cl := F_str '' (A_ret × closedBall 0 (1 + ε_punc))`
  -- on `closedBall 0 (1 - 5*δ/12)`!
  let K_shell_cl : Set M := F_str '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + Raw.ε_punc)))
  have hKsh_cl : IsClosed K_shell_cl := by
    have hcpt : IsCompact (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + Raw.ε_punc))) :=
      (hA_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4
    have hsub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + Raw.ε_punc)) ⊆ Raw.U_ret :=
      (Set.image_mono (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos])))).trans Raw.hUret_sub
    exact (hcpt.image_of_continuousOn (Raw.hFstr_cd.continuousOn.mono hsub)).isClosed
  obtain ⟨s_shell, hssh_pos, _, hssh_ok⟩ := childBWire_exists_small_scale_avoid_closed
    (isCompact_closedBall (0 : Euc 2) (1 - 5 * δ / 12)) hrB_pos hKsh_cl
    (hE1_cont_D2.mono (Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall (by linarith)) Subset.rfl)))
    fun u hu hmem => by
      have hu_le : ‖u‖ ≤ 1 - 5 * δ / 12 := mem_closedBall_zero_iff.mp hu
      rw [hE1_zero (by linarith [Punc.hδσ_pos])] at hmem
      rcases hmem with ⟨_, ⟨⟨u_b, v_b⟩, ⟨hub, hvb⟩, rfl⟩, hEq⟩
      have hvb_le : ‖v_b‖ ≤ 1 + Raw.ε_punc := mem_closedBall_zero_iff.mp hvb
      have hgr := Raw.hRet_graph_iff _ u_b v_b hub.1 hub.2 (by linarith [Raw.hε_pos]) hEq.symm
      rcases lt_or_eq_of_le hvb_le with hlt | heq
      · exact (Punc.hσ_range (Punc.σ u) (Punc.hσ_sphere u (by linarith [Punc.hδσ_pos]))).mp
          ⟨u, mem_closedBall_zero_iff.mpr (by linarith), rfl⟩ ⟨v_b, mem_ball_zero_iff.mpr hlt, hgr.2.symm⟩
      · have hv_pos : 0 < ‖v_b‖ := by linarith [Raw.hε_pos]
        let u' : Euc 2 := ‖v_b‖⁻¹ • v_b
        have hu'_n : ‖u'‖ = 1 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
        have hσ_u' : Punc.σ u' = Raw.γ_punc v_b := by
          rw [Punc.hσ_collar u' (by linarith) (by linarith [Punc.hδσ_pos]), hu'_n, Punc.hγrad_1, inv_one, one_smul]
          congr 1; dsimp only [u']; rw [← heq, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        have huu' : u = u' := Punc.hσ_inj (mem_closedBall_zero_iff.mpr (by linarith [Punc.hδσ_pos]))
          (mem_closedBall_zero_iff.mpr (by linarith [Punc.hδσ_pos])) (hgr.2.trans hσ_u'.symm)
        rw [huu', hu'_n] at hu_le; linarith
  -- 4D: `s_arr_cb` and `s_arr_obs` for arrival cylinder `F_str (x_hit + s • w, v)` over `‖v‖ ≤ 1 + ε_punc`!
  have hFstr_arr_cont : ContinuousOn F_str
      (euc2ProdToEuc4 '' (Metric.ball Raw.x_hit.1 Raw.r_str_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + Raw.ε_punc))) :=
    Raw.hFstr_cd.continuousOn.mono (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact Raw.hUret_sub ⟨(u, v), ⟨hBox_sub_A (Metric.ball_subset_closedBall hu),
        Metric.closedBall_subset_closedBall (by linarith [Raw.hε_pos]) hv⟩, rfl⟩)
  obtain ⟨s_acb, hsacb_pos, _, hsacb_ok⟩ := childBWire_exists_small_scale_fst_avoid_closed
    (isCompact_closedBall (0 : Euc 2) (1 + Raw.ε_punc)) Raw.hr_str_pos
    (Qv.Q.cornerChart k).chart.isOpen_imgOpenBall.isClosed_compl hFstr_arr_cont
    fun v hv => not_not.mpr (Raw.hγ_core_in_cball v (by linarith [mem_closedBall_zero_iff.mp hv, Raw.hε_pos]))
  obtain ⟨s_aobs, hsaobs_pos, _, hsaobs_ok⟩ := childBWire_exists_small_scale_fst_avoid_closed
    (isCompact_closedBall (0 : Euc 2) (1 + Raw.ε_punc)) Raw.hr_str_pos
    (hZcom_cl.union hZdual_cl) hFstr_arr_cont
    fun v hv => by
      have hv_le : ‖v‖ ≤ 1 + 2 * Raw.ε_punc := by linarith [mem_closedBall_zero_iff.mp hv, Raw.hε_pos]
      have hv_lt : ‖v‖ < 1 + (5 / 2) * Raw.ε_punc := by linarith [Raw.hε_pos]
      let q : SphereS2 := ⟨Raw.γ_punc v, mem_sphere_zero_iff_norm.mpr (Raw.hγ_sphere v hv_lt)⟩
      rw [← Raw.hγ_core_eq v hv_le]
      rintro (hcom | hdual)
      · exact Set.disjoint_left.mp hSfin_disj_Zcom (Raw.S_fin.range_core_subset ⟨q, rfl⟩) hcom
      · rcases Set.mem_iUnion.mp hdual with ⟨m, hns | ⟨v_m, hvm⟩⟩
        · exact Set.disjoint_left.mp (Raw.hCore_clear_neckSlab m) ⟨q, rfl⟩ hns
        · obtain ⟨s, u_c, hu_lt, hq_eq⟩ := Raw.hSheet_hits_only m q v_m hvm.symm
          have hq2_lt : |q.1 2| < 1 / 2 := Raw.hγ_neck v hv_lt
          have hq2_ge : (1 / 2 : ℝ) ≤ |q.1 2| := by
            rw [hq_eq]
            have hu1 : ‖(u_c : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u_c.2
            have hsq : 1 / 4 ≤ 1 - (3 / 4 : ℝ) * ‖(u_c : Euc 2)‖ ^ 2 := by nlinarith [norm_nonneg (u_c : Euc 2)]
            have hrt : 1 / 2 ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u_c : Euc 2)‖ ^ 2) := by
              rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_le_sqrt hsq
            cases s <;> simp [swarmContractionCapParam, abs_of_nonneg (Real.sqrt_nonneg _)] <;> linarith
          linarith
  -- Step 5: Pick SINGLE final normal scale `s_w = ρ_punc > 0` satisfying ALL bounds simultaneously!
  let s_w : ℝ := min (min (min (r_reg / 4) (r_B / 4)) (min (r_inj / 2) (1 / (M_A + 1))))
    (min (min (Raw.r_str_box / 3) s_obs) (min (min s_cbB s_shell) (min s_acb s_aobs)))
  have hsw_pos : 0 < s_w :=
    lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (half_pos hrinj_pos) (by positivity)))
      (lt_min (lt_min (by linarith [Raw.hr_str_pos]) hsobs_pos)
        (lt_min (lt_min hscbB_pos hssh_pos) (lt_min hsacb_pos hsaobs_pos)))
  have hsw_rreg : 2 * s_w < r_reg := by
    have : s_w ≤ r_reg / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _); linarith
  have hsw_rB : 2 * s_w < r_B := by
    have : s_w ≤ r_B / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _); linarith
  have hsw_rinj : s_w < r_inj := by
    have : s_w ≤ r_inj / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _); linarith
  have hsw_MA : s_w * M_A ≤ 1 := by
    have h1 : s_w ≤ 1 / (M_A + 1) := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    calc s_w * M_A ≤ (1 / (M_A + 1)) * M_A := mul_le_mul_of_nonneg_right h1 hMA_pos.le
      _ = M_A / (M_A + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hsw_box : 2 * s_w < Raw.r_str_box := by
    have : s_w ≤ Raw.r_str_box / 3 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _); linarith
  have hsw_obs : s_w ≤ s_obs := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hsw_cbB : s_w ≤ s_cbB := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsw_sh : s_w ≤ s_shell := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsw_acb : s_w ≤ s_acb := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsw_aobs : s_w ≤ s_aobs := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Step 6: Global `C^∞` map `E : Euc4 → M`, boundary `b_punc`, and `SmoothCap4D b_punc`!
  let clampU : Euc 2 → Euc 2 := childBWireRadialClamp (1 + Punc.δ_σ / 8) (1 + Punc.δ_σ / 4)
  let clampW : Euc 2 → Euc 2 := childBWireRadialClamp (3 / 2) 2
  let preE : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (clampU (euc4FstCLM z), s_w • clampW (euc4SndCLM z))
  let E : Euc4 → M := E₁ ∘ preE
  have hpreE_cd : ContDiff ℝ ∞ preE :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((childBWireRadialClamp_contDiff (by linarith [Punc.hδσ_pos]) (by linarith [Punc.hδσ_pos])).comp euc4FstCLM.contDiff).prodMk
        (((childBWireRadialClamp_contDiff (by norm_num) (by norm_num)).comp euc4SndCLM.contDiff).const_smul s_w))
  have hpreE_in_Ureg (z : Euc4) : preE z ∈ U_reg := by
    have hu_lt : ‖clampU (euc4FstCLM z)‖ < 1 + Punc.δ_σ / 4 :=
      childBWireRadialClamp_norm_lt (by linarith [Punc.hδσ_pos]) (by linarith [Punc.hδσ_pos]) _
    have hw_lt : ‖clampW (euc4SndCLM z)‖ < 2 := childBWireRadialClamp_norm_lt (by norm_num) (by norm_num) _
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (clampU (euc4FstCLM z), 0),
      ⟨(clampU (euc4FstCLM z), 0), ⟨mem_closedBall_zero_iff.mpr hu_lt.le, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖preE z - euc2ProdToEuc4 (clampU (euc4FstCLM z), 0)‖ ^ 2 = ‖s_w • clampW (euc4SndCLM z)‖ ^ 2 := by
      rw [v0_euc4_norm_sq_split]
      have hf : euc4FstCLM (preE z - euc2ProdToEuc4 (clampU (euc4FstCLM z), 0)) = 0 := by
        rw [map_sub, childBWire_fst_euc2Prod, childBWire_fst_euc2Prod, sub_self]
      have hs : euc4SndCLM (preE z - euc2ProdToEuc4 (clampU (euc4FstCLM z), 0)) = s_w • clampW (euc4SndCLM z) := by
        rw [map_sub, childBWire_snd_euc2Prod, childBWire_snd_euc2Prod, sub_zero]
      rw [hf, hs, norm_zero, zero_pow two_ne_zero, zero_add]
    have hnorm_eq : ‖preE z - euc2ProdToEuc4 (clampU (euc4FstCLM z), 0)‖ = s_w * ‖clampW (euc4SndCLM z)‖ := by
      have h1 : ‖s_w • clampW (euc4SndCLM z)‖ = s_w * ‖clampW (euc4SndCLM z)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hsw_pos.le]
      rw [h1] at hsq
      nlinarith [norm_nonneg (preE z - euc2ProdToEuc4 (clampU (euc4FstCLM z), 0)),
        norm_nonneg (clampW (euc4SndCLM z)), hsw_pos]
    rw [hnorm_eq]; nlinarith
  have hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E :=
    contMDiff_iff_contMDiffOn_univ.mpr ((hE1_sm.mono hTh_reg_sub).comp hpreE_cd.contMDiff.contMDiffOn
      fun z _ => hpreE_in_Ureg z)
  have hpreE_on_handle (p : StandardHandle) :
      preE (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, s_w • p.2.1) := by
    dsimp only [preE, handleToEuc4]; rw [childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
    rw [childBWireRadialClamp_eq_self (by linarith [Punc.hδσ_pos]) (by linarith [Punc.hδσ_pos])
        (by linarith [mem_closedBall_zero_iff.mp p.1.2, Punc.hδσ_pos]),
      childBWireRadialClamp_eq_self (by norm_num) (by norm_num)
        (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
  have hE_bij_handle (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    let z₀ := handleToEuc4 p
    let S_lin : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s_w • euc4SndCLM))
    have hpre_ev : preE =ᶠ[𝓝 z₀] S_lin := by
      have hopen : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ < 1 + Punc.δ_σ / 8 ∧ ‖euc4SndCLM z‖ < 3 / 2} :=
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
      filter_upwards [hopen.mem_nhds ⟨by rw [childBWire_fst_euc2Prod]; linarith [mem_closedBall_zero_iff.mp p.1.2, Punc.hδσ_pos],
        by rw [childBWire_snd_euc2Prod]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩] with z ⟨hz1, hz2⟩
      dsimp only [preE, S_lin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply]
      rw [childBWireRadialClamp_eq_self (by linarith [Punc.hδσ_pos]) (by linarith [Punc.hδσ_pos]) hz1.le,
        childBWireRadialClamp_eq_self (by norm_num) (by norm_num) hz2.le]
    have hSlin_bij : Function.Bijective S_lin := by
      have hinj : Function.Injective S_lin := by
        rw [injective_iff_map_eq_zero]; intro z hz
        have hf : euc4FstCLM z = 0 := by simpa [S_lin, childBWire_fst_euc2Prod] using congrArg euc4FstCLM hz
        have hs : s_w • euc4SndCLM z = 0 := by simpa [S_lin, childBWire_snd_euc2Prod] using congrArg euc4SndCLM hz
        have hs0 : euc4SndCLM z = 0 := (smul_eq_zero.mp hs).resolve_left hsw_pos.ne'
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        have : euc4ToEuc2Prod z = (0, 0) := Prod.ext hf hs0
        rw [this]; ext i; fin_cases i <;> rfl
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hE1_diff : DifferentiableAt ℝ (chartAt Euc4 (E z₀) ∘ E₁) (preE z₀) := by
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E z₀)) (E₁ (preE z₀)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp
        (he_at.comp (preE z₀) (hE1_sm.contMDiffAt (hUE1_open.mem_nhds (hTh_reg_sub (hpreE_in_Ureg z₀)))))).differentiableAt (by simp)
    have hpre_fd : HasFDerivAt preE S_lin z₀ := S_lin.hasFDerivAt.congr_of_eventuallyEq hpre_ev
    have hchain : fderiv ℝ (chartAt Euc4 (E z₀) ∘ E) z₀ =
        (fderiv ℝ (chartAt Euc4 (E₁ (preE z₀)) ∘ E₁) (preE z₀)).comp S_lin :=
      (hE1_diff.hasFDerivAt.comp z₀ hpre_fd).fderiv
    rw [hchain]
    exact (hTh_reg_bij (preE z₀) (hpreE_in_Ureg z₀)).comp hSlin_bij
  -- Boundary `b_punc`
  let b_map : attachingRegion → M := fun q =>
    F_str (euc2ProdToEuc4 (Raw.x_hit.1 + s_w • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1))
  have hb_in_Uret (q : attachingRegion) :
      euc2ProdToEuc4 (Raw.x_hit.1 + s_w • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1) ∈ Raw.U_ret := by
    refine Raw.hUret_sub ⟨(Raw.x_hit.1 + s_w • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1), ⟨?_, ?_⟩, rfl⟩
    · refine hBox_sub_A ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsw_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp q.1.2.2, norm_nonneg q.1.2.1]
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [Raw.hε_pos]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
      linarith [Raw.hε_pos]
  have hb_eq_E (q : attachingRegion) : E (handleToEuc4 q.1) = b_map q := by
    change E₁ (preE (handleToEuc4 q.1)) = b_map q
    rw [hpreE_on_handle q.1]
    have hq1_n : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnot8 : ¬ ‖(q.1.1 : Euc 2)‖ < 1 - 8 * δ / 12 := by rw [hq1_n]; linarith
    have hτ2_1 : τ₂ ‖(q.1.1 : Euc 2)‖ = 1 := Real.smoothTransition.one_of_one_le (by
      rw [hq1_n, one_le_div (by positivity : (0 : ℝ) < δ / 6)]; linarith)
    dsimp only [E₁, E_B, Function.comp_apply, Φ_blend, Φ_1_raw]
    rw [childBWire_fst_euc2Prod, ite_eq_right_iff.mpr fun h => absurd h hnot8, hτ2_1, sub_self,
      zero_smul, zero_add, one_smul, childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
    dsimp only [b_map, v_col]; rw [hq1_n, Punc.hγrad_1, inv_one, one_smul]
  have hb_cont : Continuous b_map := by
    have hcont_h : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
      continuous_euc2ProdToEuc4.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    have hEq : b_map = fun q : attachingRegion => E (handleToEuc4 q.1) := funext fun q => (hb_eq_E q).symm
    rw [hEq]; exact hE_sm.continuous.comp (hcont_h.comp continuous_subtype_val)
  have hb_inj : Function.Injective b_map := fun q₁ q₂ hEq => by
    have hz := Raw.hFstr_inj (hb_in_Uret q₁) (hb_in_Uret q₂) hEq
    have h1 := congrArg euc4FstCLM hz; simp only [childBWire_fst_euc2Prod] at h1
    have h2 := congrArg euc4SndCLM hz; simp only [childBWire_snd_euc2Prod] at h2
    have hq2 : q₁.1.2.1 = q₂.1.2.1 := smul_right_injective (Euc 2) hsw_pos.ne' (add_left_cancel h1)
    have hq1 : q₁.1.1.1 = q₂.1.1.1 := smul_right_injective (Euc 2) (by linarith [Raw.hε_pos]) h2
    exact Subtype.ext (Prod.ext (Subtype.ext hq1) (Subtype.ext hq2))
  have hb_emb : Topology.IsEmbedding b_map := by
    have hAtt_cl : IsClosed attachingRegion :=
      isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hAtt_cl.isCompact
    have hcl : IsClosedMap b_map := hb_cont.isClosedMap
    refine ⟨?_, hb_inj⟩
    rw [Topology.isInducing_iff]
    ext U; constructor
    · intro hU
      refine ⟨(b_map '' Uᶜ)ᶜ, (hcl Uᶜ hU.isClosed_compl).isOpen_compl, ?_⟩
      ext x; simp [hb_inj.mem_set_image]
    · rintro ⟨V, hV, rfl⟩; exact hV.preimage hb_cont
  have hb_disj_K : Disjoint (Set.range b_map) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hW
    rw [← hb_eq_E q] at hW
    change E₁ (preE (handleToEuc4 q.1)) ∈ _ at hW
    rw [hpreE_on_handle q.1] at hW
    exact hsobs_ok s_w hsw_pos.le hsw_obs q.1.1.1 q.1.1.2 q.1.2.1 (mem_closedBall_zero_iff.mp q.1.2.2)
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))))
  let b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
    { map := b_map, isEmbedding := hb_emb, disjoint_obstacle := hb_disj_K }
  have hcont_h : Continuous (handleToEuc4 : StandardHandle → Euc4) :=
    continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  let D_disc : CInfFramedDisc b_punc :=
    { framing := ⟨fun p => E (handleToEuc4 p), hE_sm.continuous.comp hcont_h⟩
      agrees_boundary := hb_eq_E
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hW
        change E₁ (preE (handleToEuc4 p)) ∈ _ at hW
        rw [hpreE_on_handle p] at hW
        exact hsobs_ok s_w hsw_pos.le hsw_obs p.1.1 p.1.2 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))))
      locally_injective := childBWire_locally_injective_of_bij_fderiv hE_sm hE_bij_handle
      extMap := E
      contMDiff_extMap := hE_sm
      extMap_eq := fun _ => rfl }
  -- Prove `hOpen_disj_innerShell` (which also immediately gives `open_disj_bdy`!)
  have hOpen_disj_innerShell : Disjoint
      (D_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (F_str '' (euc2ProdToEuc4 '' (A_ret ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + Raw.ε_punc}))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_open, rfl⟩ ⟨_, ⟨⟨u_b, v_b⟩, ⟨hub, hv1, hv2⟩, rfl⟩, hEq⟩
    have hp1_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    change E₁ (preE (handleToEuc4 p)) = _ at hEq
    rw [hpreE_on_handle p] at hEq
    by_cases hle : ‖(p.1 : Euc 2)‖ ≤ 1 - 5 * δ / 12
    · exact hssh_ok s_w hsw_pos.le hsw_sh p.1.1 (mem_closedBall_zero_iff.mpr hle) p.2.1
        (mem_closedBall_zero_iff.mp p.2.2)
        (hEq.symm ▸ ⟨euc2ProdToEuc4 (u_b, v_b), ⟨(u_b, v_b), ⟨hub, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩, rfl⟩)
    · push Not at hle
      have hnot8 : ¬ ‖(p.1 : Euc 2)‖ < 1 - 8 * δ / 12 := by linarith
      have hτ2_1 : τ₂ ‖(p.1 : Euc 2)‖ = 1 := Real.smoothTransition.one_of_one_le (by
        rw [one_le_div (by positivity : (0 : ℝ) < δ / 6)]; linarith)
      have hE1_eq : E₁ (euc2ProdToEuc4 (p.1.1, s_w • p.2.1)) =
          F_str (euc2ProdToEuc4 (Raw.x_hit.1 + s_w • p.2.1, v_col p.1.1)) := by
        dsimp only [E₁, E_B, Function.comp_apply, Φ_blend, Φ_1_raw]
        rw [childBWire_fst_euc2Prod, ite_eq_right_iff.mpr fun h => absurd h hnot8, hτ2_1, sub_self,
          zero_smul, zero_add, one_smul, childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
      rw [hE1_eq] at hEq
      have hz1_U : euc2ProdToEuc4 (Raw.x_hit.1 + s_w • p.2.1, v_col p.1.1) ∈ Raw.U_ret := by
        refine Raw.hUret_sub ⟨(Raw.x_hit.1 + s_w • p.2.1, v_col p.1.1), ⟨hBox_sub_A ?_, ?_⟩, rfl⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsw_pos.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
        · exact mem_closedBall_zero_iff.mpr (hvcol_lt_Rp (by linarith) (by linarith [Punc.hδσ_pos])).le
      have hz2_U : euc2ProdToEuc4 (u_b, v_b) ∈ Raw.U_ret :=
        Raw.hUret_sub ⟨(u_b, v_b), ⟨hub, mem_closedBall_zero_iff.mpr (by linarith [Raw.hε_pos])⟩, rfl⟩
      have hzeq := Raw.hFstr_inj hz1_U hz2_U hEq.symm
      have hveq : v_col p.1.1 = v_b := by
        simpa [childBWire_snd_euc2Prod] using congrArg euc4SndCLM hzeq
      have hvn : ‖v_col p.1.1‖ = Punc.γ_rad ‖(p.1 : Euc 2)‖ := hvcol_norm (by linarith) (by linarith [Punc.hδσ_pos])
      have hgt : 1 + Raw.ε_punc < Punc.γ_rad ‖(p.1 : Euc 2)‖ := by
        rw [← Punc.hγrad_1]
        exact Punc.hγrad_strictAnti ⟨by linarith, by linarith [Punc.hδσ_pos]⟩
          ⟨by linarith, by linarith [Punc.hδσ_pos]⟩ hp1_lt
      rw [hveq] at hvn; linarith
  have hOpen_disj_bdy : Disjoint (D_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range b_punc.map) := by
    refine hOpen_disj_innerShell.mono_right ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨euc2ProdToEuc4 (Raw.x_hit.1 + s_w • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1),
      ⟨(Raw.x_hit.1 + s_w • q.1.2.1, (1 + Raw.ε_punc) • q.1.1.1), ⟨hBox_sub_A ?_, ?_, ?_⟩, rfl⟩, rfl⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsw_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp q.1.2.2, norm_nonneg q.1.2.1]
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [Raw.hε_pos]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
      linarith [Raw.hε_pos]
    · rw [norm_smul, Real.norm_of_nonneg (by linarith [Raw.hε_pos]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
  let D_sph : SmoothCap4D b_punc :=
    { disc := D_disc, bij_fderiv := hE_bij_handle, open_disj_bdy := hOpen_disj_bdy }
  -- Core formula `D_sph.disc.core u = Raw.S_fin.core (Punc.σ u)`
  have hDsph_core (u : ClosedD2) : D_sph.disc.core u =
      Raw.S_fin.core ⟨Punc.σ u.1, mem_sphere_zero_iff_norm.mpr
        (Punc.hσ_sphere u.1 (by linarith [mem_closedBall_zero_iff.mp u.2, Punc.hδσ_pos]))⟩ := by
    change E₁ (preE (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
    rw [hpreE_on_handle (u, ⟨0, mem_closedBall_self zero_le_one⟩), smul_zero]
    exact hE1_zero (by linarith [mem_closedBall_zero_iff.mp u.2, Punc.hδσ_pos])
  -- Step 7: Transport `hHit_inner`, `hHit_transv`, `hPair` via `s31s_twoBall_pairing_transport`!
  let TB : S31STwoBallSheetData Qv hLift S1 sep k Raw.Th D_sph :=
    { r₀ := Raw.r₀
      hr₀_pos := Raw.hr₀_pos
      hr₀_le := Raw.hr₀_le
      o_s := Raw.o_s
      ho_pos := Raw.ho_pos
      ho_lt := Raw.ho_lt
      c_s := Punc.c_s
      R_s := Punc.R_s
      hR_pos := Punc.hR_pos
      hBall_half := fun s => (Metric.closedBall_subset_closedBall (by linarith [Punc.hδ_pos s])).trans (Punc.hBall_half s)
      hBalls_disj := Punc.hBalls_disj
      φ_s := Punc.φ_s
      δ_s := Punc.δ_s
      hδ_pos := Punc.hδ_pos
      hφ_cd := fun s => (Punc.hφ_cd s).contDiffOn
      hφ_bij := Punc.hφ_bij
      hφ_inj := Punc.hφ_inj
      hφ_image := Punc.hφ_image
      hφ_image_open := Punc.hφ_image_open
      hAgree_ball := fun s z hz => by
        rw [hDsph_core]
        have hz_o : z ∈ Metric.ball (Punc.c_s s) (Punc.R_s s + Punc.δ_s s) :=
          Metric.closedBall_subset_ball (lt_add_of_pos_right (Punc.R_s s) (Punc.hδ_pos s)) hz
        have hcap := Punc.hCap_eq s z hz_o
        have hφ_le : ‖Punc.φ_s s z‖ ≤ 1 / 2 - Raw.r₀ := by
          have hm : Punc.φ_s s z ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - Raw.r₀) := by
            rw [← Punc.hφ_image s]; exact ⟨z, hz, rfl⟩
          exact mem_closedBall_zero_iff.mp hm
        let uφ : ClosedD2 := ⟨Punc.φ_s s z, mem_closedBall_zero_iff.mpr (Punc.hφ_le1 s z hz_o)⟩
        have hq_eq : (⟨Punc.σ z, mem_sphere_zero_iff_norm.mpr
            (Punc.hσ_sphere z (by
              have := mem_ball_zero_iff.mp (Punc.hBall_half s (Metric.ball_subset_closedBall hz_o))
              linarith [Punc.hδσ_pos]))⟩ : SphereS2) = swarmContractionCapParam s uφ := Subtype.ext hcap
        rw [hq_eq]
        exact Raw.hSheet_core_eq s uφ hφ_le
      hAgree_germ := fun s z hz => by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
        have hx_half : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp (Punc.hBall_half s
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [Punc.hδ_pos s]) hx)))
        let xD : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have hcore_eq : discCoreMap4D D_sph.disc x = D_sph.disc.core xD := discCoreMap4D_eq_core D_sph.disc xD
        rw [hcore_eq, hDsph_core xD]
        have hx_o : x ∈ Metric.ball (Punc.c_s s) (Punc.R_s s + Punc.δ_s s) :=
          Metric.ball_subset_ball (by linarith [Punc.hδ_pos s]) hx
        have hφ_le : ‖Punc.φ_s s x‖ ≤ 1 / 2 - Raw.r₀ := by
          have hm : Punc.φ_s s x ∈ Metric.closedBall (0 : Euc 2) (1 / 2 - Raw.r₀) := by
            rw [← Punc.hφ_image s]; exact ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
          exact mem_closedBall_zero_iff.mp hm
        let uφ : ClosedD2 := ⟨Punc.φ_s s x, mem_closedBall_zero_iff.mpr (Punc.hφ_le1 s x hx_o)⟩
        have hq_eq : (⟨Punc.σ x, mem_sphere_zero_iff_norm.mpr
            (Punc.hσ_sphere x (by linarith [Punc.hδσ_pos]))⟩ : SphereS2) = swarmContractionCapParam s uφ :=
          Subtype.ext (Punc.hCap_eq s x hx_o)
        rw [hq_eq]; exact Raw.hSheet_core_eq s uφ hφ_le
      hHits_in_balls := fun m z v hEq => by
        rw [hDsph_core z] at hEq
        obtain ⟨s, u, hu_lt, hq_eq⟩ := Raw.hSheet_hits_only m _ v hEq
        have hz_b := (Punc.hCap_mem_iff s z u (congrArg Subtype.val hq_eq)).mp hu_lt
        cases s
        · exact Or.inr hz_b
        · exact Or.inl hz_b
      hSheet_clear_obs := fun s => by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ (((hW | hCol) | hBdy) | hNS)
        · have hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (Raw.o_s s) u = Raw.S_fin.core (swarmContractionCapParam s u) := by
            rw [Raw.hSheet_core_eq s u hu]; exact ((sep.M_B1 k).disc.extMap_eq (u, Raw.o_s s)).symm
          rw [hEq] at hW; exact Set.disjoint_left.mp Raw.S_fin.disjoint_K (Raw.S_fin.range_core_subset ⟨_, rfl⟩) hW
        · have hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (Raw.o_s s) u = Raw.S_fin.core (swarmContractionCapParam s u) := by
            rw [Raw.hSheet_core_eq s u hu]; exact ((sep.M_B1 k).disc.extMap_eq (u, Raw.o_s s)).symm
          rw [hEq] at hCol; rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
          exact Set.disjoint_left.mp (Raw.hFraming_disj_collar l) (Raw.S_fin.range_core_subset ⟨_, rfl⟩)
            (Set.image_subset_range _ _ hl)
        · have hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (Raw.o_s s) u = Raw.S_fin.core (swarmContractionCapParam s u) := by
            rw [Raw.hSheet_core_eq s u hu]; exact ((sep.M_B1 k).disc.extMap_eq (u, Raw.o_s s)).symm
          rw [hEq] at hBdy; rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
          exact Set.disjoint_left.mp (Raw.hCore_clear_capBdy m) ⟨_, rfl⟩ hm
        · have hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc (Raw.o_s s) u = Raw.S_fin.core (swarmContractionCapParam s u) := by
            rw [Raw.hSheet_core_eq s u hu]; exact ((sep.M_B1 k).disc.extMap_eq (u, Raw.o_s s)).symm
          rw [hEq] at hNS; rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
          exact Set.disjoint_left.mp (Raw.hCore_clear_neckSlab m) ⟨_, rfl⟩ hm }
  obtain ⟨hHit_inner, hHit_transv, hPair⟩ :=
    s31s_twoBall_pairing_transport η_fill Qv hLift S1 sep k Raw.Th D_sph TB
  -- Step 8: Assemble `S31CSub25PuncturedDualSphereV2`!
  refine ⟨{
    x_hit := Raw.x_hit
    hx_inner := Raw.hx_inner
    hx_ret := Raw.hx_ret
    Φ_str := Raw.Φ_str
    hΦ_snd := Raw.hΦ_snd
    r_str_box := Raw.r_str_box
    hr_str_pos := Raw.hr_str_pos
    hΦ_fix_out := Raw.hΦ_fix_out
    hBox_ret := Raw.hBox_ret
    ρ_punc := s_w
    ε_punc := Raw.ε_punc
    hρ_pos := hsw_pos
    hρ_lt_box := hsw_box
    hε_pos := Raw.hε_pos
    hε_lt := Raw.hε_lt
    hFstr_open_dom := ⟨Raw.U_ret, Raw.hUret_open, Raw.hUret_sub, Raw.hFstr_cd, Raw.hFstr_bij, Raw.hFstr_inj⟩
    b_punc := b_punc
    hb_punc_eq := fun _ => rfl
    D_sph := D_sph
    hOpen_disj_innerShell := hOpen_disj_innerShell
    hFin := by
      let f_dp : ClosedD2 × ClosedD2 → SphereS2 × SphereS2 := fun p =>
        (⟨Punc.σ p.1.1, mem_sphere_zero_iff_norm.mpr (Punc.hσ_sphere p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, Punc.hδσ_pos]))⟩,
         ⟨Punc.σ p.2.1, mem_sphere_zero_iff_norm.mpr (Punc.hσ_sphere p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2, Punc.hδσ_pos]))⟩)
      have hf_inj : Function.Injective f_dp := fun p q hEq => by
        have h1 := Punc.hσ_inj (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p.1.2, Punc.hδσ_pos]))
          (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp q.1.2, Punc.hδσ_pos]))
          (congrArg (fun x : SphereS2 × SphereS2 => x.1.1) hEq)
        have h2 := Punc.hσ_inj (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p.2.2, Punc.hδσ_pos]))
          (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp q.2.2, Punc.hδσ_pos]))
          (congrArg (fun x : SphereS2 × SphereS2 => x.2.1) hEq)
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      refine (Raw.hFinDP.preimage hf_inj.injOn).subset fun p hp => ?_
      refine ⟨fun h => hp.1 (Subtype.ext (Punc.hσ_inj
        (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p.1.2, Punc.hδσ_pos]))
        (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp p.2.2, Punc.hδσ_pos]))
        (congrArg Subtype.val h))), ?_⟩
      have h1 := hDsph_core p.1; have h2 := hDsph_core p.2
      exact h1.symm.trans (hp.2.trans h2)
    hFraming_sub := by
      rintro _ ⟨p, rfl⟩
      change E₁ (preE (handleToEuc4 p)) ∈ _
      rw [hpreE_on_handle p]
      by_cases hlt : ‖(p.1 : Euc 2)‖ < 1 - 8 * δ / 12
      · have hE_eq : E₁ (euc2ProdToEuc4 (p.1.1, s_w • p.2.1)) =
            Raw.S_fin.extMap (Punc.σ p.1.1, A_inv (v_safe p.1.1) (s_w • p.2.1)) := by
          dsimp only [E₁, E_A]; rw [childBWire_fst_euc2Prod, ite_eq_left_iff.mpr fun h => absurd hlt h,
            childBWire_fst_euc2Prod, childBWire_snd_euc2Prod]
        rw [hE_eq]
        have hwn : ‖A_inv (v_safe p.1.1) (s_w • p.2.1)‖ ≤ 1 := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg hsw_pos.le]
          have h1 : ‖A_inv (v_safe p.1.1) p.2.1‖ ≤ M_A := by
            calc ‖A_inv (v_safe p.1.1) p.2.1‖
                ≤ ‖A_inv (v_safe p.1.1)‖ * ‖(p.2 : Euc 2)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ M_A * 1 := mul_le_mul ((hu_max p.1.2).trans (le_max_right _ _))
                  (mem_closedBall_zero_iff.mp p.2.2) (norm_nonneg _) hMA_pos.le
              _ = M_A := mul_one _
          exact (mul_le_mul_of_nonneg_left h1 hsw_pos.le).trans hsw_MA
        let q : SphereS2 := ⟨Punc.σ p.1.1, mem_sphere_zero_iff_norm.mpr
          (Punc.hσ_sphere p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2, Punc.hδσ_pos]))⟩
        let w' : ClosedD2 := ⟨A_inv (v_safe p.1.1) (s_w • p.2.1), mem_closedBall_zero_iff.mpr hwn⟩
        rw [Raw.S_fin.extMap_eq q w']
        exact Raw.hFraming_sub ⟨(q, w'), rfl⟩
      · push Not at hlt
        have hin_open : E₁ (euc2ProdToEuc4 (p.1.1, s_w • p.2.1)) ∈ (Qv.Q.cornerChart k).chart.imgOpenBall := by
          by_contra hnot
          exact hscbB_ok s_w hsw_pos.le hsw_cbB p.1.1 ⟨by linarith, mem_closedBall_zero_iff.mp p.1.2⟩
            p.2.1 (mem_closedBall_zero_iff.mp p.2.2) hnot
        exact Or.inl ((Qv.Q.cornerChart k).chart.imgOpenBall_subset_imgBall hin_open)
    hFraming_disj_stage1 := fun l => by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hl
      change E₁ (preE (handleToEuc4 p)) ∈ _ at hl
      rw [hpreE_on_handle p] at hl
      by_cases hlk : l = k
      · subst hlk
        rw [S1.stage1_thickening_eq l] at hl
        rcases hl with hret | htor
        · exact hsobs_ok s_w hsw_pos.le hsw_obs p.1.1 p.1.2 p.2.1 (mem_closedBall_zero_iff.mp p.2.2) (Or.inr hret)
        · exact hsobs_ok s_w hsw_pos.le hsw_obs p.1.1 p.1.2 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
            (Or.inl (Or.inl (Or.inl (Or.inr htor))))
      · exact hsobs_ok s_w hsw_pos.le hsw_obs p.1.1 p.1.2 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩))))))
    hFraming_disj_body := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hb
      change E₁ (preE (handleToEuc4 p)) ∈ _ at hb
      rw [hpreE_on_handle p] at hb
      exact hsobs_ok s_w hsw_pos.le hsw_obs p.1.1 p.1.2 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hb))))))
    hFraming_disj_localFill := fun l j hnot => by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hlf
      change E₁ (preE (handleToEuc4 p)) ∈ _ at hlf
      rw [hpreE_on_handle p] at hlf
      exact hsobs_ok s_w hsw_pos.le hsw_obs p.1.1 p.1.2 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
        (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion₂.mpr ⟨j, hnot, hlf⟩⟩))))
    hFraming_disj_collar := fun l => by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hcol
      change E₁ (preE (handleToEuc4 p)) ∈ _ at hcol
      rw [hpreE_on_handle p] at hcol
      exact hsobs_ok s_w hsw_pos.le hsw_obs p.1.1 p.1.2 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hcol⟩)))
    hCore_clear_capBdy := fun m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
      rw [hDsph_core u] at hm
      exact Set.disjoint_left.mp (Raw.hCore_clear_capBdy m) ⟨_, rfl⟩ hm
    hCore_clear_neckSlab := fun m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
      rw [hDsph_core u] at hm
      exact Set.disjoint_left.mp (Raw.hCore_clear_neckSlab m) ⟨_, rfl⟩ hm
    hHit_inner := hHit_inner
    hHit_transv := hHit_transv
    hPair := hPair
    hCollar_inj := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hpre (z : Euc4) (hz : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
          preE z = euc2ProdToEuc4 (euc4FstCLM z, s_w • euc4SndCLM z) ∧
          preE z ∈ Metric.thickening r_inj K_col := by
        have h1 : preE z = euc2ProdToEuc4 (euc4FstCLM z, s_w • euc4SndCLM z) := by
          dsimp only [preE]
          rw [childBWireRadialClamp_eq_self (by linarith [Punc.hδσ_pos]) (by linarith [Punc.hδσ_pos])
              (by linarith [hz.2.1, Punc.hδσ_pos]),
            childBWireRadialClamp_eq_self (by norm_num) (by norm_num) (by linarith [hz.2.2])]
        refine ⟨h1, ?_⟩
        rw [h1, Metric.mem_thickening_iff]
        refine ⟨euc2ProdToEuc4 (euc4FstCLM z, 0), ⟨(euc4FstCLM z, 0), ⟨⟨hz.1, hz.2.1⟩, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖euc2ProdToEuc4 (euc4FstCLM z, s_w • euc4SndCLM z) - euc2ProdToEuc4 (euc4FstCLM z, 0)‖ ^ 2 =
            ‖s_w • euc4SndCLM z‖ ^ 2 := by
          rw [v0_euc4_norm_sq_split]
          have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, s_w • euc4SndCLM z) - euc2ProdToEuc4 (euc4FstCLM z, 0)) = 0 := by
            rw [map_sub, childBWire_fst_euc2Prod, childBWire_fst_euc2Prod, sub_self]
          have hs : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, s_w • euc4SndCLM z) - euc2ProdToEuc4 (euc4FstCLM z, 0)) = s_w • euc4SndCLM z := by
            rw [map_sub, childBWire_snd_euc2Prod, childBWire_snd_euc2Prod, sub_zero]
          rw [hf, hs, norm_zero, zero_pow two_ne_zero, zero_add]
        have hn : ‖euc2ProdToEuc4 (euc4FstCLM z, s_w • euc4SndCLM z) - euc2ProdToEuc4 (euc4FstCLM z, 0)‖ =
            s_w * ‖euc4SndCLM z‖ := by
          have h2 : ‖s_w • euc4SndCLM z‖ = s_w * ‖euc4SndCLM z‖ := by rw [norm_smul, Real.norm_of_nonneg hsw_pos.le]
          rw [h2] at hsq
          nlinarith [norm_nonneg (euc2ProdToEuc4 (euc4FstCLM z, s_w • euc4SndCLM z) - euc2ProdToEuc4 (euc4FstCLM z, 0)),
            norm_nonneg (euc4SndCLM z), hsw_pos]
        rw [hn]; nlinarith [hz.2.2, hsw_rinj, norm_nonneg (euc4SndCLM z)]
      obtain ⟨hp1, hth1⟩ := hpre z₁ hz₁
      obtain ⟨hp2, hth2⟩ := hpre z₂ hz₂
      have hpeq := hInj_col hth1 hth2 hEq
      rw [hp1, hp2] at hpeq
      have hf : euc4FstCLM z₁ = euc4FstCLM z₂ := by simpa [childBWire_fst_euc2Prod] using congrArg euc4FstCLM hpeq
      have hs : euc4SndCLM z₁ = euc4SndCLM z₂ :=
        smul_right_injective (Euc 2) hsw_pos.ne' (by simpa [childBWire_snd_euc2Prod] using congrArg euc4SndCLM hpeq)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
    hCore_half_disj := by
      rw [Set.disjoint_left]; rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      rw [hDsph_core u₁, hDsph_core u₂] at hEq
      have hne : u₁ ≠ u₂ := fun h => by subst h; linarith [hu₁, hu₂]
      have hσ_ne : (⟨Punc.σ u₁.1, mem_sphere_zero_iff_norm.mpr
          (Punc.hσ_sphere u₁.1 (by linarith [mem_closedBall_zero_iff.mp u₁.2, Punc.hδσ_pos]))⟩ : SphereS2) ≠
          ⟨Punc.σ u₂.1, mem_sphere_zero_iff_norm.mpr
          (Punc.hσ_sphere u₂.1 (by linarith [mem_closedBall_zero_iff.mp u₂.2, Punc.hδσ_pos]))⟩ := fun h =>
        hne (Subtype.ext (Punc.hσ_inj (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp u₁.2, Punc.hδσ_pos]))
          (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp u₂.2, Punc.hδσ_pos])) (congrArg Subtype.val h)))
      obtain ⟨_, ⟨s, v, hv_lt, hq2⟩⟩ := Raw.hDP_in_sheets _ _ hσ_ne hEq.symm
      have hu2_ball := (Punc.hCap_mem_iff s u₂ v (congrArg Subtype.val hq2)).mp hv_lt
      have hu2_half := mem_ball_zero_iff.mp (Punc.hBall_half s (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [Punc.hδ_pos s]) hu2_ball)))
      linarith [hu₂]
    hArr_sub_cball := by
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      let w : Euc 2 := s_w⁻¹ • (u - Raw.x_hit.1)
      have hw1 : ‖w‖ ≤ 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsw_pos.le), inv_mul_le_iff₀ hsw_pos, mul_one]; exact hu
      have hu_eq : u = Raw.x_hit.1 + s_w • w := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hsw_pos.ne', one_smul, add_sub_cancel]
      have hin_open : F_str (euc2ProdToEuc4 (u, v)) ∈ (Qv.Q.cornerChart k).chart.imgOpenBall := by
        rw [hu_eq]; by_contra hnot
        exact hsacb_ok s_w hsw_pos.le hsw_acb w hw1 v (mem_closedBall_zero_iff.mpr hv2) hnot
      exact (Qv.Q.cornerChart k).chart.imgOpenBall_subset_imgBall hin_open
    hArr_disj_obs := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩, rfl⟩ hObs
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      let w : Euc 2 := s_w⁻¹ • (u - Raw.x_hit.1)
      have hw1 : ‖w‖ ≤ 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsw_pos.le), inv_mul_le_iff₀ hsw_pos, mul_one]; exact hu
      have hu_eq : u = Raw.x_hit.1 + s_w • w := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hsw_pos.ne', one_smul, add_sub_cancel]
      have hu_A : u ∈ A_ret := hBox_sub_A (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
      rcases hObs with ((((hW | hB) | hT) | hCol) | hGr) | hDual
      · exact hsaobs_ok s_w hsw_pos.le hsw_aobs w hw1 v (mem_closedBall_zero_iff.mpr hv2)
          (hu_eq ▸ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hW))))))
      · exact hsaobs_ok s_w hsw_pos.le hsw_aobs w hw1 v (mem_closedBall_zero_iff.mpr hv2)
          (hu_eq ▸ Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB))))))
      · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · subst hlk; rw [S1.stage1_thickening_eq l] at hl
          rcases hl with hret | htor
          · rw [← Raw.hRetBase_eq] at hret
            rcases hret with ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hEq⟩
            have hz1 := Raw.hUret_sub ⟨(u, v), ⟨hu_A, mem_closedBall_zero_iff.mpr (by linarith [Raw.hε_pos])⟩, rfl⟩
            have hz2 := Raw.hUret_sub ⟨(u', v'), ⟨hu', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv', Raw.hε_pos])⟩, rfl⟩
            have hzeq := Raw.hFstr_inj hz1 hz2 hEq.symm
            have hveq : v = v' := by simpa [childBWire_snd_euc2Prod] using congrArg euc4SndCLM hzeq
            rw [hveq] at hv1; linarith [mem_closedBall_zero_iff.mp hv']
          · exact hsaobs_ok s_w hsw_pos.le hsw_aobs w hw1 v (mem_closedBall_zero_iff.mpr hv2)
              (hu_eq ▸ Or.inl (Or.inl (Or.inl (Or.inr htor))))
        · exact hsaobs_ok s_w hsw_pos.le hsw_aobs w hw1 v (mem_closedBall_zero_iff.mpr hv2)
            (hu_eq ▸ Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩))))))
      · exact hsaobs_ok s_w hsw_pos.le hsw_aobs w hw1 v (mem_closedBall_zero_iff.mpr hv2)
          (hu_eq ▸ Or.inl (Or.inr hCol))
      · exact hsaobs_ok s_w hsw_pos.le hsw_aobs w hw1 v (mem_closedBall_zero_iff.mpr hv2)
          (hu_eq ▸ Or.inl (Or.inl (Or.inr (hGrope_sub_loc hGr))))
      · exact hsaobs_ok s_w hsw_pos.le hsw_aobs w hw1 v (mem_closedBall_zero_iff.mpr hv2)
          (hu_eq ▸ Or.inr hDual)
    hNeck_avoid_x_hit := fun v hv hns => by
      have hv_le : ‖v‖ ≤ 1 + 2 * Raw.ε_punc := by linarith [Raw.hε_pos]
      have hv_lt : ‖v‖ < 1 + (5 / 2) * Raw.ε_punc := by linarith [Raw.hε_pos]
      let q : SphereS2 := ⟨Raw.γ_punc v, mem_sphere_zero_iff_norm.mpr (Raw.hγ_sphere v hv_lt)⟩
      rw [← Raw.hγ_core_eq v hv_le] at hns
      exact Set.disjoint_left.mp (Raw.hCore_clear_neckSlab k) ⟨q, rfl⟩ hns }⟩

end ChildBWirePunctureCapAssembly

#print axioms childBWire_sphere_immersion_framed_reg
#print axioms childBWire_normal_deriv_matrix_family
#print axioms childBWire_puncturedDualSphereV2_of_raw

end Poincare4DModern.Core
