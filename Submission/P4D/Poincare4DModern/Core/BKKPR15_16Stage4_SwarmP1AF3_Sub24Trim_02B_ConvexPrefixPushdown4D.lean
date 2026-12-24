import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02A_ConvexPrefixTorusCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_11_PostGuardNeckSweep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 02B: Convex-Guarded Single-Torus Prefix Push-Down
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02B_ConvexPrefixPushdown4D`)

Provides the single-torus prefix push-down engine for Pass 2B without ANY `hParRet`, `ownProbe`,
or graph-shear `Φ` requirement:
1. `sub24TrimHiNeckModel`: compact high-energy region `{(θ, φ, v) | (9/32)^2 ≤ ‖θ - e₀‖² + ‖φ - e₀‖²}`
   inside `modelPuncturedTorus4D`.
2. `sub24Trim_convex_prefix_parTor_pushdown`: clears an entire Stage-1 punctured torus
   `(S1.t l).torusMap j '' modelPuncturedTorus4D` from `fw` inside `< (2 / 5) * R` preserving
   `K_ext ∪ S1.B.swarmRetainedBase S1.ρ l` whenever all contacts of `fw` with `(S1.t l).torusMap j`
   have angular energy `< β ≤ (5 / 16)^2`, the prefix `Q ≤ β` avoids `K_ext`, and `K_ext` admits a
   `Sub24TrimConvexBaseGuard` at corner `l`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Compact High-Energy Torus Model `Q ≥ (9 / 32)^2` -/

section HiNeckModel

/-- Compact high-energy model region of `modelPuncturedTorus4D`:
`{torusThickMap θ φ v | (9 / 32)^2 ≤ ‖θ - e₀‖² + ‖φ - e₀‖², ‖v‖ ≤ 1}`. -/
def sub24TrimHiNeckModel : Set Euc4 :=
  (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
    ({q : BoundaryS1 × BoundaryS1 |
      (9 / 32 : ℝ) ^ 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      Metric.closedBall (0 : Euc 2) 1)

lemma isCompact_sub24TrimHiNeckModel : IsCompact sub24TrimHiNeckModel := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hQ_c : Continuous (fun q : BoundaryS1 × BoundaryS1 =>
      ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2) :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hmkT_c : Continuous (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2) :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  exact ((isClosed_le continuous_const hQ_c).isCompact.prod (isCompact_closedBall _ _)).image hmkT_c

lemma sub24TrimHiNeckModel_subset_modelPuncturedTorus4D :
    sub24TrimHiNeckModel ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
  refine ⟨(q, ⟨v, hv⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
  have hq' : (9 / 32 : ℝ) ^ 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 := hq
  linarith

lemma sub24Trim_mem_hiNeckModel_of_ge {θ φ : BoundaryS1} {v : ClosedD2}
    (hge : (9 / 32 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2) :
    torusThickMap θ.1 φ.1 v.1 ∈ sub24TrimHiNeckModel :=
  ⟨((θ, φ), v.1), ⟨hge, v.2⟩, rfl⟩

end HiNeckModel

/-! ## Section 2: Convex-Guarded Single-Torus Prefix Push-Down (`ZERO hParRet`) -/

section ConvexPrefixPushdown

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Trim_parabLensBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := by
  intro p ⟨hp0, hor⟩
  have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
  refine ⟨hp0, ?_, ?_⟩ <;> (rcases hor with h | h <;> linarith)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub24Trim_exists_pos_dist_compact_closed {C K' : Set M}
    (hC : IsCompact C) (hK : IsClosed K') (hdisj : Disjoint C K') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ y ∈ K', δ ≤ dist x y := by
  obtain ⟨δ, hδ0, hsub⟩ := hC.exists_thickening_subset_open hK.isOpen_compl
    (fun x hx hxk => Set.disjoint_left.mp hdisj hx hxk)
  refine ⟨δ, hδ0, fun x hx y hy => ?_⟩
  by_contra hlt; push Not at hlt
  exact hsub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩) hy

set_option maxHeartbeats 2400000 in
/-- **Convex-Guarded Single-Torus Prefix Push-Down (`sub24Trim_convex_prefix_parTor_pushdown`)**:
Clears `(S1.t l).torusMap j '' modelPuncturedTorus4D` from `fw` inside `< (2 / 5) * R` while
preserving `K_ext ∪ S1.B.swarmRetainedBase S1.ρ l`, using `Sub24TrimConvexBaseGuard` (ZERO
`hParRet`, ZERO `ownProbe`, ZERO graph shear `Φ`!). -/
theorem sub24Trim_convex_prefix_parTor_pushdown
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hPar : S1.isParTorus l j)
    (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    {β : ℝ} (hβmin : (1 / 16 : ℝ) < β) (hβ : β ≤ (5 / 16 : ℝ) ^ 2)
    (p₀ : M)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hSph_shell : Set.range sph_l.sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    {K_ext : Set M} (hK_ext_cl : IsClosed K_ext)
    (hKext_sub_obs : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv))
    (G_base : Sub24TrimConvexBaseGuard Qv hLift S1 l (Set.range sph_l.sphere.core) sph_l.x_hit.1 K_ext)
    (hPrefix_ext : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ β →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_ext)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    {fw : Euc 2 → M}
    (hfw_c : ContinuousOn fw parabLens2D)
    (hfw_b' : ∀ p ∈ parabLensBdry2D, fw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hfw_d0 : Disjoint (fw '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l))
    (hfw_s : fw '' parabLens2D ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hContacts : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ, φ) ∈ torusPunctured2D →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ fw '' parabLens2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < β) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪
        (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆
        {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  classical
  let U_shell : Set M :=
    {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)}
  have hUshell_open : IsOpen U_shell :=
    isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hcL : (2 : ℝ) * (2 / 5) + (2 / 5) * (1 / 12) ≤ 1 := by norm_num
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let K_pref := K_ext ∪ S1.B.swarmRetainedBase S1.ρ l
  have hKpref_cl : IsClosed K_pref :=
    hK_ext_cl.union (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hTor_sub_S1 : ∀ j' : Fin (S1.C l).g,
      (S1.t l).torusMap j' '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := fun j' => by
    rw [S1.stage1_thickening_eq l]
    exact (Set.subset_iUnion (fun i => (S1.t l).torusMap i '' modelPuncturedTorus4D) j').trans Set.subset_union_right
  have hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S1.T l).stage.toThickened.thickening :=
    hΦ_disj.mono_right (fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩)))
  have hPhi_disj_Kn : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_pref :=
    (hΦ_disj.mono_right hKext_sub_obs).union_right (hΦ_disj_S1.mono_right hRet_sub_S1)
  have hBdry_col : ∀ p ∈ parabLensBdry2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D := fun p hp =>
    Metric.self_subset_thickening hρc0 parabLensBdry4D (by
      rcases hp.2 with hlo | hhi
      · exact ⟨rfl, rfl, hp.1, Or.inl hlo⟩
      · exact ⟨rfl, rfl, hp.1, Or.inr hhi⟩)
  have hTor_cl : IsClosed (G '' modelPuncturedTorus4D) :=
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hG_strictQ_disj : ∀ θ φ : BoundaryS1,
      (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < β →
      ∀ v : ClosedD2, G (torusThickMap θ.1 φ.1 v.1) ∉ K_pref := fun θ φ hQ hU v hmem => by
    rcases hmem with hA | hR
    · exact hPrefix_ext θ φ v hQ.le hU.le hA
    · exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 l j hQ v hR
  have hKpref_in_ext_S1 : K_pref ∪ G '' modelPuncturedTorus4D ⊆
      K_ext ∪ (S1.T l).stage.toThickened.thickening := by
    rintro y ((hK | hR) | hT)
    · exact Or.inl hK
    · exact Or.inr (hRet_sub_S1 hR)
    · exact Or.inr (hTor_sub_S1 j hT)
  -- Helper: lift small-radius torus cap at `(θ, φ)` to target `ε > 0`:
  have hLiftTor : ∀ (θ φ : BoundaryS1) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (θ, φ) ∈ torusPunctured2D →
      (∀ s : ℝ, 1 ≤ s → s ≤ 1 + ε → ∀ w : BoundaryS1, torusThickMap θ.1 φ.1 (s • w.1) ∈ UG) →
      Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) →
      (∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
        G (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_pref ∧
        G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ U_shell) →
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₀ →
        ∃ D : C(ClosedD2, M),
          (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε') • w.1))) ∧
          Disjoint (Set.range D) (K_pref ∪ G '' modelPuncturedTorus4D) ∧
          Set.range D ⊆ U_shell) →
      ∃ D : C(ClosedD2, M),
        (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε) • w.1))) ∧
        Disjoint (Set.range D) (K_pref ∪ G '' modelPuncturedTorus4D) ∧
        Set.range D ⊆ U_shell := fun θ φ ε hε0 hε1 hq hdom hinj hcol ⟨ε₀, hε₀0, hD⟩ => by
    let ε₁ := min ε₀ ε
    have hε₁0 : 0 < ε₁ := lt_min hε₀0 hε0
    have hε₁_le : ε₁ ≤ ε := min_le_right _ _
    obtain ⟨D₁, hD1_b, hD1_d, hD1_s⟩ := hD ε₁ hε₁0 (min_le_left _ _)
    let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε) + (t : ℝ) * (1 + ε₁)
    have hrad_c : Continuous rad :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε := fun t => by
      dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
    let H_rad : C(unitInterval × BoundaryS1, M) :=
      ⟨fun p => G (torusThickMap θ.1 φ.1 (rad p.1 • p.2.1)),
        ((S1.t l).htor_cd j).continuousOn.comp_continuous
          (s32c_torusThickMap_continuous.comp
            ((continuous_const (y := (θ.1, φ.1))).prodMk
              ((hrad_c.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))))
          fun p => hdom (rad p.1) (hrad_b p.1).1.le (hrad_b p.1).2 p.2⟩
    let γ_b : C(BoundaryS1, M) := ⟨fun w => G (torusThickMap θ.1 φ.1 ((1 + ε) • w.1)),
      (H_rad.continuous.comp (continuous_const.prodMk continuous_id)).congr fun w => by
        change G (torusThickMap θ.1 φ.1 (rad 0 • w.1)) = _; simp [rad]⟩
    obtain ⟨D, hDb, hDsub⟩ := swarm_glue_disc_and_boundary_homotopy D₁ γ_b H_rad
      (fun w => by change G (torusThickMap θ.1 φ.1 (rad 0 • w.1)) = _; simp [rad]; rfl)
      (fun w => by change G (torusThickMap θ.1 φ.1 (rad 1 • w.1)) = _; rw [hD1_b]; simp [rad])
    refine ⟨D, hDb, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro y ⟨w0, rfl⟩ hbad
      rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
      · exact Set.disjoint_left.mp hD1_d ⟨w1, hw1⟩ hbad
      · rw [← htw] at hbad
        rcases hbad with hkp | ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hE2⟩
        · exact (hcol (rad t) (hrad_b t).1 (hrad_b t).2 w).1 hkp
        · have hns : ‖rad t • w.1‖ = rad t := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [(hrad_b t).1]),
              norm_eq_one_of_boundaryS1 w, mul_one]
          have hv2 : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
          have hze := hinj
            ⟨((θ, φ), rad t • w.1), ⟨hq, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith [(hrad_b t).2])⟩, rfl⟩
            ⟨((θ₂, φ₂), v₂.1), ⟨hq₂, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩ hE2.symm
          have hU1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := rad t • w.1)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans
                  (show ‖rad t • w.1‖ ≤ 1 + 2 * ε by rw [hns]; linarith [(hrad_b t).2])); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans
                  (show ‖rad t • w.1‖ ≤ 1 + 2 * ε by rw [hns]; linarith [(hrad_b t).2])); linarith)).2.1
          have hU2 := (r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂) (v := v₂.1)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans hv2); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans hv2); linarith)).2.1
          have hveq : rad t • w.1 = v₂.1 := by
            have := congrArg r2bTorusUnpackV hze; rwa [hU1, hU2] at this
          linarith [(hrad_b t).1, hns ▸ hveq ▸ hv2]
    · rintro _ ⟨w0, rfl⟩
      rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
      · exact hD1_s ⟨w1, hw1⟩
      · rw [← htw]; exact (hcol (rad t) (hrad_b t).1 (hrad_b t).2 w).2
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have hTrimEps : ∀ (η_Q : ℝ) (hηQ0 : 0 < η_Q) (K_bad : Set M) (hKb_cl : IsClosed K_bad),
      (∀ θ φ : BoundaryS1, 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
        ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ β - η_Q / 2 →
        ∀ v : ClosedD2, G (torusThickMap θ.1 φ.1 v.1) ∉ K_bad) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
        mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG ∧
        Set.InjOn G (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ∧
        Disjoint (G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
            1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ∧
            ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ β - η_Q / 2} ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_bad ∧
        G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
            1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ∧
            ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ β - η_Q / 2} ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell := by
    intro η_Q hηQ0 K_bad hKb_cl hKb_disj
    obtain ⟨ε₁, hε₁0, hε₁_le, hcol1⟩ :=
      v0_torus_collar_clear_open Qv hLift S1 l j hUshell_open (fun y hy => hS1_shell (hTor_sub_S1 j hy))
    let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
      {q | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ∧
            ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ β - η_Q / 2}
    have hQtr_cpt : IsCompact Q_tr := ((isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).inter
      (isClosed_le ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)) continuous_const)).isCompact
    let K_tr : Set Euc4 := mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKtr_cpt : IsCompact K_tr := (hQtr_cpt.prod (isCompact_closedBall _ 1)).image hmkT_c
    let U_kb : Set Euc4 := UG ∩ G ⁻¹' K_badᶜ
    have hUkb_open : IsOpen U_kb := ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage
      ((S1.t l).htor_open j) hKb_cl.isOpen_compl
    obtain ⟨r_kb, hrkb0, hrkb_sub⟩ := hKtr_cpt.exists_thickening_subset_open hUkb_open (by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
      exact ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [hq.1], Set.mem_univ _⟩, rfl⟩,
        hKb_disj θ φ hq ⟨v, hv⟩⟩)
    let ε := min ε₁ (r_kb / 4)
    have hε0 : 0 < ε := lt_min hε₁0 (by positivity)
    obtain ⟨hd, hi, hs⟩ := hcol1 ε hε0 (min_le_left _ _)
    refine ⟨ε, hε0, (min_le_left _ _).trans hε₁_le, hd, hi, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩ hkb
      have hv2 : ‖v‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv
      let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
      have hv₀_le : ‖v₀‖ ≤ 1 := by
        dsimp only [v₀]; split_ifs with h1
        · exact h1
        · push Not at h1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hdv : ‖v - v₀‖ ≤ 2 * ε := by
        dsimp only [v₀]; split_ifs with h1
        · rw [sub_self, norm_zero]; positivity
        · push Not at h1
          rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
            sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
      have hdz : dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) < r_kb := by
        have hsq := s24c_euc2Prod_dist_le
          ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1)
          ((1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) 0 0
        have hz0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
          ext i; fin_cases i <;> rfl
        rw [hz0, dist_zero_right, dist_zero_right, dist_zero_right] at hsq
        have h0 : ‖(1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1‖ ≤
            (1 / 4 : ℝ) * ‖v - v₀‖ := by
          rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 θ, mul_one,
            show 1 + (1 / 4 : ℝ) * v 0 - (1 + (1 / 4 : ℝ) * v₀ 0) = (1 / 4 : ℝ) * (v - v₀) 0 by simp; ring,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 0) (by norm_num)
        have h1 : ‖(1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1‖ ≤
            (1 / 4 : ℝ) * ‖v - v₀‖ := by
          rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 φ, mul_one,
            show 1 + (1 / 4 : ℝ) * v 1 - (1 + (1 / 4 : ℝ) * v₀ 1) = (1 / 4 : ℝ) * (v - v₀) 1 by simp; ring,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 1) (by norm_num)
        have hsub_eq : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
            euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1,
              (1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) := by
          ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4]
        rw [dist_eq_norm, hsub_eq]
        linarith [min_le_right ε₁ (r_kb / 4)]
      exact (hrkb_sub (Metric.mem_thickening_iff.mpr
        ⟨_, ⟨((θ, φ), v₀), ⟨hq, mem_closedBall_zero_iff.mpr hv₀_le⟩, rfl⟩, hdz⟩)).2 hkb
    · refine Set.Subset.trans (Set.image_mono (Set.image_mono (Set.prod_mono ?_ subset_rfl))) hs
      intro q hq; show (1 / 16 : ℝ) ≤ _; linarith [hq.1]
  obtain ⟨δ, hδ, hmargin⟩ := cdx24P2_prefix_contact_margins S1 l j
    (isCompact_parabLens2D.image_of_continuousOn hfw_c).isClosed
    (hfw_d0.mono_right Set.subset_union_right) hContacts
  let η_Q := min δ (min (1 / 1000) ((β - 1 / 16) / 4))
  have hηQ0 : 0 < η_Q := lt_min hδ (lt_min (by norm_num) (by linarith))
  have hηQ_le : η_Q ≤ δ := min_le_left _ _
  have hηQ_width : η_Q ≤ (β - 1 / 16) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hBdry_cl : IsClosed (fw '' parabLensBdry2D) :=
    (swarmW04G_isCompact_parabLensBdry2D.image_of_continuousOn
      (hfw_c.mono sub24Trim_parabLensBdry2D_sub)).isClosed
  obtain ⟨ε, hε0, hε_le, hd, hi, hNt_avoid, hNt_sh⟩ := hTrimEps η_Q hηQ0
    (K_pref ∪ fw '' parabLensBdry2D) (hKpref_cl.union hBdry_cl)
    (fun θ φ hQ v hbad => hbad.elim (hG_strictQ_disj θ φ (by linarith [hQ.1]) (by linarith [hQ.2]) v)
      (fun ⟨p, hpB, hfp⟩ => Set.disjoint_left.mp hΦ_disj_S1
        ⟨_, hBdry_col p hpB, (hfw_b' p hpB).symm.trans hfp⟩
        (hTor_sub_S1 j ⟨_, ⟨((θ, φ), v),
          ⟨by show (1 / 16 : ℝ) ≤ _; linarith [hQ.1], Set.mem_univ _⟩, rfl⟩, rfl⟩)))
  let Q_end : Set (BoundaryS1 × BoundaryS1) :=
    {q ∈ torusPunctured2D | ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q ∨
      β - 2 * η_Q ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
  let K_end := G '' (mkT '' (Q_end ×ˢ Metric.closedBall (0 : Euc 2) 1))
  have hQ_c : Continuous (fun q : BoundaryS1 × BoundaryS1 =>
      ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2) :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hQ_end_cpt : IsCompact Q_end :=
    v0_isCompact_torusPunctured2D.inter_right
      ((isClosed_le hQ_c continuous_const).union (isClosed_le continuous_const hQ_c))
  have hK_end_cl : IsClosed K_end :=
    (((hQ_end_cpt.prod (isCompact_closedBall _ 1)).image hmkT_c).image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono (by
        rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
        exact hd ⟨(q, v), ⟨hq.1, mem_closedBall_zero_iff.mpr
          (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩))).isClosed
  have hfw_disj_end : Disjoint (fw '' parabLens2D) K_end := by
    rw [Set.disjoint_left]
    rintro y hy ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, he⟩
    have hx : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ fw '' parabLens2D := by
      change G (mkT ((θ, φ), v)) ∈ _; rw [he]; exact hy
    have hh := hmargin θ φ ⟨v, hv⟩ hq.1 hx
    rcases hq.2 with h | h <;> linarith [hh.1, hh.2]
  obtain ⟨δ_C0, hδC0, hδ_both⟩ := sub24Trim_exists_pos_dist_compact_closed
    (isCompact_parabLens2D.image_of_continuousOn hfw_c) hK_end_cl hfw_disj_end
  obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ := r2b_torus_local_transv_cover
    ((S1.t l).htor_open j) ((S1.t l).htor_cd j) v0_isCompact_torusPunctured2D
    (fun q hq => hd ⟨(q, 0), ⟨hq, mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩)
  obtain ⟨W_sm, τ, hW_sh, _, _, _, _, hW_surf, _, _, hW_band, hW_out, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
      (c := 2 / 5) (L := 1 / 12) (by norm_num) (by norm_num) hcL (s24c_r1SlabClear_lipschitz η_fill)
      hKpref_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hPhi_disj_Kn hΦ_shell
      hfw_c hfw_b' hfw_d0 (fun p hp => hfw_s ⟨p, hp, rfl⟩) hδC0 hTor_cl
      (fun p _ hth hQ => Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hth, rfl⟩ (hTor_sub_S1 j hQ))
      hsurf_sm Set.finite_empty (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨hUf_open, hLens_Uf, hf_sm_cd⟩ := r2b_wCore_contMDiffOn W_sm
  have hW_disj_both : Disjoint (W_sm.wCore '' parabLens2D) K_end := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
    linarith [hW_c0 p hp, hδ_both (fw p) ⟨p, hp, rfl⟩ (W_sm.wCore p) hy, dist_comm (W_sm.wCore p) (fw p)]
  obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := cdx24P2_localized_torus_pushdown
    ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
    (β := β) hηQ0 hε0 (by linarith) hd hi hUf_open hLens_Uf hf_sm_cd
    (by rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
        exact Set.disjoint_left.mp W_sm.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK)
    (by rintro _ ⟨p, hp, rfl⟩; exact hW_sh _ ⟨_, hLens_Uf hp, rfl⟩ : W_sm.wCore '' parabLens2D ⊆ U_shell)
    (hNt_avoid.mono_right Set.subset_union_left) hNt_sh
    (fun p hp θ φ v hQ hEq => by
      have hqm : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith [hηQ_width]
      exact Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
        ⟨_, ⟨((θ, φ), v.1), ⟨⟨hqm, Or.inr (by linarith)⟩, v.2⟩, rfl⟩, hEq.symm⟩)
    (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ hy
        exact Set.disjoint_left.mp hNt_avoid hy
          (Or.inr ⟨p, hpB, (hfw_b' p hpB).trans (r2b_wCore_bdry_eq W_sm hpB).symm⟩))
    (fun p hp θ φ v hq hQlt hEq => Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
      ⟨_, ⟨((θ, φ), v.1), ⟨⟨hq, Or.inl (by linarith)⟩, v.2⟩, rfl⟩, hEq.symm⟩)
    (fun p hp θ φ hq hEq => by
      by_contra hle; push Not at hle
      exact Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
        ⟨_, ⟨((θ, φ), 0), ⟨⟨hq, Or.inl (by linarith)⟩, mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩)
    (fun p hp θ φ hq hEq => by
      have hptau : p ∈ lensInnerMap W_sm.ε '' Metric.closedBall (0 : Euc 2) τ := by
        by_contra hnot
        have hQ : W_sm.wCore p ∈ G '' modelPuncturedTorus4D :=
          ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hEq.symm⟩
        by_cases hball : p ∈ lensInnerMap W_sm.ε '' Metric.ball (0 : Euc 2) (1 - W_sm.ε ^ 2 / 8)
        · exact hW_band p hball hnot hQ
        · have hct := W_sm.core_outer_eq_collarTwist p hp hball
          change W_sm.Ψ_W _ ∈ _ at hQ; rw [hct] at hQ
          exact Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hW_out p hp hball, rfl⟩ (hTor_sub_S1 j hQ)
      exact hsurf_tr W_sm.wCore p (fun b u hu => hW_surf b p hptau u hu) θ φ hq)
    (fun θ φ hQ hUpper => by
      have hqm : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      obtain ⟨q, hlo, hhi, hθ, hφ⟩ := cdx24P2_angular_to_strictChord θ φ hqm (by linarith [hβ])
      have hqβ : ‖q‖ ^ 2 ≤ β := by
        have h0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans (by linarith)
        have h1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans (by linarith)
        rw [← hθ, ← hφ, norm_sq_chordS1_sub_e0 h0, norm_sq_chordS1_sub_e0 h1] at hUpper
        rw [euc2_norm_sq_expand]
        linarith
      obtain ⟨ε₀, hε₀0, hD⟩ := sub24Trim_convex_prefixNeck_meridian Qv hLift S1 l j hPar sph_l
        hK_ext_cl hUshell_open G_base hPrefix_ext hSph_avoid hSph_shell hS1_shell q hlo hhi hqβ
      refine hLiftTor θ φ ε hε0 (by linarith) hqm
        (fun s hs1 hsle w => hd ⟨((θ, φ), s • w.1), ⟨hqm, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
            norm_eq_one_of_boundaryS1 w, mul_one]; linarith⟩, rfl⟩) hi
        (fun s hs1 hsle w => by
          have hns : ‖s • w.1‖ = s := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
          have hmem : G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
              1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ∧
              ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ β - η_Q / 2} ×ˢ
              Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
            ⟨_, ⟨((θ, φ), s • w.1), ⟨⟨by linarith, by linarith⟩,
              mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
          exact ⟨fun hbad => Set.disjoint_left.mp hNt_avoid hmem (Or.inl hbad), hNt_sh hmem⟩)
        ⟨ε₀, hε₀0, fun ε' hε'0 hε'le => by
          obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 hε'le
          exact ⟨D, fun w => by rw [hDb w, hθ, hφ], hDd.mono_right hKpref_in_ext_S1, hDs⟩⟩)
  exact ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (r2b_wCore_bdry_eq W_sm hp), hf'_d, hf'_s⟩

end ConvexPrefixPushdown

#print axioms isCompact_sub24TrimHiNeckModel
#print axioms sub24TrimHiNeckModel_subset_modelPuncturedTorus4D
#print axioms sub24Trim_convex_prefix_parTor_pushdown

end Poincare4DModern.Core
