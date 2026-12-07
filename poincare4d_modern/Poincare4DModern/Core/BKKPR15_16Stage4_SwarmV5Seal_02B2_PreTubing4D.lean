import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_01A_SlipShieldAndEnv4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_02A1_AmbientDiffeo4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_02B1b_GenericOffsets4D

/-!
# Swarm V5 Seal — Module 02B2: Unified Generic Pre-Tubing (`SwarmV5GenericPreTubing`)

Runs `swarmW12_tube_single_meridian_confined` by `ℕ`-induction over ALL
`a = (k, sideB, isSym) : B.S3.S.κ × Bool × Bool`, simultaneously tubing:
- every canonical corner meridian (`isSym = false`) → `M_cap`, and
- every symmetric-contraction slip meridian (`isSym = true`) → `M_sym`,

with every pipe tube `imgBall a` strictly confined inside `U_F (swarmV5TargetDisc B a)` (hence
`Set.range (M_tubed a).framing ⊆ swarmV5Env B U_F a.1`), disjoint from:
- all `outerCollar`, all `WGG.W` cores, all `body ∪ puncture`, all outer raw meridians (`1/2 ≤ ‖p.1‖`),
- all symmetric-model body shields `(B.slipChart m).chart.scaledEmbed '' swarmV5SymBodySet`,
- all other raw meridian cores, all other `Off.g_push` cores, and all earlier tubed meridians!

Consequence:
- Every `M_tubed a ∩ WGG.W l` hit lies strictly in the inner dual-sphere disc `{‖x‖ < (3/16) ρ_s a}`;
- Every `M_tubed a₁ ∩ M_tubed a₂` intersection lies strictly in `{‖x₁‖ < (3/16) ρ_s a₁} × {‖x₂‖ < (3/16) ρ_s a₂}`.
-/

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Filter Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section PreTubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Append finitely many tiny pairwise-disjoint closed Euclidean balls covering a finite point set
`Q ⊆ OpenD2 \ (⋃ r, (E r).disc ∪ {p₁, p₂})` onto an existing pairwise-disjoint `EmbeddedDisc2D` family. -/
lemma swarmV5_append_point_discs {N : ℕ} (E : Fin N → EmbeddedDisc2D)
    (hE_sub : ∀ r, (E r).disc ⊆ OpenD2)
    (hE_pw : Pairwise fun r₁ r₂ => Disjoint (E r₁).disc (E r₂).disc)
    {p₁ p₂ : Euc 2} (hp₁_E : ∀ r, p₁ ∉ (E r).disc) (hp₂_E : ∀ r, p₂ ∉ (E r).disc)
    {Q : Set (Euc 2)} (hQ_fin : Q.Finite) (hQ_open : Q ⊆ OpenD2)
    (hQ_E : ∀ q ∈ Q, ∀ r, q ∉ (E r).disc) (hp₁_Q : p₁ ∉ Q) (hp₂_Q : p₂ ∉ Q) :
    ∃ (M_q : ℕ) (D_obs : Fin (N + M_q) → EmbeddedDisc2D),
      (∀ r, (D_obs r).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint (D_obs r₁).disc (D_obs r₂).disc) ∧
      (∀ r, p₁ ∉ (D_obs r).disc ∧ p₂ ∉ (D_obs r).disc) ∧
      (∀ r : Fin N, (E r).disc ⊆ (D_obs (Fin.castAdd M_q r)).disc) ∧
      (∀ q ∈ Q, ∃ r : Fin (N + M_q), q ∈ (D_obs r).disc) := by
  classical
  let _ : Fintype Q := hQ_fin.fintype
  let M_q := Fintype.card Q
  let eqQ : Fin M_q ≃ Q := (Fintype.equivFin Q).symm
  have hE_cl : IsClosed (⋃ r : Fin N, (E r).disc) :=
    isClosed_iUnion_of_finite fun r =>
      ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
        ((E r).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
  let U_safe : Set (Euc 2) := OpenD2 ∩ (⋃ r : Fin N, (E r).disc)ᶜ ∩ ({p₁, p₂} : Set (Euc 2))ᶜ
  have hUs_open : IsOpen U_safe :=
    (Metric.isOpen_ball.inter hE_cl.isOpen_compl).inter ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hrad_each : ∀ j : Fin M_q, ∃ r > 0, Metric.closedBall (eqQ j).1 r ⊆ U_safe := fun j => by
    have hj_mem : (eqQ j).1 ∈ U_safe := ⟨⟨hQ_open (eqQ j).2, fun h => by
      obtain ⟨r, hr⟩ := mem_iUnion.mp h; exact hQ_E _ (eqQ j).2 r hr⟩,
      fun h => by rcases h with h | h <;> [exact hp₁_Q (h ▸ (eqQ j).2); exact hp₂_Q (h ▸ (eqQ j).2)]⟩
    obtain ⟨r0, hr0, hr0_sub⟩ := Metric.isOpen_iff.mp hUs_open (eqQ j).1 hj_mem
    exact ⟨r0 / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hr0_sub⟩
  choose rad hrad_pos hrad_sub using hrad_each
  let sepFn : Fin M_q × Fin M_q → ℝ := fun p => if p.1 = p.2 then 1 else dist (eqQ p.1).1 (eqQ p.2).1 / 3
  obtain ⟨r_sep, hr_sep_pos, _, hr_sep_le⟩ := swarmV5_finset_fold_min_pos 1 sepFn zero_lt_one fun p => by
    dsimp only [sepFn]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun heq => h (eqQ.injective (Subtype.ext heq))) (by norm_num)
  obtain ⟨r_u, hr_u_pos, hr_u_le_sep, hr_u_le_rad⟩ := swarmV5_finset_fold_min_pos r_sep rad hr_sep_pos hrad_pos
  let ballDisc : Fin M_q → EmbeddedDisc2D := fun j =>
    EmbeddedDisc2D.ofGlobalDiffeoEllipse (Homeomorph.refl (Euc 2)) contDiff_id contDiff_id
      (eqQ j).1 hr_u_pos hr_u_pos
  have hball_eq : ∀ j : Fin M_q, (ballDisc j).disc = Metric.closedBall (eqQ j).1 r_u := fun j => by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(eqQ j).1 + WithLp.toLp 2 ![r_u * u 0, r_u * u 1] - (eqQ j).1‖ ≤ r_u
      rw [add_sub_cancel_left]
      have hvec : (WithLp.toLp 2 ![r_u * u 0, r_u * u 1] : Euc 2) = r_u • u := by ext i; fin_cases i <;> simp
      rw [hvec, norm_smul, Real.norm_of_nonneg hr_u_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]
    · intro hx
      refine ⟨r_u⁻¹ • (x - (eqQ j).1), mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_u_pos.le), inv_mul_eq_div, div_le_one hr_u_pos]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      · change (eqQ j).1 + WithLp.toLp 2 ![r_u * (r_u⁻¹ * (x - (eqQ j).1) 0), r_u * (r_u⁻¹ * (x - (eqQ j).1) 1)] = x
        ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hr_u_pos.ne']
  let D_obs : Fin (N + M_q) → EmbeddedDisc2D := Fin.addCases E ballDisc
  have hball_safe : ∀ j : Fin M_q, (ballDisc j).disc ⊆ U_safe := fun j => by
    rw [hball_eq j]; exact (Metric.closedBall_subset_closedBall (hr_u_le_rad j)).trans (hrad_sub j)
  refine ⟨M_q, D_obs, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [D_obs, Fin.addCases_left]; exact hE_sub i
    · simp only [D_obs, Fin.addCases_right]; exact fun x hx => (hball_safe j hx).1.1
  · intro r₁ r₂ hne
    refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) r₂)
      (fun j₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) r₂) r₁ hne
    · intro h; simp only [D_obs, Fin.addCases_left]; exact hE_pw (fun he => h (by subst he; rfl))
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₂ h2).1.2 (mem_iUnion.mpr ⟨i₁, h1⟩)
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₁ h1).1.2 (mem_iUnion.mpr ⟨i₂, h2⟩)
    · intro h; simp only [D_obs, Fin.addCases_right]; rw [hball_eq j₁, hball_eq j₂]
      have hne' : j₁ ≠ j₂ := fun he => h (by subst he; rfl)
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hd := dist_triangle (eqQ j₁).1 x (eqQ j₂).1; rw [dist_comm (eqQ j₁).1 x] at hd
      have h1 : dist x (eqQ j₁).1 ≤ r_u := Metric.mem_closedBall.mp hx1
      have h2 : dist x (eqQ j₂).1 ≤ r_u := Metric.mem_closedBall.mp hx2
      have h3 : r_u ≤ dist (eqQ j₁).1 (eqQ j₂).1 / 3 := by
        have := hr_u_le_sep.trans (hr_sep_le (j₁, j₂)); simpa [sepFn, hne'] using this
      have hpos : 0 < dist (eqQ j₁).1 (eqQ j₂).1 := dist_pos.mpr fun heq => hne' (eqQ.injective (Subtype.ext heq))
      linarith
  · intro r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [D_obs, Fin.addCases_left]; exact ⟨hp₁_E i, hp₂_E i⟩
    · simp only [D_obs, Fin.addCases_right]
      exact ⟨fun h => (hball_safe j h).2 (Or.inl rfl), fun h => (hball_safe j h).2 (Or.inr rfl)⟩
  · intro r; simp only [D_obs, Fin.addCases_left]; exact subset_rfl
  · intro q hq; refine ⟨Fin.natAdd N (eqQ.symm ⟨q, hq⟩), ?_⟩
    simp only [D_obs, Fin.addCases_right, hball_eq, Equiv.apply_symm_apply]
    exact Metric.mem_closedBall_self hr_u_pos.le

/-- Single-meridian output bundle for `ℕ`-induction over `B.S3.S.κ × Bool × Bool`. -/
private structure SwarmV5SingleTubeOut
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (a : B.S3.S.κ × Bool × Bool)
    (v : ClosedD2) (g_push : CInfFramedSphere M K) (u_g : SphereS2) (ρ_cap' : ℝ) (E_base : Set M) where
  M_raw : CInfFramedDisc (swarmV5RawMerBdy B a)
  M_tubed : CInfFramedDisc (swarmV5RawMerBdy B a)
  g_clear : CInfFramedSphere M K
  ρ_s : ℝ
  imgBall : Set M
  flip_b : Bool
  hρ0 : 0 < ρ_s
  hρlt : ρ_s < ρ_cap'
  hraw_c : M_raw.core = (swarmV5RawMerDisc B a).core
  hgc_fl : ∀ y : SphereS2, g_clear.core y =
    (A.G (swarmV5TargetDisc B a)).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b y)
  hgc_rc : Set.range g_clear.core = Set.range ((A.G (swarmV5TargetDisc B a)).parallelPushoff v)
  hgc_rng : Set.range g_clear.framing ⊆ Set.range g_push.framing
  hprep : PreparedFramedPipeReplacement M_raw M_tubed g_clear
  hbij : SwarmW04EDiscBij M_tubed
  hout : ∀ p : StandardHandle, (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → M_tubed.framing p = (swarmV5RawMerDisc B a).framing p
  hin : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 3 / 16 →
    M_tubed.framing p ∈ (swarmV5RawMerDisc B a).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
      imgBall ∪ Set.range g_clear.framing
  hclear : Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P B.S3.S.F')
  hrng : Set.range M_tubed.framing ⊆ Set.range (swarmV5RawMerDisc B a).framing ∪ imgBall ∪ Set.range g_clear.framing
  himgF : imgBall ⊆ Set.range (B.S3.S.F' (swarmV5TargetDisc B a)).framing
  himgD : Disjoint imgBall E_base
  hco : ∀ x : ClosedD2, (3 / 8 : ℝ) * ρ_s ≤ ‖(x : Euc 2)‖ → M_tubed.core x = (swarmV5RawMerDisc B a).core x
  hct : ∀ x : ClosedD2, 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ → ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    M_tubed.core x ∈ imgBall
  hci : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s) →
    M_tubed.core x = (A.G (swarmV5TargetDisc B a)).parallelPushoff v
      (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ_s ^ 2)) • (x : Euc 2))))
  ht_inj : Set.InjOn M_tubed.core {x : ClosedD2 | 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s}
  hDt : ∀ x₁ x₂ : ClosedD2, 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    (3 / 8 : ℝ) * ρ_s ≤ ‖(x₂ : Euc 2)‖ → M_tubed.core x₁ ≠ M_tubed.core x₂
  hgt : ∀ x₁ x₂ : ClosedD2, 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s) → M_tubed.core x₁ ≠ M_tubed.core x₂

/-- **Unified Pre-Tubing Package (`SwarmV5GenericPreTubing`)** supplying both `M_cap` (`isSym = false`)
and `M_sym` (`isSym = true`) on `B` with complete envelope confinement and inner-disc hit classification. -/
structure SwarmV5GenericPreTubing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (U_F : ι → Set M) where
  WGG : SwarmV5WGGData B
  Off : SwarmV5GenericOffsets B WGG
  M_raw : ∀ a : B.S3.S.κ × Bool × Bool, CInfFramedDisc (swarmV5RawMerBdy B a)
  M_tubed : ∀ a : B.S3.S.κ × Bool × Bool, CInfFramedDisc (swarmV5RawMerBdy B a)
  g_clear : B.S3.S.κ × Bool × Bool → CInfFramedSphere M K
  ρ_s : B.S3.S.κ × Bool × Bool → ℝ
  imgBall : B.S3.S.κ × Bool × Bool → Set M
  flip_b : B.S3.S.κ × Bool × Bool → Bool
  hρ0 : ∀ a, 0 < ρ_s a
  hρlt : ∀ a, ρ_s a < min (1 / 2) (Off.δ_pole (swarmV5TargetDisc B a) / 4)
  hraw_c : ∀ a, (M_raw a).core = (swarmV5RawMerDisc B a).core
  hgc_fl : ∀ a (y : SphereS2), (g_clear a).core y =
    (A.G (swarmV5TargetDisc B a)).parallelPushoff (Off.off a) (swarmW12SphereFlipHomeo (Off.u_g a) (flip_b a) y)
  hgc_rc : ∀ a, Set.range (g_clear a).core = Set.range ((A.G (swarmV5TargetDisc B a)).parallelPushoff (Off.off a))
  hgc_rng : ∀ a, Set.range (g_clear a).framing ⊆ Set.range (Off.g_push a).framing
  hprep : ∀ a, PreparedFramedPipeReplacement (M_raw a) (M_tubed a) (g_clear a)
  hbij : ∀ a, SwarmW04EDiscBij (M_tubed a)
  hout : ∀ a (p : StandardHandle), (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_tubed a).framing p = (swarmV5RawMerDisc B a).framing p
  hin : ∀ a (p : StandardHandle), ‖(p.1 : Euc 2)‖ < 3 / 16 →
    (M_tubed a).framing p ∈ (swarmV5RawMerDisc B a).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
      imgBall a ∪ Set.range (g_clear a).framing
  hclear : ∀ a, Disjoint (Set.range (M_tubed a).framing) (stage3WhitneyObstacle P B.S3.S.F')
  hrng : ∀ a, Set.range (M_tubed a).framing ⊆
    Set.range (swarmV5RawMerDisc B a).framing ∪ imgBall a ∪ Set.range (g_clear a).framing
  hrng_env : ∀ a, Set.range (M_tubed a).framing ⊆ swarmV5Env B U_F a.1
  hcol_clear : ∀ a, Disjoint (Set.range (M_tubed a).framing)
    (⋃ l : B.S3.S.κ, Set.range (B.S3.S.outerCollar l).collarMap)
  himg_disj_symBody : ∀ a, Disjoint (imgBall a)
    (⋃ m : B.S3.S.κ, (B.slipChart m).chart.scaledEmbed '' swarmV5SymBodySet)
  himg_disj_bodyPunc : ∀ a, Disjoint (imgBall a)
    (⋃ l : B.S3.S.κ, (B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (B.S3.pkg.lift l).punctureCap.disc.framing)
  himg_disj_outMer : ∀ a, Disjoint (imgBall a)
    (⋃ lb : B.S3.S.κ × Bool × Bool, (swarmV5RawMerDisc B lb).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  himg_disj_W : ∀ a, Disjoint (imgBall a) (⋃ l : B.S3.S.κ, Set.range (WGG.W l).core)
  hco : ∀ a (x : ClosedD2), (3 / 8 : ℝ) * ρ_s a ≤ ‖(x : Euc 2)‖ →
    (M_tubed a).core x = (swarmV5RawMerDisc B a).core x
  hct : ∀ a (x : ClosedD2), 1 / 2 * ((3 / 8 : ℝ) * ρ_s a) ≤ ‖(x : Euc 2)‖ →
    ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s a → (M_tubed a).core x ∈ imgBall a
  hci : ∀ a (x : ClosedD2), ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s a) →
    (M_tubed a).core x = (A.G (swarmV5TargetDisc B a)).parallelPushoff (Off.off a)
      (swarmW12SphereFlipHomeo (Off.u_g a) (flip_b a)
        (swarmW10StereoAtInv (Off.u_g a) ((16 / (3 * ρ_s a ^ 2)) • (x : Euc 2))))
  hW_hits_inner : ∀ a l (x : ClosedD2), (M_tubed a).core x ∈ Set.range (WGG.W l).core →
    ‖(x : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s a)
  hMM_hits_inner : ∀ a₁ a₂ (x₁ x₂ : ClosedD2), (a₁, x₁) ≠ (a₂, x₂) →
    (M_tubed a₁).core x₁ = (M_tubed a₂).core x₂ →
    ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s a₁) ∧ ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s a₂)

set_option maxHeartbeats 1600000 in
/-- **Unconditional Existence of `SwarmV5GenericPreTubing B U_F`**. -/
theorem swarmV5_exists_genericPreTubing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) {U_F : ι → Set M}
    (hUF_open : ∀ i, IsOpen (U_F i))
    (hUF_sub : ∀ i, Set.range (A.F i).core ⊆ U_F i) :
    Nonempty (SwarmV5GenericPreTubing B U_F) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  obtain ⟨WGG⟩ := swarmV5_exists_WGG B
  obtain ⟨Off⟩ := swarmV5_exists_genericOffsets B WGG
  have : Countable B.S3.S.κ := Off.raw.hκ_cnt
  let S := B.S3.S
  let pkg := B.S3.pkg
  -- Step 1: Closed static obstacles and raw-meridian clearances
  have hCol_cl : IsClosed (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) :=
    S.outerCollar_lf.isClosed_iUnion fun l => (isCompact_range (S.outerCollar l).isEmbedding.continuous).isClosed
  have hW_cl : IsClosed (⋃ l : S.κ, Set.range (WGG.W l).core) :=
    (WGG.lf.subset fun l => (WGG.W l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (WGG.W l).core.continuous).isClosed
  have hBP_cl : IsClosed (⋃ l : S.κ,
      (pkg.lift l).model.toThickened.thickening ∪ Set.range (pkg.lift l).punctureCap.disc.framing) :=
    (pkg.CC.locally_finite.subset fun l => pkg.body_and_puncture_subset_imgBall l).isClosed_iUnion fun l =>
      ((pkg.lift l).model.toThickened.isCompact_thickening.union
        (isCompact_range (pkg.lift l).punctureCap.disc.framing.continuous)).isClosed
  have hSymB_cl : IsClosed (⋃ m : S.κ, (B.slipChart m).chart.scaledEmbed '' swarmV5SymBodySet) := by
    have hlf : LocallyFinite (fun m : S.κ => (B.slipChart m).chart.scaledEmbed '' swarmV5SymBodySet) :=
      B.hslip_lf.subset fun m => by
        rintro _ ⟨z, hz, rfl⟩
        exact (B.slipChart m).chart.scaledEmbed_subset_imgBall (B.slipChart m).scale_four.le
          ⟨z, Metric.closedBall_subset_closedBall (by norm_num) hz.1, rfl⟩
    exact hlf.isClosed_iUnion fun m =>
      (isCompact_swarmV5SymBodySet.image_of_continuousOn
        (((B.slipChart m).chart.scaledEmbed_continuousOn (B.slipChart m).scale_four.le).mono
          (fun z hz => Metric.closedBall_subset_closedBall (by norm_num) hz.1))).isClosed
  have hKbs_fib : ∀ k : S.κ, {a : S.κ × Bool × Bool | a.1 = k}.Finite := fun k =>
    (((Set.finite_singleton (k, false, false)).union (Set.finite_singleton (k, false, true))).union
      ((Set.finite_singleton (k, true, false)).union (Set.finite_singleton (k, true, true)))).subset fun ⟨l, b, s⟩ hl => by
        subst hl; cases b <;> cases s <;> simp
  have hRaw_lf : LocallyFinite (fun a : S.κ × Bool × Bool => Set.range (swarmV5RawMerDisc B a).framing) :=
    (swarmV5_locallyFinite_reindex B.hslip_lf hKbs_fib).subset (swarmV5RawMerDisc_subset_slipImgBall B)
  have hOutMer_cl : IsClosed (⋃ a : S.κ × Bool × Bool,
      (swarmV5RawMerDisc B a).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    (hRaw_lf.subset fun a => Set.image_subset_range _ _).isClosed_iUnion fun a =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (swarmV5RawMerDisc B a).framing.continuous).isClosed
  have hGP_lf : LocallyFinite (fun a : S.κ × Bool × Bool => Set.range (Off.g_push a).core) :=
    (swarmV5_locallyFinite_reindex (A.FG_lf.subset fun _ => Set.subset_union_right) Off.raw.hFib_fin).subset
      fun a => (Off.g_push a).range_core_subset.trans (Off.hgpush_rng a)
  have hRaw_disj_W : ∀ (a : S.κ × Bool × Bool) (l : S.κ),
      Disjoint (Set.range (swarmV5RawMerDisc B a).framing) (Set.range (WGG.W l).core) := by
    rintro ⟨k, b, s⟩ l; rw [Set.disjoint_left]; rintro m ⟨p, rfl⟩ ⟨x, hx⟩
    have hm_slip : (WGG.W l).core x ∈ (B.slipChart k).chart.imgBall :=
      hx.symm ▸ swarmV5RawMerDisc_subset_slipImgBall B (k, b, s) ⟨p, rfl⟩
    have hx' : (S.whitney l).core x = (swarmV5RawMerDisc B (k, b, s)).framing p :=
      (WGG.slip_core_eq l k x (Or.inl hm_slip)).symm.trans hx
    cases s
    · cases b
      · exact Set.disjoint_left.mp (B.hmerA_disj_W k l) ⟨p, rfl⟩ ⟨x, hx'⟩
      · exact Set.disjoint_left.mp (B.hmerB_disj_W k l) ⟨p, rfl⟩ ⟨x, hx'⟩
    · cases b
      · have hz4 : symFlatMeridianA swarmV5SymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num) (swarmV5_symFlatMeridianA_mem_shield p).1
        have hz2 : (symFlatMeridianA swarmV5SymEtaM p) 2 < 0 := by
          have hco : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 p.2)
          have hv : (symFlatMeridianA swarmV5SymEtaM p) 2 = -1 + (1 / 16 : ℝ) * p.2.1 0 := by
            simp [symFlatMeridianA, swarmV5SymEtaM]
          rw [hv]; linarith [(abs_le.mp hco).2]
        exact swarmV5_slipChart_neg_disj_whitney B k l hz4 (Or.inr hz2) ⟨x, hx'⟩
      · have hz4 : symFlatMeridianB swarmV5SymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num) (swarmV5_symFlatMeridianB_mem_shield p).1
        have hz0 : (symFlatMeridianB swarmV5SymEtaM p) 0 < 0 := by
          have hco : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 p.2)
          have hv : (symFlatMeridianB swarmV5SymEtaM p) 0 = -1 + (1 / 16 : ℝ) * p.2.1 0 := by
            simp [symFlatMeridianB, swarmV5SymEtaM]
          rw [hv]; linarith [(abs_le.mp hco).2]
        exact swarmV5_slipChart_neg_disj_whitney B k l hz4 (Or.inl hz0) ⟨x, hx'⟩
  have hRaw_disj_col : ∀ (a : S.κ × Bool × Bool) (l : S.κ),
      Disjoint (Set.range (swarmV5RawMerDisc B a).framing) (Set.range (S.outerCollar l).collarMap) := by
    rintro ⟨k, b, s⟩ l
    cases s
    · cases b
      · exact B.hmerA_disj_col k l
      · exact B.hmerB_disj_col k l
    · exact (B.hslip_symShield_disj_col k l).mono_left fun _ ⟨p, hp⟩ =>
        hp ▸ swarmV5SlipMer_mem_shield b (B.slipChart k).chart (B.slipChart k).scale_four p
  -- Step 2: Base static obstacle `E_base a` + single-step confined tubing against ANY compact `K_prev`
  let E_base : (S.κ × Bool × Bool) → Set M := fun a =>
    (U_F (swarmV5TargetDisc B a))ᶜ ∪
    (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
    (⋃ l : S.κ, Set.range (WGG.W l).core) ∪
    (⋃ l : S.κ, (pkg.lift l).model.toThickened.thickening ∪ Set.range (pkg.lift l).punctureCap.disc.framing) ∪
    (⋃ lb : S.κ × Bool × Bool, (swarmV5RawMerDisc B lb).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (⋃ m : S.κ, (B.slipChart m).chart.scaledEmbed '' swarmV5SymBodySet) ∪
    (⋃ lb : {lb : S.κ × Bool × Bool // lb ≠ a}, Set.range (swarmV5RawMerDisc B lb.1).core) ∪
    (⋃ lb : {lb : S.κ × Bool × Bool // lb ≠ a}, Set.range (Off.g_push lb.1).core)
  let ρ_cap' : (S.κ × Bool × Bool) → ℝ := fun a => min (1 / 2) (Off.δ_pole (swarmV5TargetDisc B a) / 4)
  have hρcap_pos : ∀ a, 0 < ρ_cap' a := fun a => lt_min (by norm_num) (by linarith [Off.hδpole_pos (swarmV5TargetDisc B a)])
  have hρcap_half : ∀ a, ρ_cap' a ≤ 1 / 2 := fun _ => min_le_left _ _
  have hStep : ∀ (a : S.κ × Bool × Bool) (K_prev : Set M),
      IsCompact K_prev → Disjoint K_prev (stage3WhitneyObstacle P S.F') →
      ∃ o : SwarmV5SingleTubeOut B a (Off.off a) (Off.g_push a) (Off.u_g a) (ρ_cap' a) (E_base a),
        Disjoint o.imgBall K_prev := by
    intro a K_prev hKp_cpt hKp_disj
    set i := swarmV5TargetDisc B a
    have hEb_cl : IsClosed (E_base a) :=
      (((((((hUF_open i).isClosed_compl.union hCol_cl).union hW_cl).union hBP_cl).union hOutMer_cl).union hSymB_cl).union
        (((hRaw_lf.subset fun lb => (swarmV5RawMerDisc B lb).range_core_subset).comp_injective
          Subtype.val_injective).isClosed_iUnion fun lb => (isCompact_range (swarmV5RawMerDisc B lb.1).core.continuous).isClosed)).union
        ((hGP_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun lb =>
          (isCompact_range (Off.g_push lb.1).core.continuous).isClosed)
    let Q_other : Set (Euc 2) :=
      ((fun lb => (Off.raw.y_hit lb).1) '' {lb : S.κ × Bool × Bool | swarmV5TargetDisc B lb = i ∧ lb ≠ a}) ∪
      ((fun lb => (Off.x_end lb).1) '' {lb : S.κ × Bool × Bool | swarmV5TargetDisc B lb = i ∧ lb ≠ a})
    have hQ_fin : Q_other.Finite :=
      (((Off.raw.hFib_fin i).subset fun _ h => h.1).image _).union (((Off.raw.hFib_fin i).subset fun _ h => h.1).image _)
    obtain ⟨M_q, D_obs, hDo_sub, hDo_pw, hDo_ends, hDo_ext, hDo_cov⟩ :=
      swarmV5_append_point_discs (Off.raw.E_disc i) (Off.raw.hE_sub i) (Off.raw.hE_pw i)
        (Off.raw.hy_notE a) (Off.hxend_notE a) hQ_fin
        (by rintro _ (⟨lb, _, rfl⟩ | ⟨lb, _, rfl⟩) <;> [exact Off.raw.hy_open lb; exact Off.hxend_open lb])
        (by rintro _ (⟨lb, ⟨hlb, _⟩, rfl⟩ | ⟨lb, ⟨hlb, _⟩, rfl⟩) r_idx
            · revert r_idx; rw [← hlb]; exact Off.raw.hy_notE lb
            · revert r_idx; rw [← hlb]; exact Off.hxend_notE lb)
        (by rintro (⟨lb, ⟨hlb, hne⟩, heq⟩ | ⟨lb, ⟨hlb, _⟩, heq⟩)
            · exact Off.raw.hy_pw lb a hlb hne heq
            · exact Off.hxend_notY lb a hlb heq)
        (by rintro (⟨lb, ⟨hlb, _⟩, heq⟩ | ⟨lb, ⟨hlb, hne⟩, heq⟩)
            · exact Off.hxend_notY a lb hlb.symm heq.symm
            · exact Off.hxend_pw lb a hlb hne heq)
    have hE_disj_F : Disjoint
        (discCoreMap4D (S.F' i) '' (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx, (D_obs r_idx).disc)))
        (E_base a ∪ K_prev) := by
      rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_open, hx_notU⟩, rfl⟩ hmem
      have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall hx_open
      rw [discCoreMap4D_eq_core (S.F' i) ⟨x, hx_cl⟩] at hmem
      have hnotD : ∀ r_idx, x ∉ (D_obs r_idx).disc := fun r_idx h => hx_notU (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))
      rcases hmem with (((((((huf | hcol) | hw) | hbp) | hom) | hsb) | hrm) | hgp) | hkp
      · exact huf (hUF_sub i ⟨⟨x, hx_cl⟩, (B.hF'_core_eq i).symm ▸ rfl⟩)
      · obtain ⟨r0, hr0⟩ := Off.raw.hE_cov i ⟨x, hx_cl⟩ hcol
        exact hnotD (Fin.castAdd M_q r0) (hDo_ext r0 hr0)
      · obtain ⟨l, y, hy⟩ := mem_iUnion.mp hw
        exact Set.disjoint_left.mp (WGG.W l).disjoint_K
          ((WGG.W l).range_core_subset ⟨y, hy⟩) (Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hbp
        have hobs : (S.F' i).core ⟨x, hx_cl⟩ ∈ stage3WhitneyObstacle P S.F' :=
          Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩)
        rcases hl with hb | hp
        · rw [pkg.lift_eq_canonical l] at hb; exact Set.disjoint_left.mp (pkg.CC.body_clear l) hb hobs
        · exact Set.disjoint_left.mp (pkg.lift l).punctureCap.disc.disjoint_K hp hobs
      · obtain ⟨lb, p, hp, hpeq⟩ := mem_iUnion.mp hom
        have hp_ne : (p.1 : Euc 2) ≠ 0 := norm_pos_iff.mp (by linarith [show (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ from hp])
        exact Off.raw.hy_off0 lb p hp_ne (hpeq ▸ Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
      · obtain ⟨m, hm⟩ := mem_iUnion.mp hsb
        exact Set.disjoint_left.mp (swarmV5_slipSymBody_disj_obs B m) hm (Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
      · obtain ⟨⟨lb, hne⟩, y, hy⟩ := mem_iUnion.mp hrm
        obtain ⟨hi_eq, _, hy_eq'⟩ := Off.raw.hy_uniq lb i y ⟨x, hx_cl⟩ hy
        obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inl ⟨lb, ⟨hi_eq.symm, hne⟩, congrArg Subtype.val hy_eq'.symm⟩)
        exact hnotD r_idx hr_idx
      · obtain ⟨⟨lb, hne⟩, u, hu⟩ := mem_iUnion.mp hgp
        by_cases hli : swarmV5TargetDisc B lb = i
        · have hu' : (S.F' (swarmV5TargetDisc B lb)).core ⟨x, hx_cl⟩ = (Off.g_push lb).core u := by
            rw [hli]; exact hu.symm
          obtain ⟨hxe, _⟩ := Off.hxend_uniq lb ⟨x, hx_cl⟩ u hu'
          obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inr ⟨lb, ⟨hli, hne⟩, congrArg Subtype.val hxe.symm⟩)
          exact hnotD r_idx hr_idx
        · obtain ⟨w', hw', hw_eq⟩ := Off.hgpush_sub_ε lb u ⟨0, mem_closedBall_self zero_le_one⟩
          exact Off.hεd_avoid (swarmV5TargetDisc B lb) u w' hw'.le
            (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, Ne.symm hli⟩, ⟨x, hx_cl⟩, by
              rw [← hw_eq]; exact hu.symm⟩)))
      · exact Set.disjoint_left.mp hKp_disj hkp (Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
    obtain ⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b,
        hρ0, hρlt, hraw_c, hgc_fl, hgc_rc, hgc_rng, hprep, hbij, hout, hin, hclear, hrng,
        himgF, himgD, hco, hct, hci, ht_inj, hDt, hgt⟩ :=
      swarmW12_tube_single_meridian_confined S i (swarmV5RawMerDisc B a) (Off.raw.hy_inj a) (Off.raw.hy_bij a)
        (Off.raw.hy_eq a) (Off.raw.hy_tr a) (Off.raw.hy_open a) (Off.raw.hy_notDP a) (Off.raw.hy_off0 a)
        Set.finite_empty (notMem_empty _) D_obs hDo_sub hDo_pw (fun r_idx => (hDo_ends r_idx).1)
        (Off.off a) (Off.g_push a)
        (fun y => by rw [B.hG'_eq]; exact Off.hgpush_core a y)
        (by rw [B.hG'_eq]; exact Off.hgpush_rng a) (Off.hgpush_bij a)
        (Off.hxend_open a) (fun h => Off.hxend_notY a a rfl h.symm) (Off.hxend_notDP a) (notMem_empty _)
        (fun r_idx => (hDo_ends r_idx).2) (Off.hxend_hit a) (Off.hxend_tr a) (Off.hxend_uniq a)
        (fun l hli => Set.disjoint_left.mpr <| by
          rintro _ ⟨u, rfl⟩ ⟨x, hx⟩
          obtain ⟨w', hw', hw_eq⟩ := Off.hgpush_sub_ε a u ⟨0, mem_closedBall_self zero_le_one⟩
          exact Off.hεd_avoid i u w' hw'.le (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hli⟩, x, by rw [← hw_eq]; exact hx⟩))))
        (hρcap_pos a) (hρcap_half a) (hEb_cl.union hKp_cpt.isClosed) hE_disj_F
    exact ⟨⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b, hρ0, hρlt, hraw_c,
      fun y => by rw [← B.hG'_eq]; exact hgc_fl y, by rw [← B.hG'_eq]; exact hgc_rc,
      hgc_rng, hprep, hbij, hout, hin, hclear, hrng, himgF, himgD.mono_right Set.subset_union_left,
      hco, hct, fun x hx => by rw [← B.hG'_eq]; exact hci x hx, ht_inj, hDt, hgt⟩, himgD.mono_right Set.subset_union_right⟩
  -- Step 3: Global `ℕ`-induction over countable `S.κ × Bool × Bool` for pairwise-disjoint pipe tubes
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat (S.κ × Bool × Bool)
  let OptOut (n : ℕ) : Type :=
    ∀ a : S.κ × Bool × Bool, enum a = n →
      SwarmV5SingleTubeOut B a (Off.off a) (Off.g_push a) (Off.u_g a) (ρ_cap' a) (E_base a)
  let optRange (n : ℕ) (f : OptOut n) : Set M :=
    ⋃ (a : S.κ × Bool × Bool) (h : enum a = n), Set.range (f a h).M_tubed.framing
  have hopt_cpt : ∀ n f, IsCompact (optRange n f) := fun n f => by
    by_cases h : ∃ a, enum a = n
    · obtain ⟨a, ha⟩ := h
      have heq : optRange n f = Set.range (f a ha).M_tubed.framing := by
        ext m; constructor
        · intro hm; simp only [optRange, mem_iUnion] at hm; obtain ⟨a', h', hm'⟩ := hm
          have : a' = a := henum_inj (h'.trans ha.symm); subst this; exact hm'
        · intro hm; exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hm⟩⟩
      rw [heq]; exact isCompact_range (f a ha).M_tubed.framing.continuous
    · have heq : optRange n f = ∅ := by
        ext m; simp only [optRange, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        exact fun a ha _ => h ⟨a, ha⟩
      rw [heq]; exact isCompact_empty
  have hopt_disj : ∀ n f, Disjoint (optRange n f) (stage3WhitneyObstacle P S.F') := fun n f => by
    rw [Set.disjoint_left]; intro m hm; simp only [optRange, mem_iUnion] at hm
    obtain ⟨a, ha, hm'⟩ := hm; exact Set.disjoint_left.mp (f a ha).hclear hm'
  let pref : ∀ n : ℕ, {seq : ∀ m < n, OptOut m //
      ∀ m₁ m₂ (h₁ : m₁ < n) (h₂ : m₂ < n), m₁ < m₂ →
        ∀ (a₂ : S.κ × Bool × Bool) (ha₂ : enum a₂ = m₂),
          Disjoint (seq m₂ h₂ a₂ ha₂).imgBall (optRange m₁ (seq m₁ h₁))} :=
    Nat.rec ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ fun n ih =>
      let K_prev : Set M := ⋃ m : Fin n, optRange m.1 (ih.1 m.1 m.2)
      have hKp_cpt : IsCompact K_prev := isCompact_iUnion fun m => hopt_cpt m.1 _
      have hKp_disj : Disjoint K_prev (stage3WhitneyObstacle P S.F') :=
        Set.disjoint_iUnion_left.mpr fun m => hopt_disj m.1 _
      let fn : OptOut n := fun a _ => Classical.choose (hStep a K_prev hKp_cpt hKp_disj)
      have hfn_disj : ∀ a ha, Disjoint (fn a ha).imgBall K_prev :=
        fun a _ => Classical.choose_spec (hStep a K_prev hKp_cpt hKp_disj)
      ⟨fun m hm => if hmn : m < n then ih.1 m hmn else (show m = n by omega) ▸ fn,
       fun m₁ m₂ h₁ h₂ h12 a₂ ha₂ => by
         have hm1 : m₁ < n := by omega
         by_cases hm2 : m₂ < n
         · simp only [hm1, hm2, ↓reduceDIte]; exact ih.2 m₁ m₂ hm1 hm2 h12 a₂ ha₂
         · obtain rfl : m₂ = n := by omega
           simp only [hm1, hm2, ↓reduceDIte]
           exact (hfn_disj a₂ ha₂).mono_right (Set.subset_iUnion (fun m : Fin m₂ => optRange m.1 (ih.1 m.1 m.2)) ⟨m₁, hm1⟩)⟩
  have hpref_agree : ∀ n₁ n₂ (h : n₁ ≤ n₂) m (hm₁ : m < n₁),
      (pref n₂).1 m (lt_of_lt_of_le hm₁ h) = (pref n₁).1 m hm₁ := by
    intro n₁ n₂ h; induction h with
    | refl => intro _ _; rfl
    | @step k hk ih =>
      intro m hm₁; have hmk : m < k := lt_of_lt_of_le hm₁ hk
      change (if h : m < k then (pref k).1 m h else _) = _; simp only [hmk, ↓reduceDIte]; exact ih m hm₁
  let out : ∀ a : S.κ × Bool × Bool,
      SwarmV5SingleTubeOut B a (Off.off a) (Off.g_push a) (Off.u_g a) (ρ_cap' a) (E_base a) :=
    fun a => (pref (enum a + 1)).1 (enum a) (Nat.lt_succ_self _) a rfl
  have hTube_disj_prev : ∀ a₁ a₂, enum a₁ < enum a₂ →
      Disjoint (out a₂).imgBall (Set.range (out a₁).M_tubed.framing) := by
    intro a₁ a₂ hlt
    have h1 := (pref (enum a₂ + 1)).2 (enum a₁) (enum a₂) (by omega) (Nat.lt_succ_self _) hlt a₂ rfl
    have hag := hpref_agree (enum a₁ + 1) (enum a₂ + 1) (by omega) (enum a₁) (Nat.lt_succ_self _)
    refine h1.mono_right ?_
    rintro m hm; refine Set.mem_iUnion.mpr ⟨a₁, Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩; rw [hag]; exact hm
  -- Step 4: Envelope containment, collar clearance, and inner-disc hit classification!
  have hraw_disj_gp : ∀ a₁ a₂, Disjoint (Set.range (swarmV5RawMerDisc B a₁).framing) (Set.range (Off.g_push a₂).framing) := by
    intro a₁ a₂; rw [Set.disjoint_left]; rintro m hm ⟨⟨u, w⟩, hEq⟩
    obtain ⟨w', hw', hw_eq⟩ := Off.hgpush_sub_ε a₂ u w
    have hmem_slip : (A.G (swarmV5TargetDisc B a₂)).framing (u, w') ∈ ⋃ l : S.κ, (B.slipChart l).chart.imgBall :=
      mem_iUnion.mpr ⟨a₁.1, swarmV5RawMerDisc_subset_slipImgBall B a₁ (hw_eq ▸ hEq ▸ hm)⟩
    exact Off.hεd_avoid (swarmV5TargetDisc B a₂) u w' hw'.le (Or.inl (Or.inl (Or.inr hmem_slip)))
  refine ⟨⟨WGG, Off, fun a => (out a).M_raw, fun a => (out a).M_tubed, fun a => (out a).g_clear,
    fun a => (out a).ρ_s, fun a => (out a).imgBall, fun a => (out a).flip_b,
    fun a => (out a).hρ0, fun a => (out a).hρlt, fun a => (out a).hraw_c, fun a => (out a).hgc_fl,
    fun a => (out a).hgc_rc, fun a => (out a).hgc_rng, fun a => (out a).hprep, fun a => (out a).hbij,
    fun a => (out a).hout, fun a => (out a).hin, fun a => (out a).hclear, fun a => (out a).hrng,
    ?_, ?_,
    fun a => (out a).himgD.mono_right fun _ h => Or.inl (Or.inl (Or.inr h)),
    fun a => (out a).himgD.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
    fun a => (out a).himgD.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))),
    fun a => (out a).himgD.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
    fun a => (out a).hco, fun a => (out a).hct, fun a => (out a).hci, ?_, ?_⟩⟩
  · -- `hrng_env`
    intro a m hm
    rcases (out a).hrng hm with (hraw | himg) | hgc
    · exact swarmV5_slipImgBall_subset_env B U_F a.1 (swarmV5RawMerDisc_subset_slipImgBall B a hraw)
    · have hmUF : m ∈ U_F (swarmV5TargetDisc B a) := by
        by_contra hnot
        exact Set.disjoint_left.mp (out a).himgD himg
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnot)))))))
      rcases a with ⟨k, _ | _, _⟩
      · exact Or.inr (Or.inl hmUF)
      · exact Or.inl (Or.inr (Or.inl hmUF))
    · have hmG : m ∈ Set.range (A.G (swarmV5TargetDisc B a)).framing :=
        Off.hgpush_rng a ((out a).hgc_rng hgc)
      rcases a with ⟨k, _ | _, _⟩
      · exact Or.inr (Or.inr hmG)
      · exact Or.inl (Or.inr (Or.inr hmG))
  · -- `hcol_clear`
    intro a; rw [Set.disjoint_left]; intro m hm hcol
    rcases (out a).hrng hm with (hraw | himg) | hgc
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hcol; exact Set.disjoint_left.mp (hRaw_disj_col a l) hraw hl
    · exact Set.disjoint_left.mp (out a).himgD himg
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hcol)))))))
    · obtain ⟨⟨u, w⟩, hEq⟩ := (out a).hgc_rng hgc
      obtain ⟨w', hw', hw_eq⟩ := Off.hgpush_sub_ε a u w
      exact Off.hεd_avoid (swarmV5TargetDisc B a) u w' hw'.le (Or.inl (Or.inl (Or.inl (hw_eq ▸ hEq ▸ hcol))))
  · -- `hW_hits_inner`
    intro a l x hW
    by_contra hge; push Not at hge
    by_cases hco : (3 / 8 : ℝ) * (out a).ρ_s ≤ ‖(x : Euc 2)‖
    · rw [(out a).hco x hco] at hW
      exact Set.disjoint_left.mp (hRaw_disj_W a l) ((swarmV5RawMerDisc B a).range_core_subset ⟨x, rfl⟩) hW
    · push Not at hco
      exact Set.disjoint_left.mp (out a).himgD ((out a).hct x hge hco)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hW⟩)))))))
  · -- `hMM_hits_inner`
    intro a₁ a₂ x₁ x₂ hne hEq
    have hInner_one : ∀ (b₁ b₂ : S.κ × Bool × Bool) (u₁ u₂ : ClosedD2), (b₁, u₁) ≠ (b₂, u₂) →
        (out b₁).M_tubed.core u₁ = (out b₂).M_tubed.core u₂ →
        ‖(u₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out b₁).ρ_s) := by
      intro b₁ b₂ u₁ u₂ hne' hEq'
      by_contra hge1; push Not at hge1
      by_cases hco1 : (3 / 8 : ℝ) * (out b₁).ρ_s ≤ ‖(u₁ : Euc 2)‖
      · -- `u₁` on outer raw meridian of `b₁`
        have hraw1 : (out b₁).M_tubed.core u₁ = (swarmV5RawMerDisc B b₁).core u₁ := (out b₁).hco u₁ hco1
        by_cases hco2 : (3 / 8 : ℝ) * (out b₂).ρ_s ≤ ‖(u₂ : Euc 2)‖
        · have hraw2 : (out b₂).M_tubed.core u₂ = (swarmV5RawMerDisc B b₂).core u₂ := (out b₂).hco u₂ hco2
          exact Off.raw.hRaw_disj_all b₁ b₂ (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
            (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
            (fun h => hne' (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
            (hraw1.symm.trans (hEq'.trans hraw2))
        · push Not at hco2
          by_cases hct2 : 1 / 2 * ((3 / 8 : ℝ) * (out b₂).ρ_s) ≤ ‖(u₂ : Euc 2)‖
          · by_cases hb : b₁ = b₂
            · subst hb; exact (out b₁).hDt u₂ u₁ hct2 hco2 hco1 hEq'.symm
            · exact Set.disjoint_left.mp (out b₂).himgD ((out b₂).hct u₂ hct2 hco2)
                (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₁, hb⟩, u₁, hraw1.symm.trans hEq'⟩)))
          · push Not at hct2
            have hgp2 : (out b₂).M_tubed.core u₂ ∈ Set.range (Off.g_push b₂).framing := by
              rw [(out b₂).hci u₂ hct2.le]
              exact (Off.g_push b₂).range_core_subset ⟨_, Off.hgpush_core b₂ _⟩
            exact Set.disjoint_left.mp (hraw_disj_gp b₁ b₂)
              ((swarmV5RawMerDisc B b₁).range_core_subset ⟨u₁, hraw1.symm.trans hEq'⟩) hgp2
      · -- `u₁` on pipe tube `imgBall b₁`
        push Not at hco1
        have himg1 : (out b₁).M_tubed.core u₁ ∈ (out b₁).imgBall := (out b₁).hct u₁ hge1 hco1
        by_cases hb : b₁ = b₂
        · subst hb
          by_cases hco2 : (3 / 8 : ℝ) * (out b₁).ρ_s ≤ ‖(u₂ : Euc 2)‖
          · exact (out b₁).hDt u₁ u₂ hge1 hco1 hco2 hEq'
          · push Not at hco2
            by_cases hct2 : 1 / 2 * ((3 / 8 : ℝ) * (out b₁).ρ_s) ≤ ‖(u₂ : Euc 2)‖
            · exact hne' (Prod.ext rfl ((out b₁).ht_inj ⟨hge1, hco1⟩ ⟨hct2, hco2⟩ hEq'))
            · push Not at hct2; exact (out b₁).hgt u₁ u₂ hge1 hco1 hct2 hEq'
        · have hene : enum b₁ ≠ enum b₂ := fun h => hb (henum_inj h)
          rcases lt_or_gt_of_ne hene with hlt | hgt
          · -- `enum b₁ < enum b₂`: check where `u₂` sits
            by_cases hco2 : (3 / 8 : ℝ) * (out b₂).ρ_s ≤ ‖(u₂ : Euc 2)‖
            · exact Set.disjoint_left.mp (out b₁).himgD himg1
                (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b₂, Ne.symm hb⟩, u₂, ((out b₂).hco u₂ hco2).symm.trans hEq'.symm⟩)))
            · push Not at hco2
              by_cases hct2 : 1 / 2 * ((3 / 8 : ℝ) * (out b₂).ρ_s) ≤ ‖(u₂ : Euc 2)‖
              · exact Set.disjoint_left.mp (hTube_disj_prev b₁ b₂ hlt) ((out b₂).hct u₂ hct2 hco2)
                  ((out b₁).M_tubed.range_core_subset ⟨u₁, hEq'⟩)
              · push Not at hct2
                have hgp2 : (out b₂).M_tubed.core u₂ ∈ Set.range (Off.g_push b₂).core := by
                  rw [(out b₂).hci u₂ hct2.le]; exact ⟨_, Off.hgpush_core b₂ _⟩
                exact Set.disjoint_left.mp (out b₁).himgD himg1
                  (Or.inr (mem_iUnion.mpr ⟨⟨b₂, Ne.symm hb⟩, hEq' ▸ hgp2⟩))
          · exact Set.disjoint_left.mp (hTube_disj_prev b₂ b₁ hgt) himg1
              ((out b₂).M_tubed.range_core_subset ⟨u₂, hEq'.symm⟩)
    exact ⟨hInner_one a₁ a₂ x₁ x₂ hne hEq, hInner_one a₂ a₁ x₂ x₁ hne.symm hEq.symm⟩

end PreTubing

end Poincare4DModern.Core
