import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Pushoffs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #41 — Unconditional Confined Meridian Tubing & Full Clause-6 Fillings (`CapsAndClause64D`)

Given any `B : SwarmW12PreparedStage3Bundle η_fill P A` (from AGY #29's gated
`04H_ThinF_TwistedCharts4D`) and any prescribed positive dual-sphere thickening tolerances
`ε_off : B.S3.S.κ → Bool → ℝ`, constructs **100% unconditionally**:
- aligned raw meridians `meridianA_raw`, `meridianB_raw` matching `(B.S3.pkg.lift k).meridian{A,B}`
  on `.core`,
- nonzero pairwise-distinct constant dual-sphere pushoffs `offA k`, `offB k` and framed pushoff
  spheres `gA k`, `gB k` confined strictly inside `(A.G i).framing '' (univ ×ˢ ball 0 (ε_off k b))`,
- regular confined pipe-tubed meridians `meridianA_tubed`, `meridianB_tubed`
  (`PreparedFramedPipeReplacement`, full `bij_fderiv`, verbatim agreement with canonical raw
  meridians on `{1 / 2 ≤ ‖p.1‖}`, complete disjointness from `stage3WhitneyObstacle P B.S3.S.F'`,
  all outer collars, and pairwise-disjoint pipe tubes via global `ℕ`-induction over countable
  `B.S3.S.κ × Bool`),
- exact Method (a) `added` clearances (`added_foreign_body`, `added_puncture`,
  `added_outer_meridian`),
- pipe-and-raw Whitney-core clearance (`imgBallA_whitney_clear`, `imgBallB_whitney_clear`, so
  `range meridian_tubed.framing \ range g.framing` avoids every `B.S3.S.whitney l.core`),
- piece-scale control diameter (`transverse_small`, `meridianB_small_with_tubNhd`) and local
  finiteness (`transverse_lf`),
- **full cap transversality** (`cap_transverse`) AND **full Clause-6 `bodyObstacle_v4`-avoiding
  `η_fill`-controlled opposite-sign pairings** (`distinct_pair_fill`, `self_pair_fill`) via
  `swarmW12_upgrade_core_filling_via_reparam` on `B.setup.D_ne_fine` and `B.setup.D_self_fine`!

Exports:
- `SwarmW12UncondMeridianTubing`
- `swarmW12_exists_uncondMeridianTubing`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section UtilityHelpers

private lemma swarmW12c_finset_fold_min_pos {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  have hgen : ∀ s : Finset α,
      0 < s.fold min ε₀ f ∧ s.fold min ε₀ f ≤ ε₀ ∧ ∀ i ∈ s, s.fold min ε₀ f ≤ f i := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [hε₀]
    · intro a s ha ⟨hpos, hle0, hles⟩
      rw [Finset.fold_insert ha]
      refine ⟨lt_min (hf a) hpos, (min_le_right _ _).trans hle0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hles i his)
  obtain ⟨h1, h2, h3⟩ := hgen Finset.univ
  exact ⟨Finset.univ.fold min ε₀ f, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩

private lemma swarmW12c_locallyFinite_reindex {X α β : Type*} [TopologicalSpace X]
    {U : β → Set X} (hU : LocallyFinite U) {f : α → β} (hfib : ∀ b, {a : α | f a = b}.Finite) :
    LocallyFinite (fun a : α => U (f a)) := fun x => by
  obtain ⟨V, hV, hfin⟩ := hU x
  refine ⟨V, hV, (hfin.biUnion fun b _ => hfib b).subset ?_⟩
  intro a ha
  exact Set.mem_iUnion₂.mpr ⟨f a, ha, rfl⟩

/-- Append finitely many tiny pairwise-disjoint closed Euclidean balls covering a finite point set
`Q ⊆ OpenD2 \ (⋃ r, (E r).disc ∪ {p₁, p₂})` onto an existing pairwise-disjoint `EmbeddedDisc2D`
family `E : Fin N → EmbeddedDisc2D`. -/
private lemma swarmW12c_append_point_discs {N : ℕ} (E : Fin N → EmbeddedDisc2D)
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
    (Metric.isOpen_ball.inter hE_cl.isOpen_compl).inter
      ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hrad_each : ∀ j : Fin M_q, ∃ r > 0, Metric.closedBall (eqQ j).1 r ⊆ U_safe := fun j => by
    have hj_mem : (eqQ j).1 ∈ U_safe := ⟨⟨hQ_open (eqQ j).2, fun h => by
      obtain ⟨r, hr⟩ := mem_iUnion.mp h; exact hQ_E _ (eqQ j).2 r hr⟩,
      fun h => by rcases h with h | h <;> [exact hp₁_Q (h ▸ (eqQ j).2); exact hp₂_Q (h ▸ (eqQ j).2)]⟩
    obtain ⟨r0, hr0, hr0_sub⟩ := Metric.isOpen_iff.mp hUs_open (eqQ j).1 hj_mem
    exact ⟨r0 / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hr0_sub⟩
  choose rad hrad_pos hrad_sub using hrad_each
  let sepFn : Fin M_q × Fin M_q → ℝ := fun p =>
    if p.1 = p.2 then 1 else dist (eqQ p.1).1 (eqQ p.2).1 / 3
  have hsep_pos : ∀ p, 0 < sepFn p := fun p => by
    dsimp only [sepFn]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun heq => h (eqQ.injective (Subtype.ext heq))) (by norm_num)
  obtain ⟨r_sep, hr_sep_pos, _, hr_sep_le⟩ := swarmW12c_finset_fold_min_pos 1 sepFn zero_lt_one hsep_pos
  obtain ⟨r_u, hr_u_pos, hr_u_le_sep, hr_u_le_rad⟩ :=
    swarmW12c_finset_fold_min_pos r_sep rad hr_sep_pos hrad_pos
  let ballDisc : Fin M_q → EmbeddedDisc2D := fun j =>
    EmbeddedDisc2D.ofGlobalDiffeoEllipse (Homeomorph.refl (Euc 2)) contDiff_id contDiff_id
      (eqQ j).1 hr_u_pos hr_u_pos
  have hball_eq : ∀ j : Fin M_q, (ballDisc j).disc = Metric.closedBall (eqQ j).1 r_u := fun j => by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(eqQ j).1 + WithLp.toLp 2 ![r_u * u 0, r_u * u 1] - (eqQ j).1‖ ≤ r_u
      rw [add_sub_cancel_left]
      have hvec : (WithLp.toLp 2 ![r_u * u 0, r_u * u 1] : Euc 2) = r_u • u := by
        ext i; fin_cases i <;> simp
      rw [hvec, norm_smul, Real.norm_of_nonneg hr_u_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp hu]
    · intro hx
      refine ⟨r_u⁻¹ • (x - (eqQ j).1), mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_u_pos.le), inv_mul_eq_div,
          div_le_one hr_u_pos]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      · change (eqQ j).1 + WithLp.toLp 2 ![r_u * (r_u⁻¹ * (x - (eqQ j).1) 0),
          r_u * (r_u⁻¹ * (x - (eqQ j).1) 1)] = x
        ext i; fin_cases i <;>
          simp [← mul_assoc, mul_inv_cancel₀ hr_u_pos.ne']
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
    · intro h; simp only [D_obs, Fin.addCases_left]
      exact hE_pw (fun he => h (by subst he; rfl))
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₂ h2).1.2 (mem_iUnion.mpr ⟨i₁, h1⟩)
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₁ h1).1.2 (mem_iUnion.mpr ⟨i₂, h2⟩)
    · intro h; simp only [D_obs, Fin.addCases_right]; rw [hball_eq j₁, hball_eq j₂]
      have hne' : j₁ ≠ j₂ := fun he => h (by subst he; rfl)
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hd := dist_triangle (eqQ j₁).1 x (eqQ j₂).1
      rw [dist_comm (eqQ j₁).1 x] at hd
      have h1 : dist x (eqQ j₁).1 ≤ r_u := Metric.mem_closedBall.mp hx1
      have h2 : dist x (eqQ j₂).1 ≤ r_u := Metric.mem_closedBall.mp hx2
      have h3 : r_u ≤ dist (eqQ j₁).1 (eqQ j₂).1 / 3 := by
        have := hr_u_le_sep.trans (hr_sep_le (j₁, j₂))
        simpa [sepFn, hne'] using this
      have hpos : 0 < dist (eqQ j₁).1 (eqQ j₂).1 :=
        dist_pos.mpr fun heq => hne' (eqQ.injective (Subtype.ext heq))
      linarith
  · intro r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [D_obs, Fin.addCases_left]; exact ⟨hp₁_E i, hp₂_E i⟩
    · simp only [D_obs, Fin.addCases_right]
      exact ⟨fun h => (hball_safe j h).2 (Or.inl rfl), fun h => (hball_safe j h).2 (Or.inr rfl)⟩
  · intro r; simp only [D_obs, Fin.addCases_left]; exact subset_rfl
  · intro q hq; refine ⟨Fin.natAdd N (eqQ.symm ⟨q, hq⟩), ?_⟩
    simp only [D_obs, Fin.addCases_right, hball_eq, Equiv.apply_symm_apply]
    exact Metric.mem_closedBall_self hr_u_pos.le

private lemma swarmW12c_countable_of_pairwise_disjoint_charts
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} (C : κ → SmoothChart4D M K)
    (hpw : Pairwise fun k l => Disjoint (C k).imgBall (C l).imgBall) :
    Countable κ := by
  have hne : ∀ k, ((C k).imgOpenBall).Nonempty := fun k =>
    ⟨(C k).e.symm (C k).center, (C k).center, Metric.mem_ball_self (C k).radius_pos, rfl⟩
  have hsub : ∀ k, (C k).imgOpenBall ⊆ (C k).imgBall := fun k =>
    Set.image_mono Metric.ball_subset_closedBall
  have hopen : ∀ k, IsOpen ((C k).imgOpenBall) := fun k => by
    have heq : (C k).imgOpenBall = (C k).e.source ∩ (C k).e ⁻¹' Metric.ball (C k).center (C k).radius := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ (C k).e.target := (C k).closedBall_subset_target (Metric.ball_subset_closedBall hz)
        exact ⟨(C k).e.map_target hzt, by
          change (C k).e ((C k).e.symm z) ∈ Metric.ball (C k).center (C k).radius
          rwa [(C k).e.right_inv hzt]⟩
      · rintro ⟨hms, hmb⟩; exact ⟨(C k).e m, hmb, (C k).e.left_inv hms⟩
    rw [heq]
    exact (C k).e.continuousOn.isOpen_inter_preimage (C k).e.open_source Metric.isOpen_ball
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense M
  have hpick : ∀ k : κ, ∃ d : D, d.1 ∈ (C k).imgOpenBall := fun k => by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty _ (hopen k) (hne k)
    exact ⟨⟨d, hdD⟩, hdB⟩
  choose f hf using hpick
  have hfinj : Function.Injective f := fun k l h => by
    by_contra hkl
    exact Set.disjoint_left.mp (hpw hkl) (hsub k (hf k)) (hsub l (h ▸ hf l))
  have : Countable D := hD_cnt.to_subtype
  exact hfinj.countable

end UtilityHelpers

section Clause6Transfer

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

/-- Transfer a balanced, pole-avoiding, upgraded `G₁–G₂` core involution directly onto two distinct
confined tubed meridian caps whose intersections lie strictly in their open inner dual discs. -/
private theorem swarmW12c_clause6_distinct
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (Obs : Set M)
    (G₁ G₂ : CInfFramedSphere M K) (v₁ v₂ : ClosedD2)
    (u₀₁ u₀₂ u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
    {ρ₁ ρ₂ δ_pole₁ δ_pole₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁_half : ρ₁ < 1 / 2)
    (hρ₂ : 0 < ρ₂) (hρ₂_half : ρ₂ < 1 / 2)
    (hδ₁ : 0 < δ_pole₁) (hδ₂ : 0 < δ_pole₂)
    (hρ₁_sm : ρ₁ < δ_pole₁ / 2) (hρ₂_sm : ρ₂ < δ_pole₂ / 2)
    (f g : C(ClosedD2, M)) (fMap gMap : Euc 2 → M)
    (hf_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      f x = G₁.parallelPushoff v₁ (swarmW12SphereFlipHomeo u_g1 flip₁
        (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x : Euc 2)))))
    (hg_in : ∀ y : ClosedD2, ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      g y = G₂.parallelPushoff v₂ (swarmW12SphereFlipHomeo u_g2 flip₂
        (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y : Euc 2)))))
    (hfMap_eq : ∀ x : ClosedD2, fMap x.1 = f x)
    (hgMap_eq : ∀ y : ClosedD2, gMap y.1 = g y)
    (honly_in : ∀ x y : ClosedD2, f x = g y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₁) ∧ ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₂))
    (S_core : Set (SphereS2 × SphereS2))
    (inv_core : S_core → S_core)
    (hinv_invol : Function.Involutive inv_core)
    (hinv_nofix : ∀ p, inv_core p ≠ p)
    (hinv_opp : ∀ p,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ (inv_core p).1.1)
        (sphereLocalCoreMap4D G₂ (inv_core p).1.2)
        (sphereLocalCoord4D (inv_core p).1.1) (sphereLocalCoord4D (inv_core p).1.2) =
      -manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsgn_ne : ∀ p : S_core,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0)
    (e_stab : S_core ≃ {q : SphereS2 × SphereS2 | G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2})
    (he_far : ∀ p : S_core, δ_pole₁ ≤ dist (e_stab p).1.1 u_g1 ∧ δ_pole₂ ≤ dist (e_stab p).1.2 u_g2)
    (he_sgn : ∀ p : S_core,
      manifoldTransverseSign4D orient
        (fun u => G₁.extMap (sphereLocalParam4D (e_stab p).1.1 u, v₁.1))
        (fun u => G₂.extMap (sphereLocalParam4D (e_stab p).1.2 u, v₂.1))
        (sphereLocalCoord4D (e_stab p).1.1) (sphereLocalCoord4D (e_stab p).1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hfill : ∀ (p : S_core) (x₁ x₂ y₁ y₂ : ClosedD2) (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      ‖(y₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      ‖(y₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x₁ : Euc 2))) =
        (e_stab p).1.1 →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x₂ : Euc 2))) =
        (e_stab (inv_core p)).1.1 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y₁ : Euc 2))) =
        (e_stab p).1.2 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y₂ : Euc 2))) =
        (e_stab (inv_core p)).1.2 →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) Obs ∧
        HasControlDiameter r η_fill (Set.range D₁)) :
    (∀ x y : ClosedD2, IsManifoldTransverseAt 4 fMap gMap x.1 y.1) ∧
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) Obs ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let _ := (u₀₁, u₀₂)
  let c₁ : ℝ := 16 / (3 * ρ₁ ^ 2)
  let c₂ : ℝ := 16 / (3 * ρ₂ ^ 2)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let r₁ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ₁)
  let r₂ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ₂)
  have hr₁_lt1 : r₁ < 1 := by dsimp only [r₁]; linarith
  have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  let φ₁ : Euc 2 → SphereS2 := fun x =>
    swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 (c₁ • x))
  let φ₂ : Euc 2 → SphereS2 := fun y =>
    swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 (c₂ • y))
  have hφ₁_inv : ∀ y : SphereS2, y ≠ u_g1 → φ₁ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ y) = y := by
    intro y hy; dsimp only [φ₁, c₁]
    rw [smul_smul, show (16 / (3 * ρ₁ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ₁ ^ 2 by field_simp [hρ₁.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g1 flip₁ hρ₁ hy
  have hφ₂_inv : ∀ y : SphereS2, y ≠ u_g2 → φ₂ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ y) = y := by
    intro y hy; dsimp only [φ₂, c₂]
    rw [smul_smul, show (16 / (3 * ρ₂ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ₂ ^ 2 by field_simp [hρ₂.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g2 flip₂ hρ₂ hy
  have hφ₁_linv : ∀ x : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (φ₁ x) = x := by
    intro x; dsimp only [φ₁, c₁]
    rw [show (16 / (3 * ρ₁ ^ 2)) • x = (2 / ρ₁ ^ 2) • ((8 / 3 : ℝ) • x) by
          rw [smul_smul]; congr 1; field_simp [hρ₁.ne']; ring,
      swarmW12_innerCap_left_inv u_g1 flip₁ hρ₁, smul_smul]; norm_num
  have hφ₂_linv : ∀ y : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (φ₂ y) = y := by
    intro y; dsimp only [φ₂, c₂]
    rw [show (16 / (3 * ρ₂ ^ 2)) • y = (2 / ρ₂ ^ 2) • ((8 / 3 : ℝ) • y) by
          rw [smul_smul]; congr 1; field_simp [hρ₂.ne']; ring,
      swarmW12_innerCap_left_inv u_g2 flip₂ hρ₂, smul_smul]; norm_num
  -- Bijection `e_cap : S_core ≃ {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}`
  have hback_norm : ∀ p : S_core,
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab p).1.1‖ < r₁ ∧
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab p).1.2‖ < r₂ := fun p => by
    constructor
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip₁) hρ₁ hδ₁ hρ₁_sm (he_far p).1
      dsimp only [r₁]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip₂) hρ₂ hδ₂ hρ₂_sm (he_far p).2
      dsimp only [r₂]; linarith
  let toCap : S_core → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} := fun p =>
    let x : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab p).1.1,
      mem_closedBall_zero_iff.mpr ((hback_norm p).1.trans hr₁_lt1).le⟩
    let y : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab p).1.2,
      mem_closedBall_zero_iff.mpr ((hback_norm p).2.trans hr₂_lt1).le⟩
    ⟨(x, y), by
      have hx_ne : (e_stab p).1.1 ≠ u_g1 := fun h => by
        have := (he_far p).1; rw [h, dist_self] at this; linarith
      have hy_ne : (e_stab p).1.2 ≠ u_g2 := fun h => by
        have := (he_far p).2; rw [h, dist_self] at this; linarith
      change f x = g y
      rw [hf_in x (hback_norm p).1.le, hg_in y (hback_norm p).2.le]
      change G₁.parallelPushoff v₁ (φ₁ x.1) = G₂.parallelPushoff v₂ (φ₂ y.1)
      rw [hφ₁_inv _ hx_ne, hφ₂_inv _ hy_ne]
      exact (e_stab p).2⟩
  let ofCap : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → S_core := fun q =>
    e_stab.symm ⟨(φ₁ q.1.1.1, φ₂ q.1.2.1), by
      have hin := honly_in q.1.1 q.1.2 q.2
      change G₁.parallelPushoff v₁ (φ₁ q.1.1.1) = G₂.parallelPushoff v₂ (φ₂ q.1.2.1)
      dsimp only [φ₁, φ₂, c₁, c₂]
      rw [← hf_in q.1.1 hin.1, ← hg_in q.1.2 hin.2]; exact q.2⟩
  have hleft : ∀ p, ofCap (toCap p) = p := fun p => by
    have hx_ne : (e_stab p).1.1 ≠ u_g1 := fun h => by
      have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hy_ne : (e_stab p).1.2 ≠ u_g2 := fun h => by
      have := (he_far p).2; rw [h, dist_self] at this; linarith
    dsimp only [ofCap, toCap]
    exact (congrArg e_stab.symm (Subtype.ext (Prod.ext (hφ₁_inv _ hx_ne) (hφ₂_inv _ hy_ne)))).trans
      (Equiv.symm_apply_apply e_stab p)
  have hright : ∀ q, toCap (ofCap q) = q := fun q => by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab (e_stab.symm _)).1.1 = q.1.1.1
      rw [Equiv.apply_symm_apply]; exact hφ₁_linv q.1.1.1
    · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab (e_stab.symm _)).1.2 = q.1.2.1
      rw [Equiv.apply_symm_apply]; exact hφ₂_linv q.1.2.1
  let e_cap : S_core ≃ {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} :=
    { toFun := toCap, invFun := ofCap, left_inv := hleft, right_inv := hright }
  obtain ⟨σ₁, hσ₁pm, hσ₁⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g1 flip₁
  obtain ⟨σ₂, hσ₂pm, hσ₂⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g2 flip₂
  have hσ_ne : σ₁ * σ₂ ≠ 0 := by rcases hσ₁pm with rfl | rfl <;> rcases hσ₂pm with rfl | rfl <;> decide
  have hsgn_cap : ∀ p : S_core,
      manifoldTransverseSign4D orient fMap gMap (e_cap p).1.1.1 (e_cap p).1.2.1 =
        (σ₁ * σ₂) * manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    have hx_lt : ‖(e_cap p).1.1.1‖ < r₁ := (hback_norm p).1
    have hy_lt : ‖(e_cap p).1.2.1‖ < r₂ := (hback_norm p).2
    have hfx_ev : ∀ᶠ z in 𝓝 (e_cap p).1.1.1,
        fMap z = G₁.extMap ((φ₁ z).1, v₁.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_lt)] with z hz
      have hzn : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₁_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G₁.extMap_eq _ v₁]; rfl
    have hgy_ev : ∀ᶠ z in 𝓝 (e_cap p).1.2.1,
        gMap z = G₂.extMap ((φ₂ z).1, v₂.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy_lt)] with z hz
      have hzn : ‖z‖ < r₂ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₂_lt1).le⟩
      rw [hgMap_eq zc, hg_in zc hzn.le, G₂.extMap_eq _ v₂]; rfl
    have hEq_pt : fMap (e_cap p).1.1.1 = gMap (e_cap p).1.2.1 := by
      rw [hfMap_eq, hgMap_eq]; exact (e_cap p).2
    have htr := swarmW12_inner_cap_transverseSign_eq orient hσ₁ hσ₂ G₁ G₂ v₁.1 v₂.1
      hc₁ hc₂ fMap gMap (e_cap p).1.1.1 (e_cap p).1.2.1 hEq_pt hfx_ev hgy_ev
    have hp1 : φ₁ (e_cap p).1.1.1 = (e_stab p).1.1 :=
      hφ₁_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hp2 : φ₂ (e_cap p).1.2.1 = (e_stab p).1.2 :=
      hφ₂_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    change _ = _ at htr
    rw [htr]
    have hp1' : swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 (c₁ • (e_cap p).1.1.1)) =
        (e_stab p).1.1 := hp1
    have hp2' : swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 (c₂ • (e_cap p).1.2.1)) =
        (e_stab p).1.2 := hp2
    rw [hp1', hp2', he_sgn p]
  refine ⟨?_, e_cap ∘ inv_core ∘ e_cap.symm, ?_, ?_, ?_, ?_⟩
  · intro x y hEq
    have hfg : f x = g y := by rwa [hfMap_eq x, hgMap_eq y] at hEq
    refine ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp ?_) hEq
    set q : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} := ⟨(x, y), hfg⟩
    have hq_eq : e_cap (e_cap.symm q) = q := e_cap.apply_symm_apply q
    have hx_e : (e_cap (e_cap.symm q)).1.1.1 = x.1 := congrArg (fun t => t.1.1.1) hq_eq
    have hy_e : (e_cap (e_cap.symm q)).1.2.1 = y.1 := congrArg (fun t => t.1.2.1) hq_eq
    rw [← hx_e, ← hy_e, hsgn_cap (e_cap.symm q)]
    exact mul_ne_zero hσ_ne (hsgn_ne _)
  · intro q; simp [Function.comp_apply, hinv_invol _]
  · intro q h; apply hinv_nofix (e_cap.symm q)
    exact e_cap.injective (by simpa [Function.comp_apply] using h.trans (e_cap.apply_symm_apply q).symm)
  · intro q
    set p := e_cap.symm q
    have hq : q = e_cap p := (e_cap.apply_symm_apply q).symm
    have hinv_q : (e_cap ∘ inv_core ∘ e_cap.symm) q = e_cap (inv_core p) := rfl
    rw [hinv_q, hsgn_cap (inv_core p), hinv_opp p, mul_neg]
    conv_rhs => rw [hq, hsgn_cap p]
    have hnz : (σ₁ * σ₂) * manifoldTransverseSign4D orient
        (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0 :=
      mul_ne_zero hσ_ne (hsgn_ne p)
    by_cases hpos : 0 < (σ₁ * σ₂) * manifoldTransverseSign4D orient
        (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
    · simp only [hpos, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
    · simp only [hpos, decide_false, Bool.not_false, decide_eq_true_eq]; omega
  · intro q
    set p := e_cap.symm q
    have hq_eq : e_cap p = q := e_cap.apply_symm_apply q
    have hx₁ : q.1.1 = (e_cap p).1.1 := congrArg (fun t => t.1.1) hq_eq.symm
    have hy₁ : q.1.2 = (e_cap p).1.2 := congrArg (fun t => t.1.2) hq_eq.symm
    refine hfill p q.1.1 (e_cap (inv_core p)).1.1 q.1.2 (e_cap (inv_core p)).1.2 q.2 (e_cap (inv_core p)).2
      (hx₁ ▸ (hback_norm p).1) (hback_norm (inv_core p)).1
      (hy₁ ▸ (hback_norm p).2) (hback_norm (inv_core p)).2 ?_ ?_ ?_ ?_
    · rw [hx₁]; exact hφ₁_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    · exact hφ₁_inv _ fun h => by have := (he_far (inv_core p)).1; rw [h, dist_self] at this; linarith
    · rw [hy₁]; exact hφ₂_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    · exact hφ₂_inv _ fun h => by have := (he_far (inv_core p)).2; rw [h, dist_self] at this; linarith

/-- Same-cap off-diagonal twin of `swarmW12c_clause6_distinct`. -/
private theorem swarmW12c_clause6_self
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (Obs : Set M)
    (G : CInfFramedSphere M K) (v : ClosedD2)
    (u_g : SphereS2) (flip_b : Bool)
    {ρ δ_pole : ℝ} (hρ : 0 < ρ) (hρ_half : ρ < 1 / 2)
    (hδ : 0 < δ_pole) (hρ_sm : ρ < δ_pole / 2)
    (f : C(ClosedD2, M)) (fMap : Euc 2 → M)
    (hf_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      f x = G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x : Euc 2)))))
    (hfMap_eq : ∀ x : ClosedD2, fMap x.1 = f x)
    (honly_in : ∀ x y : ClosedD2, x ≠ y → f x = f y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ) ∧ ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ))
    (S_core : Set (SphereS2 × SphereS2))
    (inv_core : S_core → S_core)
    (hinv_invol : Function.Involutive inv_core)
    (hinv_nofix : ∀ p, inv_core p ≠ p)
    (hinv_opp : ∀ p,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G (inv_core p).1.1)
        (sphereLocalCoreMap4D G (inv_core p).1.2)
        (sphereLocalCoord4D (inv_core p).1.1) (sphereLocalCoord4D (inv_core p).1.2) =
      -manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsgn_ne : ∀ p : S_core,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0)
    (e_stab : S_core ≃ {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.parallelPushoff v q.1 = G.parallelPushoff v q.2})
    (he_far : ∀ p : S_core, δ_pole ≤ dist (e_stab p).1.1 u_g ∧ δ_pole ≤ dist (e_stab p).1.2 u_g)
    (he_sgn : ∀ p : S_core,
      manifoldTransverseSign4D orient
        (fun u => G.extMap (sphereLocalParam4D (e_stab p).1.1 u, v.1))
        (fun u => G.extMap (sphereLocalParam4D (e_stab p).1.2 u, v.1))
        (sphereLocalCoord4D (e_stab p).1.1) (sphereLocalCoord4D (e_stab p).1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hfill : ∀ (p : S_core) (x₁ x₂ y₁ y₂ : ClosedD2) (hf₁ : f x₁ = f y₁) (hf₂ : f x₂ = f y₂),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(y₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(y₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x₁ : Euc 2))) =
        (e_stab p).1.1 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x₂ : Euc 2))) =
        (e_stab (inv_core p)).1.1 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (y₁ : Euc 2))) =
        (e_stab p).1.2 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (y₂ : Euc 2))) =
        (e_stab (inv_core p)).1.2 →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f f x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) Obs ∧
        HasControlDiameter r η_fill (Set.range D₁)) :
    (∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 fMap fMap x.1 y.1) ∧
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) Obs ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let c : ℝ := 16 / (3 * ρ ^ 2)
  have hc : 0 < c := by positivity
  let r₀ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ)
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  let φ : Euc 2 → SphereS2 := fun x =>
    swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • x))
  have hφ_inv : ∀ y : SphereS2, y ≠ u_g → φ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ y) = y := by
    intro y hy; dsimp only [φ, c]
    rw [smul_smul, show (16 / (3 * ρ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ ^ 2 by field_simp [hρ.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g flip_b hρ hy
  have hφ_linv : ∀ x : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (φ x) = x := by
    intro x; dsimp only [φ, c]
    rw [show (16 / (3 * ρ ^ 2)) • x = (2 / ρ ^ 2) • ((8 / 3 : ℝ) • x) by
          rw [smul_smul]; congr 1; field_simp [hρ.ne']; ring,
      swarmW12_innerCap_left_inv u_g flip_b hρ, smul_smul]; norm_num
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h => by
    have := congrArg (fun y => (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ y) h
    rwa [hφ_linv, hφ_linv] at this
  have hback_norm : ∀ p : S_core,
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.1‖ < r₀ ∧
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.2‖ < r₀ := fun p =>
    ⟨by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
        have := swarmW12_innerCapInv_norm_lt (flip_b := flip_b) hρ hδ hρ_sm (he_far p).1
        dsimp only [r₀]; linarith,
     by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
        have := swarmW12_innerCapInv_norm_lt (flip_b := flip_b) hρ hδ hρ_sm (he_far p).2
        dsimp only [r₀]; linarith⟩
  let toCap : S_core → {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} := fun p =>
    let x : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.1,
      mem_closedBall_zero_iff.mpr ((hback_norm p).1.trans hr₀_lt1).le⟩
    let y : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.2,
      mem_closedBall_zero_iff.mpr ((hback_norm p).2.trans hr₀_lt1).le⟩
    have hx_ne : (e_stab p).1.1 ≠ u_g := fun h => by
      have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hy_ne : (e_stab p).1.2 ≠ u_g := fun h => by
      have := (he_far p).2; rw [h, dist_self] at this; linarith
    ⟨(x, y), ⟨fun hxy => (e_stab p).2.1 (by
        have h := congrArg (fun t : ClosedD2 => φ t.1) hxy
        rwa [hφ_inv _ hx_ne, hφ_inv _ hy_ne] at h),
      by rw [hf_in x (hback_norm p).1.le, hf_in y (hback_norm p).2.le]
         change G.parallelPushoff v (φ x.1) = G.parallelPushoff v (φ y.1)
         rw [hφ_inv _ hx_ne, hφ_inv _ hy_ne]; exact (e_stab p).2.2⟩⟩
  let ofCap : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} → S_core := fun q =>
    e_stab.symm ⟨(φ q.1.1.1, φ q.1.2.1),
      ⟨fun h => q.2.1 (Subtype.ext (hφ_inj h)), by
        have hin := honly_in q.1.1 q.1.2 q.2.1 q.2.2
        change G.parallelPushoff v (φ q.1.1.1) = G.parallelPushoff v (φ q.1.2.1)
        dsimp only [φ, c]
        rw [← hf_in q.1.1 hin.1, ← hf_in q.1.2 hin.2]; exact q.2.2⟩⟩
  have hleft : ∀ p, ofCap (toCap p) = p := fun p => by
    have hx_ne : (e_stab p).1.1 ≠ u_g := fun h => by
      have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hy_ne : (e_stab p).1.2 ≠ u_g := fun h => by
      have := (he_far p).2; rw [h, dist_self] at this; linarith
    dsimp only [ofCap, toCap]
    exact (congrArg e_stab.symm (Subtype.ext (Prod.ext (hφ_inv _ hx_ne) (hφ_inv _ hy_ne)))).trans
      (Equiv.symm_apply_apply e_stab p)
  have hright : ∀ q, toCap (ofCap q) = q := fun q => by
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
    · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab (e_stab.symm _)).1.1 = q.1.1.1
      rw [Equiv.apply_symm_apply]; exact hφ_linv q.1.1.1
    · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab (e_stab.symm _)).1.2 = q.1.2.1
      rw [Equiv.apply_symm_apply]; exact hφ_linv q.1.2.1
  let e_cap : S_core ≃ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} :=
    { toFun := toCap, invFun := ofCap, left_inv := hleft, right_inv := hright }
  obtain ⟨σ, hσpm, hσ⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g flip_b
  have hσσ : σ * σ = 1 := by rcases hσpm with rfl | rfl <;> decide
  have hsgn_cap : ∀ p : S_core,
      manifoldTransverseSign4D orient fMap fMap (e_cap p).1.1.1 (e_cap p).1.2.1 =
        manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    have hfx_ev : ∀ᶠ z in 𝓝 (e_cap p).1.1.1, fMap z = G.extMap ((φ z).1, v.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).1)] with z hz
      have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₀_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G.extMap_eq _ v]; rfl
    have hfy_ev : ∀ᶠ z in 𝓝 (e_cap p).1.2.1, fMap z = G.extMap ((φ z).1, v.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).2)] with z hz
      have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₀_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G.extMap_eq _ v]; rfl
    have hEq_pt : fMap (e_cap p).1.1.1 = fMap (e_cap p).1.2.1 := by
      rw [hfMap_eq, hfMap_eq]; exact (e_cap p).2.2
    have htr := swarmW12_inner_cap_transverseSign_eq orient hσ hσ G G v.1 v.1
      hc hc fMap fMap (e_cap p).1.1.1 (e_cap p).1.2.1 hEq_pt hfx_ev hfy_ev
    have hp1 : swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (e_cap p).1.1.1)) =
        (e_stab p).1.1 :=
      hφ_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hp2 : swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • (e_cap p).1.2.1)) =
        (e_stab p).1.2 :=
      hφ_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    rw [htr, hσσ, one_mul, hp1, hp2, he_sgn p]
  refine ⟨?_, e_cap ∘ inv_core ∘ e_cap.symm, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hff : f x = f y := by rwa [hfMap_eq x, hfMap_eq y] at hEq
    refine ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp ?_) hEq
    set q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} := ⟨(x, y), ⟨hne, hff⟩⟩
    have hq_eq : e_cap (e_cap.symm q) = q := e_cap.apply_symm_apply q
    rw [← congrArg (fun t => t.1.1.1) hq_eq, ← congrArg (fun t => t.1.2.1) hq_eq,
      hsgn_cap (e_cap.symm q)]
    exact hsgn_ne _
  · intro q; simp [Function.comp_apply, hinv_invol _]
  · intro q h; apply hinv_nofix (e_cap.symm q)
    exact e_cap.injective (by simpa [Function.comp_apply] using h.trans (e_cap.apply_symm_apply q).symm)
  · intro q
    set p := e_cap.symm q
    have hq : q = e_cap p := (e_cap.apply_symm_apply q).symm
    change decide (0 < manifoldTransverseSign4D orient fMap fMap
        (e_cap (inv_core p)).1.1.1 (e_cap (inv_core p)).1.2.1) = _
    rw [hsgn_cap (inv_core p), hinv_opp p]
    conv_rhs => rw [hq, hsgn_cap p]
    by_cases hpos : 0 < manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
    · simp only [hpos, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
    · have := hsgn_ne p; simp only [hpos, decide_false, Bool.not_false, decide_eq_true_eq]; omega
  · intro q
    set p := e_cap.symm q
    have hq_eq : e_cap p = q := e_cap.apply_symm_apply q
    have hx₁ : q.1.1 = (e_cap p).1.1 := congrArg (fun t => t.1.1) hq_eq.symm
    have hy₁ : q.1.2 = (e_cap p).1.2 := congrArg (fun t => t.1.2) hq_eq.symm
    refine hfill p q.1.1 (e_cap (inv_core p)).1.1 q.1.2 (e_cap (inv_core p)).1.2
      q.2.2 (e_cap (inv_core p)).2.2
      (hx₁ ▸ (hback_norm p).1) (hback_norm (inv_core p)).1
      (hy₁ ▸ (hback_norm p).2) (hback_norm (inv_core p)).2 ?_ ?_ ?_ ?_
    · rw [hx₁]; exact hφ_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    · exact hφ_inv _ fun h => by have := (he_far (inv_core p)).1; rw [h, dist_self] at this; linarith
    · rw [hy₁]; exact hφ_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    · exact hφ_inv _ fun h => by have := (he_far (inv_core p)).2; rw [h, dist_self] at this; linarith

end Clause6Transfer

section UncondMeridianTubing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Complete 100% Unconditional Meridian-Tubing & Clause-6 Package** on a
`SwarmW12PreparedStage3Bundle`, parametrized by arbitrary positive dual-sphere thickening tolerances
`ε_off : B.S3.S.κ → Bool → ℝ`. Contains EVERY field of `SwarmW09CTubedCapsPackage B.S3` except
the Whitney-core clearance of the dual-sphere pushoffs `gA k`, `gB k` and the resulting 1-cap
contractions. -/
structure SwarmW12UncondMeridianTubing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (ε_off : B.S3.S.κ → Bool → ℝ) where
  meridianA_raw : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  meridianB_raw : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  meridianA_raw_core_eq : ∀ k, (meridianA_raw k).core = (B.S3.pkg.lift k).meridianA.core
  meridianB_raw_core_eq : ∀ k, (meridianB_raw k).core = (B.S3.pkg.lift k).meridianB.core
  meridianA_tubed : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  meridianB_tubed : ∀ k : B.S3.S.κ,
    CInfFramedDisc (preparedWeakenBoundary
      ((B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S))
  offA : B.S3.S.κ → ClosedD2
  offB : B.S3.S.κ → ClosedD2
  offA_ne : ∀ k, (offA k).1 ≠ 0
  offB_ne : ∀ k, (offB k).1 ≠ 0
  gA : B.S3.S.κ → CInfFramedSphere M K
  gB : B.S3.S.κ → CInfFramedSphere M K
  gA_core_rng : ∀ k, Set.range (gA k).core =
    Set.range ((B.S3.S.G' (B.S3.S.whitneyPair k).secondDisc).parallelPushoff (offA k))
  gB_core_rng : ∀ k, Set.range (gB k).core =
    Set.range ((B.S3.S.G' (B.S3.S.whitneyPair k).firstDisc).parallelPushoff (offB k))
  gA_framing_sub : ∀ k (y : SphereS2) (w : ClosedD2),
    ∃ (y' : SphereS2) (w' : ClosedD2), ‖(w' : Euc 2)‖ < ε_off k false ∧
      (gA k).framing (y, w) = (A.G (B.S3.S.whitneyPair k).secondDisc).framing (y', w')
  gB_framing_sub : ∀ k (y : SphereS2) (w : ClosedD2),
    ∃ (y' : SphereS2) (w' : ClosedD2), ‖(w' : Euc 2)‖ < ε_off k true ∧
      (gB k).framing (y, w) = (A.G (B.S3.S.whitneyPair k).firstDisc).framing (y', w')
  meridianA_dual_prep : ∀ k, PreparedFramedPipeReplacement (meridianA_raw k) (meridianA_tubed k) (gA k)
  meridianB_dual_prep : ∀ k, PreparedFramedPipeReplacement (meridianB_raw k) (meridianB_tubed k) (gB k)
  meridianA_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianA_tubed k).framing) (stage3WhitneyObstacle P B.S3.S.F')
  meridianB_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianB_tubed k).framing) (stage3WhitneyObstacle P B.S3.S.F')
  meridianA_tubed_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianA_tubed k).extMap (handleToEuc4 p)) ∘ (meridianA_tubed k).extMap)
      (handleToEuc4 p))
  meridianB_tubed_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((meridianB_tubed k).extMap (handleToEuc4 p)) ∘ (meridianB_tubed k).extMap)
      (handleToEuc4 p))
  meridianA_tubed_int_disj_core : ∀ k,
    Disjoint ((meridianA_tubed k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (B.S3.pkg.lift k).model.toThickened.coreSurface
  meridianB_tubed_int_disj_core : ∀ k,
    Disjoint ((meridianB_tubed k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (B.S3.pkg.lift k).model.toThickened.coreSurface
  meridianA_tubed_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (meridianA_tubed k).framing p = (B.S3.pkg.lift k).meridianA.framing p
  meridianB_tubed_outer_eq : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (meridianB_tubed k).framing p = (B.S3.pkg.lift k).meridianB.framing p
  meridianA_tubed_collar_clear : ∀ k l,
    Disjoint (Set.range (meridianA_tubed k).framing) (Set.range (B.S3.S.outerCollar l).collarMap)
  meridianB_tubed_collar_clear : ∀ k l,
    Disjoint (Set.range (meridianB_tubed k).framing) (Set.range (B.S3.S.outerCollar l).collarMap)
  imgBallA : B.S3.S.κ → Set M
  imgBallB : B.S3.S.κ → Set M
  meridianA_tubed_rng_sub : ∀ k, Set.range (meridianA_tubed k).framing ⊆
    Set.range (B.S3.pkg.lift k).meridianA.framing ∪ imgBallA k ∪ Set.range (gA k).framing
  meridianB_tubed_rng_sub : ∀ k, Set.range (meridianB_tubed k).framing ⊆
    Set.range (B.S3.pkg.lift k).meridianB.framing ∪ imgBallB k ∪ Set.range (gB k).framing
  imgBallA_whitney_clear : ∀ k,
    Disjoint (imgBallA k) (⋃ l, Set.range (B.S3.S.whitney l).core)
  imgBallB_whitney_clear : ∀ k,
    Disjoint (imgBallB k) (⋃ l, Set.range (B.S3.S.whitney l).core)
  pipe_and_raw_whitney_clear : ∀ k (b : Bool),
    Disjoint
      ((if b then Set.range (meridianB_tubed k).framing \ Set.range (gB k).framing
        else Set.range (meridianA_tubed k).framing \ Set.range (gA k).framing))
      (⋃ l, Set.range (B.S3.S.whitney l).core)
  transverse_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    ((B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (meridianA_tubed k).framing ∪ Set.range (meridianB_tubed k).framing)
  meridianB_small_with_tubNhd : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    (Set.range (meridianB_tubed k).framing ∪
      (B.S3.pkg.CC.chart k).chart.scaledEmbed ''
        (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1))
  transverse_lf : LocallyFinite fun k =>
    (B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (meridianA_tubed k).framing ∪ Set.range (meridianB_tubed k).framing
  added : B.S3.S.κ → Bool → Set M
  cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (if b then (meridianB_tubed k).framing else (meridianA_tubed k).framing) p =
      B.S3.pkg.rawMeridianFraming k b p ∨
    (if b then (meridianB_tubed k).framing else (meridianA_tubed k).framing) p ∈ added k b
  added_foreign_body : ∀ k l, k ≠ l → ∀ b,
    Disjoint (added k b) (B.S3.pkg.lift l).model.toThickened.thickening
  added_puncture : ∀ k l b,
    Disjoint (added k b) (Set.range (B.S3.pkg.lift l).punctureCap.disc.framing)
  added_outer_meridian : ∀ k l b b',
    Disjoint (added k b)
      (B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2),
    (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (meridianB_tubed k) else discCoreMap4D (meridianA_tubed k))
      (if b' then discCoreMap4D (meridianB_tubed l) else discCoreMap4D (meridianA_tubed l))
      x.1 y.1
  distinct_pair_fill : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (meridianB_tubed k).core else (meridianA_tubed k).core
    let g : C(ClosedD2, M) := if b' then (meridianB_tubed l).core else (meridianA_tubed l).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (meridianB_tubed k) else discCoreMap4D (meridianA_tubed k)
    let gMap : Euc 2 → M := if b' then discCoreMap4D (meridianB_tubed l) else discCoreMap4D (meridianA_tubed l)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
        {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  self_pair_fill : ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (meridianB_tubed k).core else (meridianA_tubed k).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (meridianB_tubed k) else discCoreMap4D (meridianA_tubed k)
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))

private def swarmW12RawMerBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (kb : B.S3.S.κ × Bool) :
    FramedDiskBoundary M K :=
  if kb.2 then
    preparedWeakenBoundary
      ((B.S3.pkg.lift kb.1).model.toThickened.basisB ((0 : Fin 1).cast (B.S3.pkg.lift kb.1).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S)
  else
    preparedWeakenBoundary
      ((B.S3.pkg.lift kb.1).model.toThickened.basisA ((0 : Fin 1).cast (B.S3.pkg.lift kb.1).genus_one.symm))
      (swarmW05_K_subset_obstacle B.S3.S)

private def swarmW12RawMerDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (kb : B.S3.S.κ × Bool) :
    CInfFramedDisc (swarmW12RawMerBdy B kb) :=
  match kb with
  | (k, false) => (B.S3.pkg.lift k).meridianA
  | (k, true) => (B.S3.pkg.lift k).meridianB

private def swarmW12TargetDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (kb : B.S3.S.κ × Bool) : ι :=
  if kb.2 then (B.S3.S.whitneyPair kb.1).firstDisc else (B.S3.S.whitneyPair kb.1).secondDisc

private lemma swarmW12_targetDisc_eq_pairArcIndex
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (kb : B.S3.S.κ × Bool) :
    swarmW12TargetDisc B kb = pairArcIndex A B.setup.col.D.pair (B.eκ kb.1, kb.2) := by
  rcases kb with ⟨k, _ | _⟩
  · simpa [swarmW12TargetDisc, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using B.hpair_snd k
  · simpa [swarmW12TargetDisc, pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using B.hpair_fst k

private lemma swarmW12_rawMer_disj_coreSurface
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    Disjoint (Set.range (B.S3.pkg.lift k).meridianA.core)
      (B.S3.pkg.lift k).model.toThickened.coreSurface ∧
    Disjoint (Set.range (B.S3.pkg.lift k).meridianB.core)
      (B.S3.pkg.lift k).model.toThickened.coreSurface := by
  let L := B.S3.pkg.lift k
  let C := (B.S3.pkg.CC.chart k).chart
  have hInj : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn (B.S3.pkg.CC.chart k).scale_four.le
  have hT_sub4 : DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]; linarith [hz.1, hz.2]
    nlinarith [norm_nonneg z]
  have hrot_norm : ∀ θ : ℝ, ‖rotAngle2D θ torusBaseE0‖ = 1 := fun θ => by
    have hsq : ‖rotAngle2D θ torusBaseE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [rotAngle2D, torusBaseE0, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (rotAngle2D θ torusBaseE0)]
  constructor
  · rw [Set.disjoint_left]; rintro m ⟨x, rfl⟩ hcore
    rw [L.body_eq] at hcore
    obtain ⟨w, hwT, hwm⟩ := hcore.1
    have hx_eq : L.meridianA.core x ∈ C.scaledEmbed ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ swarmMeridianRadiusA ∧
          (euc4ToEuc2Prod z).2 = swarmMeridianNormalA} :=
      L.meridianA_core_eq ▸ ⟨x, rfl⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hzm⟩ := hx_eq
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hn2 : ‖swarmMeridianNormalA‖ = 1 + 1 / 64 := by
        unfold swarmMeridianNormalA; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      unfold swarmMeridianRadiusA at hz1; rw [hz2, hn2] at hsq
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1]
    have hzw : z = w := hInj hz4 (hT_sub4 hwT) (hzm.trans hwm.symm)
    subst hzw
    have hnorm2 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hwT.2]
    have hnA : ‖swarmMeridianNormalA‖ = 1 + 1 / 64 := by
      unfold swarmMeridianNormalA; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
    rw [hz2, hnA] at hnorm2; norm_num at hnorm2
  · rw [Set.disjoint_left]; rintro m ⟨x, rfl⟩ hcore
    rw [L.body_eq] at hcore
    obtain ⟨w, hwT, hwm⟩ := hcore.1
    have hx_eq : L.meridianB.core x ∈ C.scaledEmbed ''
        {z : Euc4 | (euc4ToEuc2Prod z).1 = swarmMeridianNormalB ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ swarmMeridianRadiusB} :=
      L.meridianB_core_eq ▸ ⟨x, rfl⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hzm⟩ := hx_eq
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hn1 : ‖swarmMeridianNormalB‖ = 1 - 1 / 64 := by
        unfold swarmMeridianNormalB; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      unfold swarmMeridianRadiusB at hz2; rw [hz1, hn1] at hsq
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2]
    have hzw : z = w := hInj hz4 (hT_sub4 hwT) (hzm.trans hwm.symm)
    subst hzw
    have hnorm1 : ‖(euc4ToEuc2Prod z).1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hwT.1]
    have hnB : ‖swarmMeridianNormalB‖ = 1 - 1 / 64 := by
      unfold swarmMeridianNormalB; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
    rw [hz1, hnB] at hnorm1; norm_num at hnorm1

private structure SwarmW12SingleTubeOut
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (kb : B.S3.S.κ × Bool) (v : ClosedD2) (g_push : CInfFramedSphere M K)
    (u_g : SphereS2) (ρ_cap' : ℝ) (E_base : Set M) where
  M_raw : CInfFramedDisc (swarmW12RawMerBdy B kb)
  M_tubed : CInfFramedDisc (swarmW12RawMerBdy B kb)
  g_clear : CInfFramedSphere M K
  ρ_s : ℝ
  imgBall : Set M
  flip_b : Bool
  hρ_pos : 0 < ρ_s
  hρ_lt : ρ_s < ρ_cap'
  hraw_core : M_raw.core = (swarmW12RawMerDisc B kb).core
  hgc_flip : ∀ y : SphereS2, g_clear.core y =
    (B.S3.S.G' (swarmW12TargetDisc B kb)).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b y)
  hgc_rng_core : Set.range g_clear.core =
    Set.range ((B.S3.S.G' (swarmW12TargetDisc B kb)).parallelPushoff v)
  hgc_rng : Set.range g_clear.framing ⊆ Set.range g_push.framing
  hprep : PreparedFramedPipeReplacement M_raw M_tubed g_clear
  hbij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))
  hout_316 : ∀ p : StandardHandle, (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    M_tubed.framing p = (swarmW12RawMerDisc B kb).framing p
  hin_added : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 3 / 16 →
    M_tubed.framing p ∈
      (swarmW12RawMerDisc B kb).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
        imgBall ∪ Set.range g_clear.framing
  hclear : Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P B.S3.S.F')
  hrng_sub : Set.range M_tubed.framing ⊆
    Set.range (swarmW12RawMerDisc B kb).framing ∪ imgBall ∪ Set.range g_clear.framing
  himg_sub_F : imgBall ⊆ Set.range (B.S3.S.F' (swarmW12TargetDisc B kb)).framing
  himg_disj_base : Disjoint imgBall E_base
  hcore_out : ∀ x : ClosedD2, (3 / 8 : ℝ) * ρ_s ≤ ‖(x : Euc 2)‖ →
    M_tubed.core x = (swarmW12RawMerDisc B kb).core x
  hcore_tube_mem : ∀ x : ClosedD2, 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ →
    ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s → M_tubed.core x ∈ imgBall
  hcore_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s) →
    M_tubed.core x = (B.S3.S.G' (swarmW12TargetDisc B kb)).parallelPushoff v
      (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g ((16 / (3 * ρ_s ^ 2)) • (x : Euc 2))))
  htube_inj : Set.InjOn M_tubed.core
    {x : ClosedD2 | 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ ∧
      ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s}
  hD_tube_disj : ∀ x₁ x₂ : ClosedD2,
    1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    (3 / 8 : ℝ) * ρ_s ≤ ‖(x₂ : Euc 2)‖ → M_tubed.core x₁ ≠ M_tubed.core x₂
  hg_tube_disj : ∀ x₁ x₂ : ClosedD2,
    1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s) → M_tubed.core x₁ ≠ M_tubed.core x₂

set_option maxHeartbeats 2400000 in
/-- **Main Unconditional Theorem**: constructs `SwarmW12UncondMeridianTubing B ε_off` for ANY
`B : SwarmW12PreparedStage3Bundle η_fill P A` and ANY positive tolerances
`ε_off : B.S3.S.κ → Bool → ℝ`! -/
theorem swarmW12_exists_uncondMeridianTubing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (ε_off : B.S3.S.κ → Bool → ℝ) (hε_off : ∀ k b, 0 < ε_off k b) :
    Nonempty (SwarmW12UncondMeridianTubing B ε_off) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let S := B.S3.S
  let pkg := B.S3.pkg
  let setup := B.setup
  let Gfill := setup.Gfill
  let Obs := pkg.bodyObstacle_v4
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  -- Step 1: Closed global obstacle sets (outer collars, corner ball-4s, body+puncture, outer raw meridians, Whitney cores, `bodyObstacle_v4`)
  have hCol_cl : IsClosed (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) :=
    S.outerCollar_lf.isClosed_iUnion fun l => (isCompact_range (S.outerCollar l).isEmbedding.continuous).isClosed
  have hCh_lf : LocallyFinite (fun l : S.κ => (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    pkg.CC.locally_finite.subset fun l =>
      (pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le
  have hCh_cl : IsClosed (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    hCh_lf.isClosed_iUnion fun l =>
      ((isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
        ((pkg.CC.chart l).chart.scaledEmbed_continuousOn (pkg.CC.chart l).scale_four.le)).isClosed
  have hObs_cl : IsClosed Obs := by
    unfold Obs SwarmW07CliffordPackage.bodyObstacle_v4
    refine (P.isClosed_K_union_bdy.union
      ((S.FG'_lf.subset fun i => (S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (S.F' i).core.continuous).isClosed)).union ?_ |>.union ?_
    · refine (S.outerCollar_lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l => ?_
      have hhc : IsCompact outerCollarClosedHalf :=
        (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).isCompact
      exact (hhc.image (S.outerCollar l).isEmbedding.continuous).isClosed
    · refine (pkg.CC.locally_finite.subset fun l => pkg.body_and_puncture_subset_imgBall l).isClosed_iUnion fun l => ?_
      exact ((pkg.lift l).model.toThickened.isCompact_thickening.union
        (isCompact_range (pkg.lift l).punctureCap.disc.framing.continuous)).isClosed
  have hW_cl : IsClosed (⋃ l : S.κ, Set.range (S.whitney l).core) :=
    (S.whitney_lf.subset fun l => (S.whitney l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (S.whitney l).core.continuous).isClosed
  have hBP_cl : IsClosed (⋃ l : S.κ,
      (pkg.lift l).model.toThickened.thickening ∪ Set.range (pkg.lift l).punctureCap.disc.framing) :=
    (pkg.CC.locally_finite.subset fun l => pkg.body_and_puncture_subset_imgBall l).isClosed_iUnion fun l =>
      ((pkg.lift l).model.toThickened.isCompact_thickening.union
        (isCompact_range (pkg.lift l).punctureCap.disc.framing.continuous)).isClosed
  have hOutMer_cl : IsClosed (⋃ lb : S.κ × Bool,
      pkg.rawMeridianFraming lb.1 lb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun lb : S.κ × Bool =>
        pkg.rawMeridianFraming lb.1 lb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
      (swarmW12c_locallyFinite_reindex pkg.CC.locally_finite (f := Prod.fst) fun k =>
        ((Set.finite_singleton (k, false)).union (Set.finite_singleton (k, true))).subset
          fun ⟨l, b⟩ hl => by subst hl; cases b <;> simp).subset fun lb =>
        (Set.image_subset_range _ _).trans (pkg.rawMeridianFraming_subset_imgBall lb.1 lb.2)
    exact hlf.isClosed_iUnion fun lb =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (by cases lb.2 <;> [exact (pkg.lift lb.1).meridianA.framing.continuous;
          exact (pkg.lift lb.1).meridianB.framing.continuous])).isClosed
  -- Step 2: Fiber finiteness for `swarmW12TargetDisc B` and strip-ellipse covers `E_disc i`
  have hFib_fin : ∀ i : ι, {kb : S.κ × Bool | swarmW12TargetDisc B kb = i}.Finite := fun i => by
    have h1 := swarmW04H_finite_arcs_on_disc setup.col i
    have heq : {kb : S.κ × Bool | swarmW12TargetDisc B kb = i} =
        (fun a : setup.col.D.κ × Bool => (B.eκ.symm a.1, a.2)) ''
          {a | pairArcIndex A setup.col.D.pair a = i} := by
      ext ⟨k, b⟩; constructor
      · intro hk; refine ⟨(B.eκ k, b), ?_, by simp⟩
        exact (swarmW12_targetDisc_eq_pairArcIndex B (k, b)).symm.trans hk
      · rintro ⟨⟨k', b'⟩, ha, he⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        change swarmW12TargetDisc B (B.eκ.symm k', b') = i
        rw [swarmW12_targetDisc_eq_pairArcIndex, Equiv.apply_symm_apply]; exact ha
    rw [heq]; exact h1.image _
  have hE_ex : ∀ i : ι, ∃ (N : ℕ) (E : Fin N → EmbeddedDisc2D),
      (∀ r_idx, (E r_idx).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint (E r₁).disc (E r₂).disc) ∧
      (∀ r_idx, ∃ k' side, pairArcIndex A setup.col.D.pair (k', side) = i ∧
        (E r_idx).disc ⊆ swarmW04HStripDiffeo setup.col k' side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + setup.δ_s k' side ∧ |w 1| ≤ setup.δ_s k' side}) ∧
      (∀ u : ClosedD2, (S.F' i).core u ∈ (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) →
        ∃ r_idx, u.1 ∈ (E r_idx).disc) := fun i => by
    obtain ⟨N, E, hsub, hpw, hrect, hcov⟩ :=
      swarmW10_stripEllipses_of_collarData setup.col setup.δ_s
        setup.hδ_s_pos setup.hδ_s_lt setup.hr_1 setup.hr_2 i
    refine ⟨N, E, hsub, hpw, hrect, fun u hu => hcov u ?_⟩
    rw [← B.hcoreF i]
    obtain ⟨l, hl⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨B.eκ l, by rwa [← B.houterCollar_eq l]⟩
  choose N_disc E_disc hE_sub hE_pw hE_rect hE_cov using hE_ex
  -- Step 3: Canonical unique sheet hit `y_hit kb` for every raw meridian `(k, b)` (outside all strip ellipses!)
  have hHit_ex : ∀ kb : S.κ × Bool, ∃ y_hit : ClosedD2,
      (swarmW12RawMerDisc B kb).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (S.F' (swarmW12TargetDisc B kb)).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (swarmW12RawMerDisc B kb))
        (discCoreMap4D (S.F' (swarmW12TargetDisc B kb))) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP S (swarmW12TargetDisc B kb) ∧
      (∀ r_idx : Fin (N_disc (swarmW12TargetDisc B kb)), y_hit.1 ∉ (E_disc _ r_idx).disc) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
        (swarmW12RawMerDisc B kb).framing p ∉ stage3WhitneyObstacle P S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), (swarmW12RawMerDisc B kb).core x = (S.F' j).core y →
        j = swarmW12TargetDisc B kb ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) ∧
      Function.Injective (swarmW12RawMerDisc B kb).framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmW12RawMerDisc B kb).extMap (handleToEuc4 p)) ∘
          (swarmW12RawMerDisc B kb).extMap) (handleToEuc4 p))) := by
    rintro ⟨k, b⟩
    have hL_eq : pkg.lift k = pkg.CC.cliffordModel k := pkg.lift_eq_canonical k
    cases b
    · -- A-meridian (`false`, hitting `secondDisc k`)
      obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianA_unique_sheet_hit pkg.CC k
      have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
          (pkg.CC.cliffordModel k).meridianA.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs => by
        have hcl4 : swarmModelMeridianA.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
          h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)
        exact hp ((swarmModelMeridianA_framing_mem_planes_iff p).mp (pkg.CC.clean k _ hcl4 hobs))
      have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
        by_contra hne
        exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne
          (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
      subst hx0
      have hmem_img : ∀ p : StandardHandle,
          (pkg.CC.cliffordModel k).meridianA.framing p ∈ (pkg.CC.chart k).chart.imgBall := fun p =>
        (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
          (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianA_in_ball2 ⟨p, rfl⟩))
      have hy_open : y_hit.1 ∈ OpenD2 := by
        by_contra hnot
        exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
          (hhit ▸ hmem_img (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
          (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
      have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).secondDisc := by
        rintro ⟨hy_cl, l, v, hne, hEq⟩
        obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
        exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
      have hy_notE : ∀ r_idx, y_hit.1 ∉ (E_disc (S.whitneyPair k).secondDisc r_idx).disc := by
        intro r_idx hmem
        obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).secondDisc r_idx
        have hyA_eq : (A.F (setup.col.D.pair (B.eκ k)).secondDisc).core y_hit =
            (setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed (euc2ProdToEuc4 (0, swarmMeridianNormalA)) := by
          rw [← B.hpair_snd k, ← B.hcoreF, ← hhit, ← B.hchart_eq k]
          change (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
          congr 1; rw [swarmModelMeridianA_core_apply]; simp [swarmDiskShift2D]
        exact setup.meridianA_hit_not_mem_stripBox (B.eκ k) hyA_eq k' side
          (hidx.trans (B.hpair_snd k)) (hrect hmem)
      have hinj_A : Function.Injective (pkg.lift k).meridianA.framing := pkg.meridianA_framing_injective k
      have hbij_A : ∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((pkg.CC.cliffordModel k).meridianA.extMap (handleToEuc4 p)) ∘
            (pkg.CC.cliffordModel k).meridianA.extMap) (handleToEuc4 p)) :=
        swarmLift_meridianA_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
          (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)
      have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
          L = pkg.CC.cliffordModel k →
          L.meridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).secondDisc).core y_hit ∧
          IsManifoldTransverseAt 4 (discCoreMap4D L.meridianA)
            (discCoreMap4D (S.F' (S.whitneyPair k).secondDisc)) 0 y_hit.1 ∧
          (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianA.framing p ∉ stage3WhitneyObstacle P S.F') ∧
          (∀ l u v, L.meridianA.core u = (S.F' l).core v →
            l = (S.whitneyPair k).secondDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (L.meridianA.extMap (handleToEuc4 p)) ∘ L.meridianA.extMap) (handleToEuc4 p))) := by
        rintro L rfl; exact ⟨hhit, htr, hoff, huniq, hbij_A⟩
      obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) hL_eq
      refine ⟨y_hit, h1, h2, hy_open, hy_notDP, hy_notE, h6, h7, hinj_A, h9⟩
    · -- B-meridian (`true`, hitting `firstDisc k`)
      obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianB_unique_sheet_hit pkg.CC k
      have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
          (pkg.CC.cliffordModel k).meridianB.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs => by
        have hcl4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
          h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)
        exact hp ((swarmModelMeridianB_framing_mem_planes_iff p).mp (pkg.CC.clean k _ hcl4 hobs))
      have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
        by_contra hne
        exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne
          (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
      subst hx0
      have hmem_img : ∀ p : StandardHandle,
          (pkg.CC.cliffordModel k).meridianB.framing p ∈ (pkg.CC.chart k).chart.imgBall := fun p =>
        (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
          (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianB_in_ball2 ⟨p, rfl⟩))
      have hy_open : y_hit.1 ∈ OpenD2 := by
        by_contra hnot
        exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
          (hhit ▸ hmem_img (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
          (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
      have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).firstDisc := by
        rintro ⟨hy_cl, l, v, hne, hEq⟩
        obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
        exact hne (Prod.ext hl (hv.trans (Subtype.ext rfl)))
      have hy_notE : ∀ r_idx, y_hit.1 ∉ (E_disc (S.whitneyPair k).firstDisc r_idx).disc := by
        intro r_idx hmem
        obtain ⟨k', side, hidx, hrect⟩ := hE_rect (S.whitneyPair k).firstDisc r_idx
        have hyB_eq : (A.F (setup.col.D.pair (B.eκ k)).firstDisc).core y_hit =
            (setup.itemC (B.eκ k)).cornerChart.chart.scaledEmbed (euc2ProdToEuc4 (swarmMeridianNormalB, 0)) := by
          rw [← B.hpair_fst k, ← B.hcoreF, ← hhit, ← B.hchart_eq k]
          change (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
          congr 1; rw [swarmModelMeridianB_core_apply]; simp [swarmDiskShift2D]
        exact setup.meridianB_hit_not_mem_stripBox (B.eκ k) hyB_eq k' side
          (hidx.trans (B.hpair_fst k)) (hrect hmem)
      have hinj_B : Function.Injective (pkg.lift k).meridianB.framing := pkg.meridianB_framing_injective k
      have hbij_B : ∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((pkg.CC.cliffordModel k).meridianB.extMap (handleToEuc4 p)) ∘
            (pkg.CC.cliffordModel k).meridianB.extMap) (handleToEuc4 p)) :=
        swarmLift_meridianB_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
          (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)
      have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
          L = pkg.CC.cliffordModel k →
          L.meridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).firstDisc).core y_hit ∧
          IsManifoldTransverseAt 4 (discCoreMap4D L.meridianB)
            (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc)) 0 y_hit.1 ∧
          (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianB.framing p ∉ stage3WhitneyObstacle P S.F') ∧
          (∀ l u v, L.meridianB.core u = (S.F' l).core v →
            l = (S.whitneyPair k).firstDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (L.meridianB.extMap (handleToEuc4 p)) ∘ L.meridianB.extMap) (handleToEuc4 p))) := by
        rintro L rfl; exact ⟨hhit, htr, hoff, huniq, hbij_B⟩
      obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) hL_eq
      refine ⟨y_hit, h1, h2, hy_open, hy_notDP, hy_notE, h6, h7, hinj_B, h9⟩
  choose y_hit hy_eq hy_tr hy_open hy_notDP hy_notE hy_off0 hy_uniq hy_inj hy_bij using hHit_ex
  -- Step 4: Dual-sphere `A.G i` clearances, `G–G` core transversality, stability & fine-filling upgrade margins
  have hG_disj_col : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l
    rw [B.houterCollar_eq l, Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨p, hp⟩
    have hN : (A.G i).core u ∈ setup.C.F.N (B.eκ l) := by
      rw [← hp]
      have hc : (setup.col.outerCollar (B.eκ l)).collarMap p = (setup.itemR (B.eκ l)).collarExt (handleToEuc4 p.1) :=
        ((setup.itemR (B.eκ l)).collarExt_eq p).symm
      rw [hc]
      exact interior_subset ((setup.itemR (B.eκ l)).collarExt_sub_N
        ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
    exact Set.disjoint_left.mp (setup.C.F.N_avoid (B.eκ l)) hN (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hG_disj_ch : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l
    exact ((pkg.CC.avoids_G l i).mono_left
      ((pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (pkg.CC.chart l).scale_four.le)).symm.mono_left
      (by rw [B.hG_eq])
  have hG_av_Obs : ∀ (i : ι) (y : SphereS2), y ≠ Gfill.u₀ i → (A.G i).core y ∉ Obs := fun i y hy hobs => by
    rcases hobs with (hSt | hCol) | hBP
    · rcases hSt with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨y, rfl⟩) hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨y, rfl⟩) hj
      · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs
        rw [B.hcoreF j] at hx
        by_cases hji : j = i
        · subst hji; exact hy (A.diag_unique j x (Gfill.x₀ j) y (Gfill.u₀ j) hx (Gfill.hit₀ j)).2
        · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨x, hx⟩ ⟨y, rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩
        (mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hl⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      have h4 : (A.G i).core y ∈ (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
        Set.image_mono h24 (hl.elim (fun h => (pkg.lift l).body_in_ball2 h)
          (fun h => (pkg.lift l).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (hG_disj_ch i) ⟨y, rfl⟩ (mem_iUnion.mpr ⟨l, h4⟩)
  have hG_ne_tr : ∀ (i j : ι), i ≠ j → ∀ (y₁ y₂ : SphereS2), (A.G i).core y₁ = (A.G j).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G j) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i j hij y₁ y₂ hEq => by
      rcases (A.GG_ne_balanced i j hij).2.1 (y₁, y₂) hEq with h | h <;> simp [h]
  have hG_self_tr : ∀ (i : ι) (y₁ y₂ : SphereS2), y₁ ≠ y₂ → (A.G i).core y₁ = (A.G i).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G i) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i y₁ y₂ hne hEq => by
      rcases (A.GG_self_balanced i).2.1 (y₁, y₂) ⟨hne, hEq⟩ with h | h <;> simp [h]
  have hG_sm_fine : ∀ i : ι, HasControlDiameter r (swarmW12FineFillRadius η_fill)
      (Set.range (A.G i).framing) := fun i =>
    hasControlDiameter_mono_radius (swarmW12_casson_le_fine η_fill) (A.G_small i)
  -- Core filling upgrade margins for every `(i, j, p)` (`i ≠ j`) and `(i, p)` (`i = j`)
  have hUp_ne := fun (i j : ι) (hij : i ≠ j)
      (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G j)
      (hG_sm_fine i) (hG_sm_fine j) (Gfill.u₀ i) (Gfill.u₀ j)
      p.1.1 (Gfill.inv_ne i j hij p).1.1 p.1.2 (Gfill.inv_ne i j hij p).1.2
      p.2 (Gfill.inv_ne i j hij p).2
      (Gfill.ne_avoid_pole i j hij p).1 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).1
      (Gfill.ne_avoid_pole i j hij p).2 (Gfill.ne_avoid_pole i j hij (Gfill.inv_ne i j hij p)).2
      (hG_av_Obs i) (hG_av_Obs j)
      (setup.D_ne_fine i j hij p) (setup.D_ne_fine_bdy i j hij p)
      (B.hZfine_disj_bodyObs.mono_left (setup.D_ne_fine_sub i j hij p))
      (setup.D_ne_fine_sm i j hij p)
  choose δpt_ne δv_ne hδpt_ne_pos hδv_ne_pos hUp_ne_spec using hUp_ne
  have hUp_self := fun (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G i)
      (hG_sm_fine i) (hG_sm_fine i) (Gfill.u₀ i) (Gfill.u₀ i)
      p.1.1 (Gfill.inv_self i p).1.1 p.1.2 (Gfill.inv_self i p).1.2
      p.2.2 (Gfill.inv_self i p).2.2
      (Gfill.self_avoid_pole i p).1 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).1
      (Gfill.self_avoid_pole i p).2 (Gfill.self_avoid_pole i (Gfill.inv_self i p)).2
      (hG_av_Obs i) (hG_av_Obs i)
      (setup.D_self_fine i p) (setup.D_self_fine_bdy i p)
      (B.hZfine_disj_bodyObs.mono_left (setup.D_self_fine_sub i p))
      (setup.D_self_fine_sm i p)
  choose δpt_self δv_self hδpt_self_pos hδv_self_pos hUp_self_spec using hUp_self
  -- Per-pair finiteness & `δ_pt` margin (combines upgrade proximity + pole separation `/ 4`)
  have hSne_fin : ∀ (i j : ι), i ≠ j →
      {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}.Finite := fun i j hij =>
    (swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij)
      zero_lt_one).1
  have hSself_fin : ∀ i : ι,
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}.Finite := fun i =>
    (swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) zero_lt_one).1
  have hPair_ne_ex : ∀ (i j : ι) (hij : i ≠ j),
      ∃ (δ_pt ε_s δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < ε_s ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2},
          δ_pt ≤ δpt_ne i j hij p ∧ δ_v ≤ δv_ne i j hij p ∧
          δ_p ≤ dist p.1.1 (Gfill.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (Gfill.u₀ j) / 2) ∧
        δ_pt ≤ δ_p / 2 ∧
        ∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε_s → ‖v₂.1‖ < ε_s →
          ∃ e : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} ≃
              {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G j).parallelPushoff v₂ q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
                (fun u => (A.G j).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G j) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro i j hij
    let _ : Fintype {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} :=
      (hSne_fin i j hij).fintype
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := swarmW12c_finset_fold_min_pos 1
      (fun p => min (dist p.1.1 (Gfill.u₀ i) / 2) (dist p.1.2 (Gfill.u₀ j) / 2)) zero_lt_one
      (fun p => lt_min (half_pos (dist_pos.mpr (Gfill.ne_avoid_pole i j hij p).1))
        (half_pos (dist_pos.mpr (Gfill.ne_avoid_pole i j hij p).2)))
    obtain ⟨δ_pt, hδpt_pos, hδpt_p, hδpt_le⟩ := swarmW12c_finset_fold_min_pos (δ_p / 2)
      (δpt_ne i j hij) (half_pos hδp_pos) (hδpt_ne_pos i j hij)
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := swarmW12c_finset_fold_min_pos 1
      (δv_ne i j hij) zero_lt_one (hδv_ne_pos i j hij)
    obtain ⟨_, ε_s, hεs_pos, _, hstab⟩ :=
      swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij) hδpt_pos
    exact ⟨δ_pt, ε_s, δ_v, δ_p, hδpt_pos, hεs_pos, hδv_pos, hδp_pos,
      fun p => ⟨hδpt_le p, hδv_le p, (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _)⟩,
      hδpt_p, hstab⟩
  choose δpt_ij εs_ij δv_ij δp_ij hδpt_ij hεs_ij hδv_ij hδp_ij hbd_ij hpt_p_ij hstab_ij using hPair_ne_ex
  have hPair_self_ex : ∀ i : ι,
      ∃ (δ_pt ε_s δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < ε_s ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2},
          δ_pt ≤ δpt_self i p ∧ δ_v ≤ δv_self i p ∧
          δ_p ≤ dist p.1.1 (Gfill.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (Gfill.u₀ i) / 2) ∧
        δ_pt ≤ δ_p / 2 ∧
        (∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε_s → ‖v₂.1‖ < ε_s → v₁ ≠ v₂ →
          ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
              {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G i).parallelPushoff v₂ q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G i) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
        (∀ v : ClosedD2, ‖v.1‖ < ε_s →
          ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (A.G i).parallelPushoff v q.1 = (A.G i).parallelPushoff v q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v.1))
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G i) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := by
    intro i
    let _ : Fintype {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} :=
      (hSself_fin i).fintype
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := swarmW12c_finset_fold_min_pos 1
      (fun p => min (dist p.1.1 (Gfill.u₀ i) / 2) (dist p.1.2 (Gfill.u₀ i) / 2)) zero_lt_one
      (fun p => lt_min (half_pos (dist_pos.mpr (Gfill.self_avoid_pole i p).1))
        (half_pos (dist_pos.mpr (Gfill.self_avoid_pole i p).2)))
    obtain ⟨δ_pt, hδpt_pos, hδpt_p, hδpt_le⟩ := swarmW12c_finset_fold_min_pos (δ_p / 2)
      (δpt_self i) (half_pos hδp_pos) (hδpt_self_pos i)
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := swarmW12c_finset_fold_min_pos 1
      (δv_self i) zero_lt_one (hδv_self_pos i)
    obtain ⟨_, ε_s, hεs_pos, _, hstab_diff, hstab_same⟩ :=
      swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) hδpt_pos
    exact ⟨δ_pt, ε_s, δ_v, δ_p, hδpt_pos, hεs_pos, hδv_pos, hδp_pos,
      fun p => ⟨hδpt_le p, hδv_le p, (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _)⟩,
      hδpt_p, hstab_diff, hstab_same⟩
  choose δpt_ii εs_ii δv_ii δp_ii hδpt_ii hεs_ii hδv_ii hδp_ii hbd_ii hpt_p_ii
    hstab_ii_diff hstab_ii_same using hPair_self_ex
  -- Step 5: Per-disc uniform tolerance `(δ_pole i, δ_pt i, ε_disc i)` and pre-chosen pairwise-distinct pushoffs
  let J_G : ι → Set ι := fun i =>
    {j : ι | j ≠ i ∧ (Set.range (A.G i).framing ∩ Set.range (A.G j).framing).Nonempty}
  have hJG_fin : ∀ i, (J_G i).Finite := fun i =>
    ((A.FG_lf.subset fun j => Set.subset_union_right).finite_nonempty_inter_compact
      (isCompact_range (A.G i).framing.continuous)).subset fun j hj => by
        change (Set.range (A.G j).framing ∩ Set.range (A.G i).framing).Nonempty
        rw [Set.inter_comm]; exact hj.2
  have hDisc_tol : ∀ i : ι, ∃ (δ_pole δ_pt ε_d : ℝ),
      0 < δ_pole ∧ 0 < δ_pt ∧ 0 < ε_d ∧ ε_d ≤ 1 / 4 ∧
      δ_pole ≤ δp_ii i ∧ δ_pt ≤ δpt_ii i ∧ δ_pt ≤ δ_pole / 2 ∧
      ε_d ≤ εs_ii i ∧ ε_d ≤ δv_ii i ∧
      (∀ (j : ι) (hj : j ∈ J_G i),
        δ_pole ≤ min (δp_ij i j hj.1.symm) (δp_ij j i hj.1) ∧
        δ_pt ≤ min (δpt_ij i j hj.1.symm) (δpt_ij j i hj.1) ∧
        ε_d ≤ min (min (εs_ij i j hj.1.symm) (εs_ij j i hj.1))
          (min (δv_ij i j hj.1.symm) (δv_ij j i hj.1))) ∧
      (∀ kb : S.κ × Bool, swarmW12TargetDisc B kb = i → ε_d ≤ ε_off kb.1 kb.2) ∧
      (∀ (y : SphereS2) (w : ClosedD2), ‖w.1‖ ≤ ε_d →
        (A.G i).framing (y, w) ∉
          (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
          (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) ∪
          (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core)) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ε_d →
        ∃ (x_v : ClosedD2) (u_v : SphereS2),
          (S.F' i).core x_v = (A.G i).parallelPushoff v u_v ∧
          dist x_v (Gfill.x₀ i) < δ_pt ∧ dist u_v (Gfill.u₀ i) < δ_pt ∧
          x_v.1 ∈ OpenD2 ∧ x_v.1 ∉ swarmW07SheetDP S i ∧
          (∀ r_idx : Fin (N_disc i), x_v.1 ∉ (E_disc i r_idx).disc) ∧
          (∀ kb : S.κ × Bool, swarmW12TargetDisc B kb = i → x_v.1 ≠ (y_hit kb).1) ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
            (fun u => (A.G i).extMap (sphereLocalParam4D u_v u, v.1))
            x_v.1 (sphereLocalCoord4D u_v) ≠ 0 ∧
          (∀ x u, (S.F' i).core x = (A.G i).parallelPushoff v u → x = x_v ∧ u = u_v)) ∧
      (∀ v₁ v₂ : ClosedD2, ∀ u₁ u₂ : SphereS2, ‖v₁.1‖ < ε_d → ‖v₂.1‖ < ε_d →
        dist u₁ (Gfill.u₀ i) < δ_pt → dist u₂ (Gfill.u₀ i) < δ_pt → v₁ ≠ v₂ →
        (A.G i).parallelPushoff v₁ u₁ ≠ (A.G i).parallelPushoff v₂ u₂) := by
    intro i
    let _ : Fintype (J_G i) := (hJG_fin i).fintype
    let _ : Fintype {kb : S.κ × Bool | swarmW12TargetDisc B kb = i} := (hFib_fin i).fintype
    obtain ⟨δ_inj, ε_inj, hδinj_pos, hεinj_pos, _, hinj_G⟩ := sphere_framing_uniform_local_inj (A.G i)
    obtain ⟨δ_pole, hδp_pos, hδp_ii, hδp_J⟩ := swarmW12c_finset_fold_min_pos (δp_ii i)
      (fun j : J_G i => min (δp_ij i j.1 j.2.1.symm) (δp_ij j.1 i j.2.1))
      (hδp_ii i) (fun j => lt_min (hδp_ij i j.1 j.2.1.symm) (hδp_ij j.1 i j.2.1))
    -- Open safe ball around `(Gfill.x₀ i).1` in `OpenD2 \ (DP ∪ ⋃ E_disc ∪ {y_hit})`
    have hx0_open : (Gfill.x₀ i).1 ∈ OpenD2 := by
      by_contra hnot
      exact Set.disjoint_left.mp (A.G_disj_bdy i i)
        ((A.G i).range_core_subset ⟨Gfill.u₀ i, (Gfill.hit₀ i).symm⟩)
        (swarmW03_core_mem_boundary_of_not_open (A.F i) (Gfill.x₀ i) hnot)
    have hx0_notDP : (Gfill.x₀ i).1 ∉ swarmW07SheetDP S i := by
      rintro ⟨hx_cl, l, y, hne, hEq⟩
      rw [B.hcoreF i, B.hcoreF l] at hEq
      have hsub : (⟨(Gfill.x₀ i).1, hx_cl⟩ : ClosedD2) = Gfill.x₀ i := rfl
      rw [hsub] at hEq
      exact A.no_triple (Sum.inl (i, Gfill.x₀ i)) (Sum.inl (l, y)) (Sum.inr (i, Gfill.u₀ i))
        (fun h => hne (Sum.inl_injective h).symm)
        (by intro h; cases h) (by intro h; cases h) hEq (Gfill.hit₀ i)
    have hx0_notE : ∀ r_idx : Fin (N_disc i), (Gfill.x₀ i).1 ∉ (E_disc i r_idx).disc := by
      intro r_idx hmem
      obtain ⟨k', side, hidx, hrect⟩ := hE_rect i r_idx
      have hraw : (Gfill.x₀ (pairArcIndex A setup.col.D.pair (k', side))).1 ∉
          swarmW04HStripDiffeo setup.col k' side ''
            {w : Euc 2 | |w 0| ≤ 1 / 4 + setup.δ_s k' side ∧ |w 1| ≤ setup.δ_s k' side} :=
        setup.hδ_s_avoid_dual_raw k' side
      rw [hidx] at hraw
      exact hraw (hrect hmem)
    have hx0_notY : ∀ kb : S.κ × Bool, swarmW12TargetDisc B kb = i →
        (Gfill.x₀ i).1 ≠ (y_hit kb).1 := fun kb hkb hEq => by
      have hm : (A.G i).core (Gfill.u₀ i) ∈ (pkg.CC.chart kb.1).chart.imgBall := by
        rw [← Gfill.hit₀ i, ← B.hcoreF i, show Gfill.x₀ i = y_hit kb from Subtype.ext hEq,
          ← hkb, ← hy_eq kb]
        rcases kb with ⟨k_b, _ | _⟩
        · exact pkg.rawMeridianFraming_subset_imgBall k_b false
            ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        · exact pkg.rawMeridianFraming_subset_imgBall k_b true
            ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact Set.disjoint_left.mp (pkg.CC.avoids_G kb.1 i) hm (by rw [B.hG_eq]; exact ⟨Gfill.u₀ i, rfl⟩)
    let badX : Set (Euc 2) :=
      swarmW07SheetDP S i ∪ (⋃ r_idx : Fin (N_disc i), (E_disc i r_idx).disc) ∪
        ((fun kb => (y_hit kb).1) '' {kb : S.κ × Bool | swarmW12TargetDisc B kb = i})
    have hbadX_cl : IsClosed badX :=
      ((swarmW07_F'_doublePoints_finite S i).isClosed.union
        (isClosed_iUnion_of_finite fun r_idx =>
          ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
            ((E_disc i r_idx).cd_φ.continuousOn.mono
              (Metric.closedBall_subset_ball (by norm_num)))).isClosed)).union
        ((hFib_fin i).image _).isClosed
    have hx0_safe : (Gfill.x₀ i).1 ∈ OpenD2 ∩ badXᶜ :=
      ⟨hx0_open, fun h => by
        rcases h with (h | h) | ⟨kb, hkb, hEq⟩
        · exact hx0_notDP h
        · obtain ⟨r_idx, hr⟩ := mem_iUnion.mp h; exact hx0_notE r_idx hr
        · exact hx0_notY kb hkb hEq.symm⟩
    obtain ⟨δ_x, hδx_pos, hδx_sub⟩ :=
      Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hbadX_cl.isOpen_compl) _ hx0_safe
    let δpt_base : ℝ := min (min (δpt_ii i) (δ_pole / 2)) (min (δ_inj / 2) δ_x)
    have hδpt_b : 0 < δpt_base :=
      lt_min (lt_min (hδpt_ii i) (half_pos hδp_pos)) (lt_min (half_pos hδinj_pos) hδx_pos)
    obtain ⟨δ_pt, hδpt_pos, hδpt_base, hδpt_J⟩ := swarmW12c_finset_fold_min_pos δpt_base
      (fun j : J_G i => min (δpt_ij i j.1 j.2.1.symm) (δpt_ij j.1 i j.2.1))
      hδpt_b (fun j => lt_min (hδpt_ij i j.1 j.2.1.symm) (hδpt_ij j.1 i j.2.1))
    -- Uniqueness & proximity tolerance for `S.F' i` vs `A.G i`
    have hhit_Fi : (S.F' i).core (Gfill.x₀ i) = (A.G i).core (Gfill.u₀ i) := by
      rw [B.hcoreF i]; exact Gfill.hit₀ i
    have huniq_Fi : ∀ x u, (S.F' i).core x = (A.G i).core u → x = Gfill.x₀ i ∧ u = Gfill.u₀ i :=
      fun x u h => A.diag_unique i x (Gfill.x₀ i) u (Gfill.u₀ i) (B.hcoreF i ▸ h) (Gfill.hit₀ i)
    have htr_Fi : manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
        (sphereLocalCoreMap4D (A.G i) (Gfill.u₀ i)) (Gfill.x₀ i).1 (sphereLocalCoord4D (Gfill.u₀ i)) ≠ 0 := by
      rw [B.hcoreMapF i]; exact A.FG_transv i i (Gfill.x₀ i) (Gfill.u₀ i) (Gfill.hit₀ i)
    obtain ⟨ε_u, hεu_pos, _, hεu_spec⟩ :=
      swarmW12_disc_sphere_constPushoff_unique_near P.orient (S.F' i) (A.G i) (A.G_bij i)
        (A.G_disj_bdy i i) hhit_Fi huniq_Fi htr_Fi hδpt_pos
    -- Avoidance thickening tolerance for `(A.G i).framing`
    let Z_av : Set M :=
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
      (⋃ l : S.κ, (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) ∪
      (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core)
    have hZav_cl : IsClosed Z_av :=
      (hCol_cl.union hCh_cl).union
        (((S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
          Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (S.F' l.1).core.continuous).isClosed)
    have hZav_disj : ∀ y : SphereS2, y ∈ (Set.univ : Set SphereS2) → (A.G i).core y ∉ Z_av := fun y _ h => by
      rcases h with (h | h) | h
      · exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩ h
      · exact Set.disjoint_left.mp (hG_disj_ch i) ⟨y, rfl⟩ h
      · obtain ⟨⟨l, hli⟩, x, hx⟩ := mem_iUnion.mp h
        exact Set.disjoint_left.mp (A.off_diag l i hli) ⟨x, B.hcoreF l ▸ hx⟩ ⟨y, rfl⟩
    obtain ⟨ε_cl, hεcl_pos, _, hεcl_spec⟩ :=
      swarmW10_sphere_exists_thin_avoid (A.G i) isCompact_univ hZav_cl hZav_disj
    let ε_base : ℝ := min (min (1 / 4) (min ε_u ε_inj)) (min ε_cl (min (εs_ii i) (δv_ii i)))
    have hεb_pos : 0 < ε_base :=
      lt_min (lt_min (by norm_num) (lt_min hεu_pos hεinj_pos))
        (lt_min hεcl_pos (lt_min (hεs_ii i) (hδv_ii i)))
    obtain ⟨ε_1, hε1_pos, hε1_b, hε1_J⟩ := swarmW12c_finset_fold_min_pos ε_base
      (fun j : J_G i => min (min (εs_ij i j.1 j.2.1.symm) (εs_ij j.1 i j.2.1))
        (min (δv_ij i j.1 j.2.1.symm) (δv_ij j.1 i j.2.1)))
      hεb_pos (fun j => lt_min (lt_min (hεs_ij i j.1 j.2.1.symm) (hεs_ij j.1 i j.2.1))
        (lt_min (hδv_ij i j.1 j.2.1.symm) (hδv_ij j.1 i j.2.1)))
    obtain ⟨ε_d, hεd_pos, hεd_1, hεd_off⟩ := swarmW12c_finset_fold_min_pos ε_1
      (fun kb : {kb : S.κ × Bool | swarmW12TargetDisc B kb = i} => ε_off kb.1.1 kb.1.2)
      hε1_pos (fun kb => hε_off kb.1.1 kb.1.2)
    have hεd_b : ε_d ≤ ε_base := hεd_1.trans hε1_b
    refine ⟨δ_pole, δ_pt, ε_d, hδp_pos, hδpt_pos, hεd_pos,
      hεd_b.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδp_ii,
      hδpt_base.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδpt_base.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hεd_b.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hεd_b.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      fun j hj => ⟨hδp_J ⟨j, hj⟩, hδpt_J ⟨j, hj⟩, hεd_1.trans (hε1_J ⟨j, hj⟩)⟩,
      fun kb hkb => hεd_off ⟨kb, hkb⟩,
      fun y w hw => hεcl_spec y trivial w (hw.trans (hεd_b.trans ((min_le_right _ _).trans (min_le_left _ _)))),
      fun v hv => ?_, fun v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁ hu₂ hne hEq => ?_⟩
    · obtain ⟨x_v, u_v, hhit, hdx, hdu, htr, huniq⟩ :=
        hεu_spec v (lt_of_lt_of_le hv (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hxs : x_v.1 ∈ OpenD2 ∩ badXᶜ := hδx_sub (Metric.mem_ball.mpr <|
        lt_of_lt_of_le (show dist x_v.1 (Gfill.x₀ i).1 < δ_pt from hdx)
          (hδpt_base.trans ((min_le_right _ _).trans (min_le_right _ _))))
      exact ⟨x_v, u_v, hhit, hdx, hdu, hxs.1, fun h => hxs.2 (Or.inl (Or.inl h)),
        fun r_idx h => hxs.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))),
        fun kb hkb h => hxs.2 (Or.inr ⟨kb, hkb, h.symm⟩), htr, huniq⟩
    · have hu_lt : ‖u₁.1 - u₂.1‖ < δ_inj := by
        rw [← dist_eq_norm]
        change dist u₁ u₂ < δ_inj
        have ht := dist_triangle u₁ (Gfill.u₀ i) u₂
        rw [dist_comm (Gfill.u₀ i) u₂] at ht
        have hle : δ_pt ≤ δ_inj / 2 := hδpt_base.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      exact hinj_G u₁ u₂ v₁.1 v₂.1 hu_lt
        (lt_of_lt_of_le hv₁ (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le hv₂ (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (Or.inr (fun h => hne (Subtype.ext h)))
        (by rw [(A.G i).extMap_eq u₁ v₁, (A.G i).extMap_eq u₂ v₂]; exact hEq)
  choose δ_pole δ_pt ε_d hδpole_pos hδpt_pos hεd_pos hεd_14
    hδp_le_ii hδpt_le_ii hδpt_le_p2 hεd_le_εii hεd_le_vii
    hJ_bounds hεd_le_off hεd_avoid hεd_uniq hεd_loc_inj using hDisc_tol
  -- Pre-choose pairwise-distinct nonzero offsets `off_kb kb`, framed pushoffs `g_push kb`, and hits `(x_end kb, u_g kb)`
  let idxInFib : ∀ kb : S.κ × Bool, ℕ := fun kb =>
    let i := swarmW12TargetDisc B kb
    let _ : Fintype {x : S.κ × Bool | swarmW12TargetDisc B x = i} := (hFib_fin i).fintype
    (Fintype.equivFin {x : S.κ × Bool | swarmW12TargetDisc B x = i} ⟨kb, rfl⟩).1
  let cardFib : ι → ℕ := fun i =>
    let _ : Fintype {x : S.κ × Bool | swarmW12TargetDisc B x = i} := (hFib_fin i).fintype
    Fintype.card {x : S.κ × Bool | swarmW12TargetDisc B x = i}
  let r_off : S.κ × Bool → ℝ := fun kb =>
    let i := swarmW12TargetDisc B kb
    ((idxInFib kb + 1 : ℕ) : ℝ) / (2 * ((cardFib i + 1 : ℕ) : ℝ)) * ε_d i
  have hr_off_pos : ∀ kb, 0 < r_off kb := fun kb => by
    dsimp only [r_off]; positivity [hεd_pos (swarmW12TargetDisc B kb)]
  have hr_off_lt : ∀ kb, r_off kb < ε_d (swarmW12TargetDisc B kb) / 2 := fun kb => by
    let i := swarmW12TargetDisc B kb
    let _ : Fintype {x : S.κ × Bool | swarmW12TargetDisc B x = i} := (hFib_fin i).fintype
    have hlt_n : idxInFib kb < cardFib i :=
      (Fintype.equivFin {x : S.κ × Bool | swarmW12TargetDisc B x = i} ⟨kb, rfl⟩).2
    have hlt_r : ((idxInFib kb + 1 : ℕ) : ℝ) < ((cardFib i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hlt_n
    have hden_pos : (0 : ℝ) < 2 * ((cardFib i + 1 : ℕ) : ℝ) := by positivity
    have hfrac : ((idxInFib kb + 1 : ℕ) : ℝ) / (2 * ((cardFib i + 1 : ℕ) : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
    dsimp only [r_off]
    have := mul_lt_mul_of_pos_right hfrac (hεd_pos i)
    linarith
  have hr_off_inj : ∀ kb₁ kb₂, swarmW12TargetDisc B kb₁ = swarmW12TargetDisc B kb₂ →
      r_off kb₁ = r_off kb₂ → kb₁ = kb₂ := by
    intro kb₁ kb₂ hi heq
    set i := swarmW12TargetDisc B kb₁
    have hεne : ε_d i ≠ 0 := (hεd_pos i).ne'
    have hden : (2 * ((cardFib i + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    dsimp only [r_off] at heq; rw [← hi] at heq
    have h1 := mul_right_cancel₀ hεne heq
    have h2 : ((idxInFib kb₁ + 1 : ℕ) : ℝ) = ((idxInFib kb₂ + 1 : ℕ) : ℝ) :=
      (div_left_inj' hden).mp h1
    have h3 : idxInFib kb₁ = idxInFib kb₂ := Nat.succ.inj (by exact_mod_cast h2)
    let _ : Fintype {x : S.κ × Bool | swarmW12TargetDisc B x = i} := (hFib_fin i).fintype
    have hidx_eq : ∀ (a b : ι) (hab : a = b) (kb : S.κ × Bool) (h : swarmW12TargetDisc B kb = a),
        let _ : Fintype {x : S.κ × Bool | swarmW12TargetDisc B x = a} := (hFib_fin a).fintype
        let _ : Fintype {x : S.κ × Bool | swarmW12TargetDisc B x = b} := (hFib_fin b).fintype
        ((Fintype.equivFin {x : S.κ × Bool | swarmW12TargetDisc B x = a}) ⟨kb, h⟩).1 =
        ((Fintype.equivFin {x : S.κ × Bool | swarmW12TargetDisc B x = b}) ⟨kb, h.trans hab⟩).1 :=
      fun a b hab kb h => by subst hab; rfl
    have hev : (Fintype.equivFin {x : S.κ × Bool | swarmW12TargetDisc B x = i}) ⟨kb₁, rfl⟩ =
        (Fintype.equivFin {x : S.κ × Bool | swarmW12TargetDisc B x = i}) ⟨kb₂, hi.symm⟩ :=
      Fin.ext (h3.trans (hidx_eq _ _ hi.symm kb₂ rfl))
    exact congrArg Subtype.val ((Fintype.equivFin _).injective hev)
  let off_kb : S.κ × Bool → ClosedD2 := fun kb =>
    ⟨WithLp.toLp 2 ![r_off kb, 0], mem_closedBall_zero_iff.mpr <| by
      have hn : ‖(WithLp.toLp 2 ![r_off kb, 0] : Euc 2)‖ = r_off kb := by
        have hsq : ‖(WithLp.toLp 2 ![r_off kb, 0] : Euc 2)‖ ^ 2 = r_off kb ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [hr_off_pos kb, norm_nonneg (WithLp.toLp 2 ![r_off kb, 0] : Euc 2)]
      rw [hn]; linarith [hr_off_lt kb, hεd_14 (swarmW12TargetDisc B kb)]⟩
  have hoff_norm : ∀ kb, ‖(off_kb kb).1‖ = r_off kb := fun kb => by
    have hsq : ‖(off_kb kb).1‖ ^ 2 = r_off kb ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [off_kb, Real.norm_eq_abs, sq_abs]
    nlinarith [hr_off_pos kb, norm_nonneg (off_kb kb).1]
  have hoff_ne0 : ∀ kb, (off_kb kb).1 ≠ 0 := fun kb h => by
    have := congrArg norm h; rw [hoff_norm, norm_zero] at this; linarith [hr_off_pos kb]
  have hoff_lt_ε : ∀ kb, ‖(off_kb kb).1‖ < ε_d (swarmW12TargetDisc B kb) := fun kb => by
    rw [hoff_norm]; linarith [hr_off_lt kb, hεd_pos (swarmW12TargetDisc B kb)]
  have hoff_inj : ∀ kb₁ kb₂, swarmW12TargetDisc B kb₁ = swarmW12TargetDisc B kb₂ →
      kb₁ ≠ kb₂ → off_kb kb₁ ≠ off_kb kb₂ := fun kb₁ kb₂ hi hne h =>
    hne (hr_off_inj kb₁ kb₂ hi (by have := congrArg (fun q : ClosedD2 => ‖q.1‖) h; rwa [hoff_norm, hoff_norm] at this))
  have hρ_sum : ∀ kb, ‖(off_kb kb).1‖ + ε_d (swarmW12TargetDisc B kb) / 4 ≤ 1 := fun kb => by
    rw [hoff_norm]; linarith [hr_off_lt kb, hεd_14 (swarmW12TargetDisc B kb)]
  have hρ_sum_lt : ∀ kb, ‖(off_kb kb).1‖ + ε_d (swarmW12TargetDisc B kb) / 4 <
      ε_d (swarmW12TargetDisc B kb) := fun kb => by
    rw [hoff_norm]; linarith [hr_off_lt kb, hεd_pos (swarmW12TargetDisc B kb)]
  let g_push : S.κ × Bool → CInfFramedSphere M K := fun kb =>
    swarmW12ConstPushoffSphere (A.G (swarmW12TargetDisc B kb)) (off_kb kb)
      (by linarith [hεd_pos (swarmW12TargetDisc B kb)]) (hρ_sum kb)
  have hgp_sub_ε : ∀ kb (y : SphereS2) (w : ClosedD2),
      ∃ w' : ClosedD2, ‖w'.1‖ < ε_d (swarmW12TargetDisc B kb) ∧
        (g_push kb).framing (y, w) = (A.G (swarmW12TargetDisc B kb)).framing (y, w') := fun kb y w => by
    obtain ⟨w', hle, heq⟩ := swarmW12ConstPushoffSphere_framing_mem
      (A.G (swarmW12TargetDisc B kb)) (off_kb kb)
      (by linarith [hεd_pos (swarmW12TargetDisc B kb)]) (hρ_sum kb) y w
    exact ⟨w', lt_of_le_of_lt hle (hρ_sum_lt kb), heq⟩
  choose x_end u_g hxend_hit hxend_dx hxend_du hxend_open hxend_notDP hxend_notE hxend_notY
    hxend_tr hxend_uniq using fun kb => hεd_uniq (swarmW12TargetDisc B kb) (off_kb kb) (hoff_lt_ε kb)
  have hxend_pw : ∀ kb₁ kb₂, swarmW12TargetDisc B kb₁ = swarmW12TargetDisc B kb₂ →
      kb₁ ≠ kb₂ → (x_end kb₁).1 ≠ (x_end kb₂).1 := fun kb₁ kb₂ hi hne hEq => by
    have hsub : x_end kb₁ = x_end kb₂ := Subtype.ext hEq
    have h1 := hxend_hit kb₁; have h2 := hxend_hit kb₂
    rw [← hi] at h2; rw [hsub] at h1
    exact hεd_loc_inj (swarmW12TargetDisc B kb₁) (off_kb kb₁) (off_kb kb₂) (u_g kb₁) (u_g kb₂)
      (hoff_lt_ε kb₁) (hi ▸ hoff_lt_ε kb₂) (hxend_du kb₁) (hi ▸ hxend_du kb₂)
      (hoff_inj kb₁ kb₂ hi hne) (h1.symm.trans h2)
  have hy_pw : ∀ kb₁ kb₂, swarmW12TargetDisc B kb₁ = swarmW12TargetDisc B kb₂ →
      kb₁ ≠ kb₂ → (y_hit kb₁).1 ≠ (y_hit kb₂).1 := fun kb₁ kb₂ hi hne hEq => by
    have h1 : (swarmW12RawMerDisc B kb₁).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (swarmW12RawMerDisc B kb₂).core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [hy_eq kb₁, hy_eq kb₂, ← hi, Subtype.ext hEq]
    by_cases hk : kb₁.1 = kb₂.1
    · rcases kb₁ with ⟨k₁, b₁⟩; rcases kb₂ with ⟨k₂, b₂⟩; dsimp only at hk; subst hk
      cases b₁ <;> cases b₂
      · exact hne rfl
      · exact Set.disjoint_left.mp (pkg.lift k₁).meridians_disjoint
          ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
          ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), h1.symm⟩
      · exact Set.disjoint_left.mp (pkg.lift k₁).meridians_disjoint.symm
          ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
          ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), h1.symm⟩
      · exact hne rfl
    · have hm1 : (swarmW12RawMerDisc B kb₁).core ⟨0, mem_closedBall_self zero_le_one⟩ ∈
          (pkg.CC.chart kb₁.1).chart.imgBall := by
        rcases kb₁ with ⟨k₁, _ | _⟩
        · exact pkg.rawMeridianFraming_subset_imgBall k₁ false ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        · exact pkg.rawMeridianFraming_subset_imgBall k₁ true ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      have hm2 : (swarmW12RawMerDisc B kb₂).core ⟨0, mem_closedBall_self zero_le_one⟩ ∈
          (pkg.CC.chart kb₂.1).chart.imgBall := by
        rcases kb₂ with ⟨k₂, _ | _⟩
        · exact pkg.rawMeridianFraming_subset_imgBall k₂ false ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        · exact pkg.rawMeridianFraming_subset_imgBall k₂ true ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hk) hm1 (h1 ▸ hm2)
  -- Local finiteness of `rawMerDisc.core` and `g_push.core`
  have hRaw_lf : LocallyFinite (fun lb : S.κ × Bool => Set.range (swarmW12RawMerDisc B lb).core) :=
    (swarmW12c_locallyFinite_reindex pkg.CC.locally_finite (f := Prod.fst) fun k =>
      ((Set.finite_singleton (k, false)).union (Set.finite_singleton (k, true))).subset
        fun ⟨l, b⟩ hl => by subst hl; cases b <;> simp).subset fun ⟨l, b⟩ => by
      cases b
      · exact ((pkg.lift l).meridianA.range_core_subset).trans (pkg.rawMeridianFraming_subset_imgBall l false)
      · exact ((pkg.lift l).meridianB.range_core_subset).trans (pkg.rawMeridianFraming_subset_imgBall l true)
  have hGP_lf : LocallyFinite (fun lb : S.κ × Bool => Set.range (g_push lb).core) :=
    (swarmW12c_locallyFinite_reindex (A.FG_lf.subset fun _ => Set.subset_union_right) hFib_fin).subset
      fun lb => (g_push lb).range_core_subset.trans (swarmW12ConstPushoffSphere_range_subset _ _ _ _)
  -- Step 6: Base static obstacle `E_base kb` + single-step confined tubing against ANY extra compact obstacle avoiding `F'`
  let E_base : S.κ × Bool → Set M := fun kb =>
    (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
    (⋃ l : S.κ, Set.range (S.whitney l).core) ∪
    (⋃ l : S.κ, (pkg.lift l).model.toThickened.thickening ∪ Set.range (pkg.lift l).punctureCap.disc.framing) ∪
    (⋃ lb : S.κ × Bool, pkg.rawMeridianFraming lb.1 lb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (⋃ lb : {lb : S.κ × Bool // lb ≠ kb}, Set.range (swarmW12RawMerDisc B lb.1).core) ∪
    (⋃ lb : {lb : S.κ × Bool // lb ≠ kb}, Set.range (g_push lb.1).core)
  let ρ_cap' : S.κ × Bool → ℝ := fun kb => min (1 / 2) (δ_pole (swarmW12TargetDisc B kb) / 4)
  have hρcap_pos : ∀ kb, 0 < ρ_cap' kb := fun kb =>
    lt_min (by norm_num) (by linarith [hδpole_pos (swarmW12TargetDisc B kb)])
  have hρcap_half : ∀ kb, ρ_cap' kb ≤ 1 / 2 := fun kb => min_le_left _ _
  have hStep : ∀ (kb : S.κ × Bool) (K_prev : Set M),
      IsCompact K_prev → Disjoint K_prev (stage3WhitneyObstacle P S.F') →
      ∃ o : SwarmW12SingleTubeOut B kb (off_kb kb) (g_push kb) (u_g kb) (ρ_cap' kb) (E_base kb),
        Disjoint o.imgBall K_prev := by
    intro kb K_prev hKp_cpt hKp_disj
    set i := swarmW12TargetDisc B kb
    have hEb_cl : IsClosed (E_base kb) :=
      ((((hCol_cl.union hW_cl).union hBP_cl).union hOutMer_cl).union
        ((hRaw_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun lb =>
          (isCompact_range (swarmW12RawMerDisc B lb.1).core.continuous).isClosed)).union
        ((hGP_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun lb =>
          (isCompact_range (g_push lb.1).core.continuous).isClosed)
    let Q_other : Set (Euc 2) :=
      ((fun lb => (y_hit lb).1) '' {lb : S.κ × Bool | swarmW12TargetDisc B lb = i ∧ lb ≠ kb}) ∪
      ((fun lb => (x_end lb).1) '' {lb : S.κ × Bool | swarmW12TargetDisc B lb = i ∧ lb ≠ kb})
    have hQ_fin : Q_other.Finite :=
      (((hFib_fin i).subset fun _ h => (by exact h.1)).image _).union
        (((hFib_fin i).subset fun _ h => (by exact h.1)).image _)
    obtain ⟨M_q, D_obs, hDo_sub, hDo_pw, hDo_ends, hDo_ext, hDo_cov⟩ :=
      swarmW12c_append_point_discs (E_disc i) (hE_sub i) (hE_pw i)
        (hy_notE kb) (hxend_notE kb) hQ_fin
        (by rintro _ (⟨lb, ⟨_, _⟩, rfl⟩ | ⟨lb, ⟨_, _⟩, rfl⟩) <;> [exact hy_open lb; exact hxend_open lb])
        (by rintro _ (⟨lb, ⟨hlb, _⟩, rfl⟩ | ⟨lb, ⟨hlb, _⟩, rfl⟩) r_idx
            · revert r_idx; rw [← hlb]; exact hy_notE lb
            · revert r_idx; rw [← hlb]; exact hxend_notE lb)
        (by rintro (⟨lb, ⟨hlb, hne⟩, heq⟩ | ⟨lb, ⟨hlb, _⟩, heq⟩)
            · exact hy_pw lb kb hlb hne heq
            · exact hxend_notY lb kb hlb.symm heq)
        (by rintro (⟨lb, ⟨hlb, _⟩, heq⟩ | ⟨lb, ⟨hlb, hne⟩, heq⟩)
            · exact hxend_notY kb lb hlb heq.symm
            · exact hxend_pw lb kb hlb hne heq)
    have hE_disj_F : Disjoint
        (discCoreMap4D (S.F' i) '' (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx, (D_obs r_idx).disc)))
        (E_base kb ∪ K_prev) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨hx_open, hx_notU⟩, rfl⟩ hmem
      have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall hx_open
      have hxc : discCoreMap4D (S.F' i) x = (S.F' i).core ⟨x, hx_cl⟩ :=
        discCoreMap4D_eq_core (S.F' i) ⟨x, hx_cl⟩
      rw [hxc] at hmem
      have hnotD : ∀ r_idx, x ∉ (D_obs r_idx).disc := fun r_idx h => hx_notU (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))
      rcases hmem with (((((hcol | hw) | hbp) | hom) | hrm) | hgp) | hkp
      · obtain ⟨r0, hr0⟩ := hE_cov i ⟨x, hx_cl⟩ hcol
        exact hnotD (Fin.castAdd M_q r0) (hDo_ext r0 hr0)
      · obtain ⟨l, y, hy⟩ := mem_iUnion.mp hw
        exact Set.disjoint_left.mp (S.whitney l).disjoint_K
          ((S.whitney l).range_core_subset ⟨y, hy⟩) (Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hbp
        have hobs : (S.F' i).core ⟨x, hx_cl⟩ ∈ stage3WhitneyObstacle P S.F' :=
          Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩)
        rcases hl with hb | hp
        · rw [pkg.lift_eq_canonical l] at hb
          exact Set.disjoint_left.mp (pkg.CC.body_clear l) hb hobs
        · exact Set.disjoint_left.mp (pkg.lift l).punctureCap.disc.disjoint_K hp hobs
      · obtain ⟨lb, p, hp, hpeq⟩ := mem_iUnion.mp hom
        have hp' : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp
        have hp_ne : (p.1 : Euc 2) ≠ 0 := norm_pos_iff.mp (by linarith)
        have hfr : (swarmW12RawMerDisc B lb).framing p = (S.F' i).core ⟨x, hx_cl⟩ := by
          rcases lb with ⟨l, _ | _⟩ <;> exact hpeq
        exact hy_off0 lb p hp_ne (hfr ▸ Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
      · obtain ⟨⟨lb, hne⟩, y, hy⟩ := mem_iUnion.mp hrm
        obtain ⟨hi_eq, _, hy_eq'⟩ := hy_uniq lb i y ⟨x, hx_cl⟩ hy
        obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inl ⟨lb, ⟨hi_eq.symm, hne⟩, congrArg Subtype.val hy_eq'.symm⟩)
        exact hnotD r_idx hr_idx
      · obtain ⟨⟨lb, hne⟩, u, hu⟩ := mem_iUnion.mp hgp
        rw [swarmW12ConstPushoffSphere_core] at hu
        by_cases hli : swarmW12TargetDisc B lb = i
        · have hF_eq : ∀ (a b : ι), a = b →
              (S.F' a).core ⟨x, hx_cl⟩ = (S.F' b).core ⟨x, hx_cl⟩ := fun a b h => by subst h; rfl
          have hu' : (S.F' (swarmW12TargetDisc B lb)).core ⟨x, hx_cl⟩ =
              (A.G (swarmW12TargetDisc B lb)).parallelPushoff (off_kb lb) u :=
            (hF_eq _ _ hli).trans hu.symm
          obtain ⟨hxe, _⟩ := hxend_uniq lb ⟨x, hx_cl⟩ u hu'
          obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inr ⟨lb, ⟨hli, hne⟩, congrArg Subtype.val hxe.symm⟩)
          exact hnotD r_idx hr_idx
        · obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε lb u ⟨0, mem_closedBall_self zero_le_one⟩
          have hmem_F : (A.G (swarmW12TargetDisc B lb)).framing (u, w') ∈
              ⋃ l : {l : ι // l ≠ swarmW12TargetDisc B lb}, Set.range (S.F' l.1).core :=
            mem_iUnion.mpr ⟨⟨i, Ne.symm hli⟩, ⟨x, hx_cl⟩, by
              rw [← hw_eq]; change _ = (g_push lb).core u
              rw [swarmW12ConstPushoffSphere_core]; exact hu.symm⟩
          exact hεd_avoid (swarmW12TargetDisc B lb) u w' hw'.le (Or.inr hmem_F)
      · exact Set.disjoint_left.mp hKp_disj hkp (Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
    obtain ⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b,
        hρ0, hρlt, hraw_c, hgc_fl, hgc_rc, hgc_rng, hprep, hbij, hout, hin, hclear, hrng,
        himgF, himgD, hco, hct, hci, ht_inj, hDt, hgt⟩ :=
      swarmW12_tube_single_meridian_confined S i (swarmW12RawMerDisc B kb) (hy_inj kb) (hy_bij kb)
        (hy_eq kb) (hy_tr kb) (hy_open kb) (hy_notDP kb) (hy_off0 kb)
        Set.finite_empty (notMem_empty _) D_obs hDo_sub hDo_pw (fun r_idx => (hDo_ends r_idx).1)
        (off_kb kb) (g_push kb)
        (fun y => by rw [B.hG_eq]; exact swarmW12ConstPushoffSphere_core _ _ _ _ y)
        (by rw [B.hG_eq]; exact swarmW12ConstPushoffSphere_range_subset _ _ _ _)
        (swarmW12ConstPushoffSphere_bij (A.G i) (A.G_bij i) _ _ _)
        (hxend_open kb) (fun h => hxend_notY kb kb rfl h.symm) (hxend_notDP kb) (notMem_empty _)
        (fun r_idx => (hDo_ends r_idx).2)
        ((hxend_hit kb).trans (swarmW12ConstPushoffSphere_core _ _ _ _ _).symm)
        (by rw [swarmW12ConstPushoffSphere_localCoreMap]; exact hxend_tr kb)
        (fun x u h => hxend_uniq kb x u (h.trans (swarmW12ConstPushoffSphere_core _ _ _ _ u)))
        (fun l hli => Set.disjoint_left.mpr <| by
          rintro _ ⟨u, rfl⟩ ⟨x, hx⟩
          obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kb u ⟨0, mem_closedBall_self zero_le_one⟩
          exact hεd_avoid i u w' hw'.le (Or.inr (mem_iUnion.mpr ⟨⟨l, hli⟩, x, by
            rw [← hw_eq]; exact hx⟩)))
        (hρcap_pos kb) (hρcap_half kb) (hEb_cl.union hKp_cpt.isClosed) hE_disj_F
    exact ⟨⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b, hρ0, hρlt, hraw_c, hgc_fl, hgc_rc,
      hgc_rng, hprep, hbij, hout, hin, hclear, hrng, himgF, himgD.mono_right Set.subset_union_left,
      hco, hct, hci, ht_inj, hDt, hgt⟩, himgD.mono_right Set.subset_union_right⟩
  -- Step 7: Global `ℕ`-induction over countable `S.κ × Bool` for pairwise-disjoint pipe tubes!
  have : Countable S.κ := swarmW12c_countable_of_pairwise_disjoint_charts
    (fun k => (pkg.CC.chart k).chart) pkg.CC.pairwise_disjoint
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat (S.κ × Bool)
  let OptOut (n : ℕ) : Type :=
    ∀ kb : S.κ × Bool, enum kb = n →
      SwarmW12SingleTubeOut B kb (off_kb kb) (g_push kb) (u_g kb) (ρ_cap' kb) (E_base kb)
  let optRange (n : ℕ) (f : OptOut n) : Set M :=
    ⋃ (kb : S.κ × Bool) (h : enum kb = n), Set.range (f kb h).M_tubed.framing
  have hopt_cpt : ∀ n f, IsCompact (optRange n f) := fun n f => by
    by_cases h : ∃ kb, enum kb = n
    · obtain ⟨kb, hkb⟩ := h
      have heq : optRange n f = Set.range (f kb hkb).M_tubed.framing := by
        ext m; constructor
        · intro hm
          simp only [optRange, mem_iUnion] at hm
          obtain ⟨kb', h', hm'⟩ := hm
          have : kb' = kb := henum_inj (h'.trans hkb.symm); subst this; exact hm'
        · intro hm; exact Set.mem_iUnion.mpr ⟨kb, Set.mem_iUnion.mpr ⟨hkb, hm⟩⟩
      rw [heq]; exact isCompact_range (f kb hkb).M_tubed.framing.continuous
    · have heq : optRange n f = ∅ := by
        ext m; simp only [optRange, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        exact fun kb hkb _ => h ⟨kb, hkb⟩
      rw [heq]; exact isCompact_empty
  have hopt_disj : ∀ n f, Disjoint (optRange n f) (stage3WhitneyObstacle P S.F') := fun n f => by
    rw [Set.disjoint_left]; intro m hm
    simp only [optRange, mem_iUnion] at hm
    obtain ⟨kb, hkb, hm'⟩ := hm
    exact Set.disjoint_left.mp (f kb hkb).hclear hm'
  let pref : ∀ n : ℕ, {seq : ∀ m < n, OptOut m //
      ∀ m₁ m₂ (h₁ : m₁ < n) (h₂ : m₂ < n), m₁ < m₂ →
        ∀ (kb₂ : S.κ × Bool) (hk₂ : enum kb₂ = m₂),
          Disjoint (seq m₂ h₂ kb₂ hk₂).imgBall (optRange m₁ (seq m₁ h₁))} :=
    Nat.rec ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      fun n ih =>
        let K_prev : Set M := ⋃ m : Fin n, optRange m.1 (ih.1 m.1 m.2)
        have hKp_cpt : IsCompact K_prev := isCompact_iUnion fun m => hopt_cpt m.1 _
        have hKp_disj : Disjoint K_prev (stage3WhitneyObstacle P S.F') :=
          Set.disjoint_iUnion_left.mpr fun m => hopt_disj m.1 _
        let fn : OptOut n := fun kb _ => Classical.choose (hStep kb K_prev hKp_cpt hKp_disj)
        have hfn_disj : ∀ kb hkb, Disjoint (fn kb hkb).imgBall K_prev :=
          fun kb _ => Classical.choose_spec (hStep kb K_prev hKp_cpt hKp_disj)
        ⟨fun m hm => if hmn : m < n then ih.1 m hmn else (show m = n by omega) ▸ fn,
         fun m₁ m₂ h₁ h₂ h12 kb₂ hk₂ => by
           have hm1 : m₁ < n := by omega
           by_cases hm2 : m₂ < n
           · simp only [hm1, hm2, ↓reduceDIte]; exact ih.2 m₁ m₂ hm1 hm2 h12 kb₂ hk₂
           · obtain rfl : m₂ = n := by omega
             simp only [hm1, hm2, ↓reduceDIte]
             exact (hfn_disj kb₂ hk₂).mono_right (Set.subset_iUnion (fun m : Fin m₂ => optRange m.1 (ih.1 m.1 m.2)) ⟨m₁, hm1⟩)⟩
  let out : ∀ kb : S.κ × Bool,
      SwarmW12SingleTubeOut B kb (off_kb kb) (g_push kb) (u_g kb) (ρ_cap' kb) (E_base kb) :=
    fun kb => (pref (enum kb + 1)).1 (enum kb) (Nat.lt_succ_self _) kb rfl
  have hpref_agree : ∀ n₁ n₂ (h : n₁ ≤ n₂) m (hm₁ : m < n₁),
      (pref n₂).1 m (lt_of_lt_of_le hm₁ h) = (pref n₁).1 m hm₁ := by
    intro n₁ n₂ h; induction h with
    | refl => intro _ _; rfl
    | @step k hk ih =>
      intro m hm₁
      have hmk : m < k := lt_of_lt_of_le hm₁ hk
      change (if h : m < k then (pref k).1 m h else _) = _
      simp only [hmk, ↓reduceDIte]; exact ih m hm₁
  have hTube_disj_prev : ∀ kb₁ kb₂, enum kb₁ < enum kb₂ →
      Disjoint (out kb₂).imgBall (Set.range (out kb₁).M_tubed.framing) := by
    intro kb₁ kb₂ hlt
    have h1 := (pref (enum kb₂ + 1)).2 (enum kb₁) (enum kb₂) (by omega) (Nat.lt_succ_self _) hlt kb₂ rfl
    have hag := hpref_agree (enum kb₁ + 1) (enum kb₂ + 1) (by omega) (enum kb₁) (Nat.lt_succ_self _)
    refine h1.mono_right ?_
    rintro m hm; refine Set.mem_iUnion.mpr ⟨kb₁, Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩
    rw [hag]; exact hm
  -- Step 8: Every intersection between `(out kb₁).M_tubed.core` and `(out kb₂).M_tubed.core` lies in their inner dual discs!
  have hRaw_disj_all : ∀ kb₁ kb₂ (p q : StandardHandle), (kb₁, p) ≠ (kb₂, q) →
      (swarmW12RawMerDisc B kb₁).framing p ≠ (swarmW12RawMerDisc B kb₂).framing q := by
    intro kb₁ kb₂ p q hne hEq
    by_cases hkb : kb₁ = kb₂
    · subst hkb; exact hne (congrArg (Prod.mk kb₁) (hy_inj kb₁ hEq))
    · by_cases hk : kb₁.1 = kb₂.1
      · rcases kb₁ with ⟨k₁, b₁⟩; rcases kb₂ with ⟨k₂, b₂⟩; dsimp only at hk; subst hk
        cases b₁ <;> cases b₂
        · exact hkb rfl
        · exact Set.disjoint_left.mp (pkg.lift k₁).meridians_disjoint ⟨p, rfl⟩ ⟨q, hEq.symm⟩
        · exact Set.disjoint_left.mp (pkg.lift k₁).meridians_disjoint.symm ⟨p, rfl⟩ ⟨q, hEq.symm⟩
        · exact hkb rfl
      · have hm1 : (swarmW12RawMerDisc B kb₁).framing p ∈ (pkg.CC.chart kb₁.1).chart.imgBall := by
          rcases kb₁ with ⟨k₁, _ | _⟩
          · exact pkg.rawMeridianFraming_subset_imgBall k₁ false ⟨p, rfl⟩
          · exact pkg.rawMeridianFraming_subset_imgBall k₁ true ⟨p, rfl⟩
        have hm2 : (swarmW12RawMerDisc B kb₂).framing q ∈ (pkg.CC.chart kb₂.1).chart.imgBall := by
          rcases kb₂ with ⟨k₂, _ | _⟩
          · exact pkg.rawMeridianFraming_subset_imgBall k₂ false ⟨q, rfl⟩
          · exact pkg.rawMeridianFraming_subset_imgBall k₂ true ⟨q, rfl⟩
        exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hk) hm1 (hEq ▸ hm2)
  have hGP_disj_raw : ∀ kb₁ kb₂,
      Disjoint (Set.range (out kb₁).g_clear.framing) (Set.range (swarmW12RawMerDisc B kb₂).framing) := by
    intro kb₁ kb₂; rw [Set.disjoint_left]; rintro m hm1 ⟨p, rfl⟩
    obtain ⟨⟨y, w⟩, hyw⟩ := (out kb₁).hgc_rng hm1
    obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kb₁ y w
    have h4 : (A.G (swarmW12TargetDisc B kb₁)).framing (y, w') ∈
        (pkg.CC.chart kb₂.1).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
      rw [← hw_eq, hyw]; rcases kb₂ with ⟨k₂, _ | _⟩
      · exact Set.image_mono h24 ((pkg.lift k₂).meridianA_in_ball2 ⟨p, rfl⟩)
      · exact Set.image_mono h24 ((pkg.lift k₂).meridianB_in_ball2 ⟨p, rfl⟩)
    exact hεd_avoid (swarmW12TargetDisc B kb₁) y w' hw'.le (Or.inl (Or.inr (mem_iUnion.mpr ⟨kb₂.1, h4⟩)))
  have hOnly_in_ne : ∀ kb₁ kb₂, kb₁ ≠ kb₂ → ∀ x y : ClosedD2,
      (out kb₁).M_tubed.core x = (out kb₂).M_tubed.core y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb₁).ρ_s) ∧
      ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb₂).ρ_s) := by
    have haux : ∀ kb₁ kb₂, enum kb₁ < enum kb₂ → ∀ x y : ClosedD2,
        (out kb₁).M_tubed.core x = (out kb₂).M_tubed.core y →
        ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb₁).ρ_s) ∧
        ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb₂).ρ_s) := by
      intro kb₁ kb₂ hlt x y hEq
      have hne : kb₁ ≠ kb₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      by_cases hy_t : 1 / 2 * ((3 / 8 : ℝ) * (out kb₂).ρ_s) ≤ ‖(y : Euc 2)‖ ∧
          ‖(y : Euc 2)‖ < (3 / 8 : ℝ) * (out kb₂).ρ_s
      · exact False.elim (Set.disjoint_left.mp (hTube_disj_prev kb₁ kb₂ hlt)
          ((out kb₂).hcore_tube_mem y hy_t.1 hy_t.2) ((out kb₁).M_tubed.range_core_subset ⟨x, hEq⟩))
      · by_cases hx_t : 1 / 2 * ((3 / 8 : ℝ) * (out kb₁).ρ_s) ≤ ‖(x : Euc 2)‖ ∧
            ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * (out kb₁).ρ_s
        · have hx_img := (out kb₁).hcore_tube_mem x hx_t.1 hx_t.2
          by_cases hy_o : (3 / 8 : ℝ) * (out kb₂).ρ_s ≤ ‖(y : Euc 2)‖
          · exact False.elim (Set.disjoint_left.mp (out kb₁).himg_disj_base hx_img
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨kb₂, hne.symm⟩, y, ((out kb₂).hcore_out y hy_o).symm.trans hEq.symm⟩))))
          · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb₂).ρ_s) := by
              by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
            have hy_gp : (out kb₂).M_tubed.core y ∈ Set.range (g_push kb₂).core := by
              rw [(out kb₂).hcore_in y hy_i]
              exact ⟨swarmW12SphereFlipHomeo (u_g kb₂) (out kb₂).flip_b
                (swarmW10StereoAtInv (u_g kb₂) ((16 / (3 * (out kb₂).ρ_s ^ 2)) • y.1)),
                by rw [swarmW12ConstPushoffSphere_core, B.hG_eq]⟩
            exact False.elim (Set.disjoint_left.mp (out kb₁).himg_disj_base hx_img
              (Or.inr (mem_iUnion.mpr ⟨⟨kb₂, hne.symm⟩, hEq ▸ hy_gp⟩)))
        · by_cases hx_o : (3 / 8 : ℝ) * (out kb₁).ρ_s ≤ ‖(x : Euc 2)‖
          · by_cases hy_o : (3 / 8 : ℝ) * (out kb₂).ρ_s ≤ ‖(y : Euc 2)‖
            · rw [(out kb₁).hcore_out x hx_o, (out kb₂).hcore_out y hy_o] at hEq
              exact False.elim (hRaw_disj_all kb₁ kb₂ _ _ (fun h => hne (Prod.mk.inj h).1) hEq)
            · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb₂).ρ_s) := by
                by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
              have hy_gc : (out kb₂).M_tubed.core y ∈ Set.range (out kb₂).g_clear.framing := by
                rw [(out kb₂).hcore_in y hy_i]
                exact (out kb₂).g_clear.range_core_subset ⟨_, (out kb₂).hgc_flip _⟩
              exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kb₂ kb₁) hy_gc
                ((swarmW12RawMerDisc B kb₁).range_core_subset ⟨x, ((out kb₁).hcore_out x hx_o).symm.trans hEq⟩))
          · have hx_i : ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb₁).ρ_s) := by
              by_contra h; exact hx_t ⟨le_of_not_ge h, lt_of_not_ge hx_o⟩
            by_cases hy_o : (3 / 8 : ℝ) * (out kb₂).ρ_s ≤ ‖(y : Euc 2)‖
            · have hx_gc : (out kb₁).M_tubed.core x ∈ Set.range (out kb₁).g_clear.framing := by
                rw [(out kb₁).hcore_in x hx_i]
                exact (out kb₁).g_clear.range_core_subset ⟨_, (out kb₁).hgc_flip _⟩
              exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kb₁ kb₂) hx_gc
                ((swarmW12RawMerDisc B kb₂).range_core_subset ⟨y, ((out kb₂).hcore_out y hy_o).symm.trans hEq.symm⟩))
            · exact ⟨hx_i, by by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩⟩
    intro kb₁ kb₂ hne x y hEq
    rcases lt_or_gt_of_ne (fun h => hne (henum_inj h)) with hlt | hgt
    · exact haux kb₁ kb₂ hlt x y hEq
    · exact (haux kb₂ kb₁ hgt y x hEq.symm).symm
  have hOnly_in_self : ∀ kb (x y : ClosedD2), x ≠ y →
      (out kb).M_tubed.core x = (out kb).M_tubed.core y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) ∧
      ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) := by
    intro kb x y hne hEq
    by_cases hx_t : 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) ≤ ‖(x : Euc 2)‖ ∧
        ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * (out kb).ρ_s
    · by_cases hy_o : (3 / 8 : ℝ) * (out kb).ρ_s ≤ ‖(y : Euc 2)‖
      · exact False.elim ((out kb).hD_tube_disj x y hx_t.1 hx_t.2 hy_o hEq)
      · by_cases hy_i : ‖(y : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s)
        · exact False.elim ((out kb).hg_tube_disj x y hx_t.1 hx_t.2 hy_i hEq)
        · exact False.elim (hne ((out kb).htube_inj hx_t ⟨le_of_not_gt hy_i, lt_of_not_ge hy_o⟩ hEq))
    · by_cases hy_t : 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) ≤ ‖(y : Euc 2)‖ ∧
          ‖(y : Euc 2)‖ < (3 / 8 : ℝ) * (out kb).ρ_s
      · by_cases hx_o : (3 / 8 : ℝ) * (out kb).ρ_s ≤ ‖(x : Euc 2)‖
        · exact False.elim ((out kb).hD_tube_disj y x hy_t.1 hy_t.2 hx_o hEq.symm)
        · have hx_i : ‖(x : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) := by
            by_contra h; exact hx_t ⟨le_of_not_gt h, lt_of_not_ge hx_o⟩
          exact False.elim ((out kb).hg_tube_disj y x hy_t.1 hy_t.2 hx_i hEq.symm)
      · by_cases hx_o : (3 / 8 : ℝ) * (out kb).ρ_s ≤ ‖(x : Euc 2)‖
        · by_cases hy_o : (3 / 8 : ℝ) * (out kb).ρ_s ≤ ‖(y : Euc 2)‖
          · rw [(out kb).hcore_out x hx_o, (out kb).hcore_out y hy_o] at hEq
            exact False.elim (hne (congrArg Prod.fst (hy_inj kb hEq)))
          · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) := by
              by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
            have hy_gc : (out kb).M_tubed.core y ∈ Set.range (out kb).g_clear.framing := by
              rw [(out kb).hcore_in y hy_i]; exact (out kb).g_clear.range_core_subset ⟨_, (out kb).hgc_flip _⟩
            exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kb kb) hy_gc
              ((swarmW12RawMerDisc B kb).range_core_subset ⟨x, ((out kb).hcore_out x hx_o).symm.trans hEq⟩))
        · have hx_i : ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) := by
            by_contra h; exact hx_t ⟨le_of_not_ge h, lt_of_not_ge hx_o⟩
          by_cases hy_o : (3 / 8 : ℝ) * (out kb).ρ_s ≤ ‖(y : Euc 2)‖
          · have hx_gc : (out kb).M_tubed.core x ∈ Set.range (out kb).g_clear.framing := by
              rw [(out kb).hcore_in x hx_i]; exact (out kb).g_clear.range_core_subset ⟨_, (out kb).hgc_flip _⟩
            exact False.elim (Set.disjoint_left.mp (hGP_disj_raw kb kb) hx_gc
              ((swarmW12RawMerDisc B kb).range_core_subset ⟨y, ((out kb).hcore_out y hy_o).symm.trans hEq.symm⟩))
          · exact ⟨hx_i, by by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩⟩
  -- Helper: `(A.G i).parallelPushoff (off_kb kb) y ∉ Obs` for every `y ≠ u_g kb`
  have hPush_av_Obs : ∀ kb (y : SphereS2), y ≠ u_g kb →
      (A.G (swarmW12TargetDisc B kb)).parallelPushoff (off_kb kb) y ∉ Obs := fun kb y hy hobs => by
    set i := swarmW12TargetDisc B kb
    rcases hobs with (hSt | hCol) | hBP
    · rcases hSt with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ⟨(y, off_kb kb), rfl⟩ hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ⟨(y, off_kb kb), rfl⟩ hj
      · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs
        by_cases hji : j = i
        · subst hji; exact hy (hxend_uniq kb x y hx).2
        · exact hεd_avoid i y (off_kb kb) (hoff_lt_ε kb).le
            (Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, x, hx⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact hεd_avoid i y (off_kb kb) (hoff_lt_ε kb).le
        (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hl⟩)))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      have h4 : (A.G i).framing (y, off_kb kb) ∈
          (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
        Set.image_mono h24 (hl.elim (fun h => (pkg.lift l).body_in_ball2 h)
          (fun h => (pkg.lift l).puncture_in_ball2 h))
      exact hεd_avoid i y (off_kb kb) (hoff_lt_ε kb).le (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h4⟩)))
  -- Helper: segment evaluation on open inner disc
  have hseg_eval : ∀ kb (x₁ x₂ : ClosedD2),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) →
      ∀ t : Set.Icc (0 : ℝ) 1,
        (out kb).M_tubed.core (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          (A.G (swarmW12TargetDisc B kb)).parallelPushoff (off_kb kb)
            (swarmW12SphereFlipHomeo (u_g kb) (out kb).flip_b
              (swarmW10StereoAtInv (u_g kb)
                ((1 - t.1) • ((16 / (3 * (out kb).ρ_s ^ 2)) • (x₁ : Euc 2)) +
                  t.1 • ((16 / (3 * (out kb).ρ_s ^ 2)) • (x₂ : Euc 2))))) := by
    intro kb x₁ x₂ hx₁ hx₂ t
    have hnorm : ‖(closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2 : Euc 2)‖ ≤
        1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) := by
      change ‖(1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
        Real.norm_of_nonneg t.2.1]
      nlinarith [t.2.1, t.2.2]
    rw [(out kb).hcore_in _ hnorm, B.hG_eq]
    congr 3; change (16 / (3 * (out kb).ρ_s ^ 2)) • ((1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)) = _
    module
  -- Step 9: Transversality & full Clause-6 pairing for ALL `(kb₁, kb₂)`!
  have hPair_all : ∀ kb₁ kb₂, kb₁ ≠ kb₂ →
      (∀ x y : ClosedD2, IsManifoldTransverseAt 4
        (discCoreMap4D (out kb₁).M_tubed) (discCoreMap4D (out kb₂).M_tubed) x.1 y.1) ∧
      ∃ inv : {p : ClosedD2 × ClosedD2 | (out kb₁).M_tubed.core p.1 = (out kb₂).M_tubed.core p.2} →
          {p : ClosedD2 × ClosedD2 | (out kb₁).M_tubed.core p.1 = (out kb₂).M_tubed.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kb₁).M_tubed) (discCoreMap4D (out kb₂).M_tubed)
            (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kb₁).M_tubed) (discCoreMap4D (out kb₂).M_tubed)
            p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | (out kb₁).M_tubed.core p.1 = (out kb₂).M_tubed.core p.2},
          ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (out kb₁).M_tubed.core (out kb₂).M_tubed.core
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) Obs ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro kb₁ kb₂ hne
    set i := swarmW12TargetDisc B kb₁; set j := swarmW12TargetDisc B kb₂
    have hρ₁_half : (out kb₁).ρ_s < 1 / 2 := (out kb₁).hρ_lt.trans_le (hρcap_half kb₁)
    have hρ₂_half : (out kb₂).ρ_s < 1 / 2 := (out kb₂).hρ_lt.trans_le (hρcap_half kb₂)
    have hρ₁_sm : (out kb₁).ρ_s < δ_pole i / 2 :=
      lt_of_lt_of_le (out kb₁).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos i]))
    have hρ₂_sm : (out kb₂).ρ_s < δ_pole j / 2 :=
      lt_of_lt_of_le (out kb₂).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos j]))
    by_cases hij : i = j
    · -- Same sphere, distinct offsets `off_kb kb₁ ≠ off_kb kb₂`!
      have hkb2_eq : swarmW12TargetDisc B kb₂ = i := hij.symm
      have hoff2 : ‖(off_kb kb₂).1‖ < ε_d i := by rw [← hkb2_eq]; exact hoff_lt_ε kb₂
      have hdu2 : dist (u_g kb₂) (Gfill.u₀ i) < δ_pt i := by rw [← hkb2_eq]; exact hxend_du kb₂
      have hv₁ : ‖(off_kb kb₁).1‖ < εs_ii i := (hoff_lt_ε kb₁).trans_le (hεd_le_εii i)
      have hv₂ : ‖(off_kb kb₂).1‖ < εs_ii i := hoff2.trans_le (hεd_le_εii i)
      obtain ⟨e_st, he_dist, he_sgn⟩ :=
        hstab_ii_diff i (off_kb kb₁) (off_kb kb₂) hv₁ hv₂ (hoff_inj kb₁ kb₂ hij hne)
      refine swarmW12c_clause6_distinct P.orient η_fill Obs (A.G i) (A.G i)
        (off_kb kb₁) (off_kb kb₂) (Gfill.u₀ i) (Gfill.u₀ i) (u_g kb₁) (u_g kb₂)
        (out kb₁).flip_b (out kb₂).flip_b
        (out kb₁).hρ_pos hρ₁_half (out kb₂).hρ_pos hρ₂_half
        (hδpole_pos i) (hδpole_pos i) hρ₁_sm (hij ▸ hρ₂_sm)
        (out kb₁).M_tubed.core (out kb₂).M_tubed.core
        (discCoreMap4D (out kb₁).M_tubed) (discCoreMap4D (out kb₂).M_tubed)
        (fun x hx => by rw [(out kb₁).hcore_in x hx, B.hG_eq])
        (fun y hy => by rw [(out kb₂).hcore_in y hy, B.hG_eq, hkb2_eq])
        (discCoreMap4D_eq_core _) (discCoreMap4D_eq_core _)
        (hOnly_in_ne kb₁ kb₂ hne)
        _ (Gfill.inv_self i) (Gfill.inv_self_invol i) (Gfill.inv_self_nofix i)
        (Gfill.inv_self_opp i) (fun p => hG_self_tr i p.1.1 p.1.2 p.2.1 p.2.2)
        e_st ?_ he_sgn ?_
      · intro p
        have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g kb₁)
        have h2 := dist_triangle p.1.1 (u_g kb₁) (Gfill.u₀ i)
        have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g kb₂)
        have h4 := dist_triangle p.1.2 (u_g kb₂) (Gfill.u₀ i)
        rw [dist_comm p.1.1 (e_st p).1.1] at h1; rw [dist_comm p.1.2 (e_st p).1.2] at h3
        have hd1 : dist (e_st p).1.1 p.1.1 < δp_ii i / 2 := (he_dist p).1.trans_le (hpt_p_ii i)
        have hd2 : dist (e_st p).1.2 p.1.2 < δp_ii i / 2 := (he_dist p).2.trans_le (hpt_p_ii i)
        -- Use direct bound from `(hbd_ii i p).2.2`: `2 * δp_ii i ≤ dist p (u₀ i)`!
        have hp1' : 2 * δp_ii i ≤ dist p.1.1 (Gfill.u₀ i) := by linarith [(hbd_ii i p).2.2.1]
        have hp2' : 2 * δp_ii i ≤ dist p.1.2 (Gfill.u₀ i) := by linarith [(hbd_ii i p).2.2.2]
        have hu1 : dist (u_g kb₁) (Gfill.u₀ i) < δp_ii i / 2 :=
          (hxend_du kb₁).trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
        have hu2 : dist (u_g kb₂) (Gfill.u₀ i) < δp_ii i / 2 :=
          hdu2.trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
        exact ⟨by linarith [hδp_le_ii i], by linarith [hδp_le_ii i]⟩
      · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
        exact hUp_self_spec i p (off_kb kb₁) (off_kb kb₂) (u_g kb₁) (u_g kb₂)
          (swarmW12SphereFlipHomeo (u_g kb₁) (out kb₁).flip_b)
          (swarmW12SphereFlipHomeo (u_g kb₂) (out kb₂).flip_b)
          (out kb₁).M_tubed.core (out kb₂).M_tubed.core x₁ x₂ y₁ y₂
          ((16 / (3 * (out kb₁).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out kb₁).ρ_s ^ 2)) • x₂.1)
          ((16 / (3 * (out kb₂).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out kb₂).ρ_s ^ 2)) • y₂.1)
          hf₁ hf₂
          ((hoff_lt_ε kb₁).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
          (hoff2.trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
          ((hxend_du kb₁).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
          (hdu2.trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
          (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
          (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ii i p).1)
          (hpx₂.symm ▸ (he_dist (Gfill.inv_self i p)).1.trans_le (hbd_ii i p).1)
          (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ii i p).1)
          (hpy₂.symm ▸ (he_dist (Gfill.inv_self i p)).2.trans_le (hbd_ii i p).1)
          (hPush_av_Obs kb₁) (by rw [← hkb2_eq]; exact hPush_av_Obs kb₂)
          (hseg_eval kb₁ x₁ x₂ hx₁ hx₂) (by rw [← hkb2_eq]; exact hseg_eval kb₂ y₁ y₂ hy₁ hy₂)
    · -- Distinct spheres `i ≠ j`!
      by_cases hJ : j ∈ J_G i
      · have hJi : i ∈ J_G j := ⟨hij, Set.inter_comm _ _ ▸ hJ.2⟩
        have hv₁ : ‖(off_kb kb₁).1‖ < εs_ij i j hij :=
          (hoff_lt_ε kb₁).trans_le (((hJ_bounds i j hJ).2.2).trans ((min_le_left _ _).trans (min_le_left _ _)))
        have hv₂ : ‖(off_kb kb₂).1‖ < εs_ij i j hij :=
          (hoff_lt_ε kb₂).trans_le (((hJ_bounds j i hJi).2.2).trans ((min_le_left _ _).trans (min_le_right _ _)))
        obtain ⟨e_st, he_dist, he_sgn⟩ := hstab_ij i j hij (off_kb kb₁) (off_kb kb₂) hv₁ hv₂
        refine swarmW12c_clause6_distinct P.orient η_fill Obs (A.G i) (A.G j)
          (off_kb kb₁) (off_kb kb₂) (Gfill.u₀ i) (Gfill.u₀ j) (u_g kb₁) (u_g kb₂)
          (out kb₁).flip_b (out kb₂).flip_b
          (out kb₁).hρ_pos hρ₁_half (out kb₂).hρ_pos hρ₂_half
          (hδpole_pos i) (hδpole_pos j) hρ₁_sm hρ₂_sm
          (out kb₁).M_tubed.core (out kb₂).M_tubed.core
          (discCoreMap4D (out kb₁).M_tubed) (discCoreMap4D (out kb₂).M_tubed)
          (fun x hx => by rw [(out kb₁).hcore_in x hx, B.hG_eq])
          (fun y hy => by rw [(out kb₂).hcore_in y hy, B.hG_eq])
          (discCoreMap4D_eq_core _) (discCoreMap4D_eq_core _)
          (hOnly_in_ne kb₁ kb₂ hne)
          _ (Gfill.inv_ne i j hij) (Gfill.inv_ne_invol i j hij) (Gfill.inv_ne_nofix i j hij)
          (Gfill.inv_ne_opp i j hij) (fun p => hG_ne_tr i j hij p.1.1 p.1.2 p.2)
          e_st ?_ he_sgn ?_
        · intro p
          have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g kb₁)
          have h2 := dist_triangle p.1.1 (u_g kb₁) (Gfill.u₀ i)
          have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g kb₂)
          have h4 := dist_triangle p.1.2 (u_g kb₂) (Gfill.u₀ j)
          rw [dist_comm p.1.1 (e_st p).1.1] at h1; rw [dist_comm p.1.2 (e_st p).1.2] at h3
          have hp1' : 2 * δp_ij i j hij ≤ dist p.1.1 (Gfill.u₀ i) := by linarith [(hbd_ij i j hij p).2.2.1]
          have hp2' : 2 * δp_ij i j hij ≤ dist p.1.2 (Gfill.u₀ j) := by linarith [(hbd_ij i j hij p).2.2.2]
          have hd1 : dist (e_st p).1.1 p.1.1 < δp_ij i j hij / 2 := (he_dist p).1.trans_le (hpt_p_ij i j hij)
          have hd2 : dist (e_st p).1.2 p.1.2 < δp_ij i j hij / 2 := (he_dist p).2.trans_le (hpt_p_ij i j hij)
          have hu1 : dist (u_g kb₁) (Gfill.u₀ i) < δp_ij i j hij / 2 :=
            (hxend_du kb₁).trans_le (((hJ_bounds i j hJ).2.1.trans (min_le_left _ _)).trans (hpt_p_ij i j hij))
          have hu2 : dist (u_g kb₂) (Gfill.u₀ j) < δp_ij i j hij / 2 :=
            (hxend_du kb₂).trans_le (((hJ_bounds j i hJi).2.1.trans (min_le_right _ _)).trans (hpt_p_ij i j hij))
          exact ⟨by linarith [(hJ_bounds i j hJ).1.trans (min_le_left _ _)],
                 by linarith [(hJ_bounds j i hJi).1.trans (min_le_right _ _)]⟩
        · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
          exact hUp_ne_spec i j hij p (off_kb kb₁) (off_kb kb₂) (u_g kb₁) (u_g kb₂)
            (swarmW12SphereFlipHomeo (u_g kb₁) (out kb₁).flip_b)
            (swarmW12SphereFlipHomeo (u_g kb₂) (out kb₂).flip_b)
            (out kb₁).M_tubed.core (out kb₂).M_tubed.core x₁ x₂ y₁ y₂
            ((16 / (3 * (out kb₁).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out kb₁).ρ_s ^ 2)) • x₂.1)
            ((16 / (3 * (out kb₂).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out kb₂).ρ_s ^ 2)) • y₂.1)
            hf₁ hf₂
            ((hoff_lt_ε kb₁).trans_le (((hJ_bounds i j hJ).2.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hbd_ij i j hij p).2.1))
            ((hoff_lt_ε kb₂).trans_le (((hJ_bounds j i hJi).2.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hbd_ij i j hij p).2.1))
            ((hxend_du kb₁).trans_le (((hJ_bounds i j hJ).2.1.trans (min_le_left _ _)).trans (hbd_ij i j hij p).1))
            ((hxend_du kb₂).trans_le (((hJ_bounds j i hJi).2.1.trans (min_le_right _ _)).trans (hbd_ij i j hij p).1))
            (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
            (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ij i j hij p).1)
            (hpx₂.symm ▸ (he_dist (Gfill.inv_ne i j hij p)).1.trans_le (hbd_ij i j hij p).1)
            (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ij i j hij p).1)
            (hpy₂.symm ▸ (he_dist (Gfill.inv_ne i j hij p)).2.trans_le (hbd_ij i j hij p).1)
            (hPush_av_Obs kb₁) (hPush_av_Obs kb₂)
            (hseg_eval kb₁ x₁ x₂ hx₁ hx₂) (hseg_eval kb₂ y₁ y₂ hy₁ hy₂)
      · -- `A.G i` and `A.G j` framings are completely disjoint → zero intersections!
        have hdisj_c : ∀ x y : ClosedD2, (out kb₁).M_tubed.core x ≠ (out kb₂).M_tubed.core y := fun x y hEq => by
          have hin := hOnly_in_ne kb₁ kb₂ hne x y hEq
          rw [(out kb₁).hcore_in x hin.1, (out kb₂).hcore_in y hin.2, B.hG_eq] at hEq
          exact hJ ⟨Ne.symm hij, ⟨_, ⟨(_, off_kb kb₁), rfl⟩, ⟨(_, off_kb kb₂), hEq.symm⟩⟩⟩
        exact ⟨fun x y h => False.elim (hdisj_c x y (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h)),
          id, fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2)⟩
  have hSelf_all : ∀ kb,
      (∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4
        (discCoreMap4D (out kb).M_tubed) (discCoreMap4D (out kb).M_tubed) x.1 y.1) ∧
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (out kb).M_tubed.core p.1 = (out kb).M_tubed.core p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (out kb).M_tubed.core p.1 = (out kb).M_tubed.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kb).M_tubed) (discCoreMap4D (out kb).M_tubed)
            (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out kb).M_tubed) (discCoreMap4D (out kb).M_tubed)
            p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (out kb).M_tubed.core (out kb).M_tubed.core
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) Obs ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro kb
    set i := swarmW12TargetDisc B kb
    obtain ⟨e_st, he_dist, he_sgn⟩ := hstab_ii_same i (off_kb kb) ((hoff_lt_ε kb).trans_le (hεd_le_εii i))
    refine swarmW12c_clause6_self P.orient η_fill Obs (A.G i) (off_kb kb) (u_g kb) (out kb).flip_b
      (out kb).hρ_pos ((out kb).hρ_lt.trans_le (hρcap_half kb))
      (hδpole_pos i) (lt_of_lt_of_le (out kb).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos i])))
      (out kb).M_tubed.core (discCoreMap4D (out kb).M_tubed)
      (fun x hx => by rw [(out kb).hcore_in x hx, B.hG_eq]) (discCoreMap4D_eq_core _)
      (hOnly_in_self kb)
      _ (Gfill.inv_self i) (Gfill.inv_self_invol i) (Gfill.inv_self_nofix i)
      (Gfill.inv_self_opp i) (fun p => hG_self_tr i p.1.1 p.1.2 p.2.1 p.2.2)
      e_st ?_ he_sgn ?_
    · intro p
      have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g kb)
      have h2 := dist_triangle p.1.1 (u_g kb) (Gfill.u₀ i)
      have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g kb)
      have h4 := dist_triangle p.1.2 (u_g kb) (Gfill.u₀ i)
      rw [dist_comm p.1.1 (e_st p).1.1] at h1; rw [dist_comm p.1.2 (e_st p).1.2] at h3
      have hu : dist (u_g kb) (Gfill.u₀ i) < δp_ii i / 2 :=
        (hxend_du kb).trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
      exact ⟨by linarith [(hbd_ii i p).2.2.1, (he_dist p).1.trans_le (hpt_p_ii i), hδp_le_ii i],
             by linarith [(hbd_ii i p).2.2.2, (he_dist p).2.trans_le (hpt_p_ii i), hδp_le_ii i]⟩
    · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
      exact hUp_self_spec i p (off_kb kb) (off_kb kb) (u_g kb) (u_g kb)
        (swarmW12SphereFlipHomeo (u_g kb) (out kb).flip_b)
        (swarmW12SphereFlipHomeo (u_g kb) (out kb).flip_b)
        (out kb).M_tubed.core (out kb).M_tubed.core x₁ x₂ y₁ y₂
        ((16 / (3 * (out kb).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out kb).ρ_s ^ 2)) • x₂.1)
        ((16 / (3 * (out kb).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out kb).ρ_s ^ 2)) • y₂.1)
        hf₁ hf₂
        ((hoff_lt_ε kb).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
        ((hoff_lt_ε kb).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
        ((hxend_du kb).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
        ((hxend_du kb).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
        (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
        (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ii i p).1)
        (hpx₂.symm ▸ (he_dist (Gfill.inv_self i p)).1.trans_le (hbd_ii i p).1)
        (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ii i p).1)
        (hpy₂.symm ▸ (he_dist (Gfill.inv_self i p)).2.trans_le (hbd_ii i p).1)
        (hPush_av_Obs kb) (hPush_av_Obs kb)
        (hseg_eval kb x₁ x₂ hx₁ hx₂) (hseg_eval kb y₁ y₂ hy₁ hy₂)
  -- Step 10: Control-diameter envelope (`transverse_small` & `meridianB_small_with_tubNhd`) and `transverse_lf`
  let env (k : S.κ) : Set M :=
    setup.C.F.N (B.eκ k) ∪
      (Set.range (S.F' (S.whitneyPair k).firstDisc).framing ∪ Set.range (A.G (S.whitneyPair k).firstDisc).framing) ∪
      (Set.range (S.F' (S.whitneyPair k).secondDisc).framing ∪ Set.range (A.G (S.whitneyPair k).secondDisc).framing)
  have henv_small : ∀ k : S.κ, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (env k) := by
    intro k
    let δ := stage4PieceRadius_A3 η_fill
    have hFG_sm : ∀ i : ι, HasControlDiameter r (p1aPreparedDiscWhitneyRadius δ)
        (Set.range (S.F' i).framing ∪ Set.range (A.G i).framing) := fun i => by
      have hle_c : ∀ t, p1aPreparedCassonRadius δ t ≤
          chainControlRadius (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius δ)) 3 (by omega) t :=
        fun t => chainControlRadius_le_self _ (by omega) t
      have hst := hasControlDiameter_star_union (ι := Unit)
        (hasControlDiameter_mono_radius hle_c (B.hF_small i))
        (fun _ => hasControlDiameter_mono_radius hle_c (A.G_small i))
        (fun _ => ⟨(A.G i).core (Gfill.u₀ i),
          (S.F' i).range_core_subset ⟨Gfill.x₀ i, (B.hcoreF i).symm ▸ Gfill.hit₀ i⟩,
          (A.G i).range_core_subset ⟨Gfill.u₀ i, rfl⟩⟩)
      exact hasControlDiameter_mono_radius (stage3WhitneyLoopRadius_le_self _)
        (hst.mono (by rintro m (h | h); exact Or.inl h; exact Or.inr (mem_iUnion.mpr ⟨(), h⟩)))
    have hN_sm : HasControlDiameter r (p1aPreparedDiscWhitneyRadius δ) (setup.C.F.N (B.eκ k)) :=
      hasControlDiameter_mono_radius (stage3WhitneyLoopRadius_le_self _) (setup.C.F.N_small (B.eκ k))
    let pet : Bool → Set M := fun b =>
      if b then Set.range (S.F' (S.whitneyPair k).firstDisc).framing ∪ Set.range (A.G (S.whitneyPair k).firstDisc).framing
      else Set.range (S.F' (S.whitneyPair k).secondDisc).framing ∪ Set.range (A.G (S.whitneyPair k).secondDisc).framing
    have hmeet : ∀ b : Bool, (setup.C.F.N (B.eκ k) ∩ pet b).Nonempty := by
      intro b
      have hpt : (A.F (setup.col.D.pair (B.eκ k)).firstDisc).core ((setup.col.D.pair (B.eκ k)).firstPoint true) ∈
          setup.C.F.N (B.eκ k) := by
        change (A.F (setup.C.F.D.pair (B.eκ k)).firstDisc).core ((setup.C.F.D.pair (B.eκ k)).firstPoint true) ∈
          setup.C.F.N (B.eκ k)
        have hcol := (setup.itemR (B.eκ k)).pair_in_collar true
        obtain ⟨p, _, hp⟩ := hcol; rw [← hp, ← (setup.itemR (B.eκ k)).collarExt_eq p]
        exact interior_subset ((setup.itemR (B.eκ k)).collarExt_sub_N
          ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
      cases b
      · refine ⟨_, hpt, Or.inl ((S.F' _).range_core_subset ⟨(setup.col.D.pair (B.eκ k)).secondPoint true, ?_⟩)⟩
        rw [B.hcoreF, B.hpair_snd]; exact ((setup.col.D.pair (B.eκ k)).same_image true).symm
      · refine ⟨_, hpt, Or.inl ((S.F' _).range_core_subset ⟨(setup.col.D.pair (B.eκ k)).firstPoint true, ?_⟩)⟩
        rw [B.hcoreF, B.hpair_fst]
    have hstar : HasControlDiameter r (p1aFineStage3Radius δ) (setup.C.F.N (B.eκ k) ∪ ⋃ b : Bool, pet b) :=
      hasControlDiameter_star_union hN_sm (fun b => by cases b <;> exact hFG_sm _) hmeet
    have hle_δ : ∀ t, p1aFineStage3Radius δ t ≤ δ t := fun t =>
      (p1aFineStage3Radius_le_pipe δ t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans (chainControlRadius_le_self _ (by omega) t))
    refine (hasControlDiameter_mono_radius hle_δ hstar).mono ?_
    rintro m ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨true, h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨false, h⟩)
  have himg_sub_N : ∀ k : S.κ, (pkg.CC.chart k).chart.imgBall ⊆ setup.C.F.N (B.eκ k) := fun k => by
    rw [B.hchart_eq k]; exact (setup.itemC (B.eκ k)).corner_imgBall_sub_N.trans interior_subset
  have hsub_env : ∀ k : S.κ,
      (pkg.lift k).model.toThickened.thickening ∪
        Set.range (out (k, false)).M_tubed.framing ∪ Set.range (out (k, true)).M_tubed.framing ⊆ env k := by
    intro k; rintro m ((hb | hA) | hB)
    · exact Or.inl (Or.inl (himg_sub_N k (pkg.body_and_puncture_subset_imgBall k (Or.inl hb))))
    · rcases (out (k, false)).hrng_sub hA with (h | h) | h
      · exact Or.inl (Or.inl (himg_sub_N k (pkg.rawMeridianFraming_subset_imgBall k false h)))
      · exact Or.inr (Or.inl ((out (k, false)).himg_sub_F h))
      · exact Or.inr (Or.inr (swarmW12ConstPushoffSphere_range_subset _ _ _ _ ((out (k, false)).hgc_rng h)))
    · rcases (out (k, true)).hrng_sub hB with (h | h) | h
      · exact Or.inl (Or.inl (himg_sub_N k (pkg.rawMeridianFraming_subset_imgBall k true h)))
      · exact Or.inl (Or.inr (Or.inl ((out (k, true)).himg_sub_F h)))
      · exact Or.inl (Or.inr (Or.inr (swarmW12ConstPushoffSphere_range_subset _ _ _ _ ((out (k, true)).hgc_rng h))))
  have henv_lf : LocallyFinite env := by
    have hLF_union : ∀ {α : Type} {U V : α → Set M},
        LocallyFinite U → LocallyFinite V → LocallyFinite (fun a => U a ∪ V a) := fun hU hV x => by
      obtain ⟨t₁, ht₁, hf₁⟩ := hU x
      obtain ⟨t₂, ht₂, hf₂⟩ := hV x
      refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset ?_⟩
      rintro a ⟨y, hyU | hyV, hy1, hy2⟩
      · exact Or.inl ⟨y, hyU, hy1⟩
      · exact Or.inr ⟨y, hyV, hy2⟩
    have hFG_lf : LocallyFinite (fun i : ι => Set.range (S.F' i).framing ∪ Set.range (A.G i).framing) :=
      hLF_union B.hF_lf (A.FG_lf.subset fun _ => Set.subset_union_right)
    have hfib_fst : ∀ i, {k : S.κ | (S.whitneyPair k).firstDisc = i}.Finite := fun i =>
      ((hFib_fin i).image Prod.fst).subset fun k hk => ⟨(k, true), hk, rfl⟩
    have hfib_snd : ∀ i, {k : S.κ | (S.whitneyPair k).secondDisc = i}.Finite := fun i =>
      ((hFib_fin i).image Prod.fst).subset fun k hk => ⟨(k, false), hk, rfl⟩
    exact hLF_union (hLF_union (setup.C.F.N_lf.comp_injective B.eκ.injective)
      (swarmW12c_locallyFinite_reindex hFG_lf hfib_fst))
      (swarmW12c_locallyFinite_reindex hFG_lf hfib_snd)
  -- Step 11: Assemble `SwarmW12UncondMeridianTubing B ε_off`!
  let addedSet : S.κ → Bool → Set M := fun k b =>
    (swarmW12RawMerDisc B (k, b)).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
      (out (k, b)).imgBall ∪ Set.range (out (k, b)).g_clear.framing
  have hcol_clear : ∀ kb l,
      Disjoint (Set.range (out kb).M_tubed.framing) (Set.range (S.outerCollar l).collarMap) := by
    intro kb l; rw [Set.disjoint_left]; intro m hm hcol
    rcases (out kb).hrng_sub hm with (h | h) | h
    · rcases kb with ⟨k, _ | _⟩
      · exact Set.disjoint_left.mp (B.hmerA_raw_disj_collar k l) h hcol
      · exact Set.disjoint_left.mp (B.hmerB_raw_disj_collar k l) h hcol
    · exact Set.disjoint_left.mp (out kb).himg_disj_base h
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hcol⟩))))))
    · obtain ⟨⟨y, w⟩, rfl⟩ := (out kb).hgc_rng h
      obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kb y w
      exact hεd_avoid _ y w' hw'.le (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hw_eq ▸ hcol⟩)))
  have hint_core : ∀ kb,
      Disjoint ((out kb).M_tubed.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (pkg.lift kb.1).model.toThickened.coreSurface := by
    intro kb; rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ hcore
    have hthick : (out kb).M_tubed.core x ∈ (pkg.lift kb.1).model.toThickened.thickening :=
      (pkg.lift kb.1).model.toThickened.coreSurface_subset hcore
    rcases (out kb).hrng_sub ((out kb).M_tubed.range_core_subset ⟨x, rfl⟩) with (h | h) | h
    · -- Actually split by radius on `x` so `Outer` is literally `rawMer.core`!
      by_cases ho : (3 / 8 : ℝ) * (out kb).ρ_s ≤ ‖(x : Euc 2)‖
      · rw [(out kb).hcore_out x ho] at hcore
        rcases kb with ⟨k, _ | _⟩
        · exact Set.disjoint_left.mp (swarmW12_rawMer_disj_coreSurface B k).1 ⟨x, rfl⟩ hcore
        · exact Set.disjoint_left.mp (swarmW12_rawMer_disj_coreSurface B k).2 ⟨x, rfl⟩ hcore
      · by_cases ht : 1 / 2 * ((3 / 8 : ℝ) * (out kb).ρ_s) ≤ ‖(x : Euc 2)‖
        · exact Set.disjoint_left.mp (out kb).himg_disj_base
            ((out kb).hcore_tube_mem x ht (lt_of_not_ge ho))
            (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨kb.1, Or.inl hthick⟩)))))
        · have hgc : (out kb).M_tubed.core x ∈ Set.range (out kb).g_clear.framing := by
            rw [(out kb).hcore_in x (le_of_not_ge ht)]
            exact (out kb).g_clear.range_core_subset ⟨_, (out kb).hgc_flip _⟩
          obtain ⟨⟨y, w⟩, hyw⟩ := (out kb).hgc_rng hgc
          obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kb y w
          have h4 := Set.image_mono h24 ((pkg.lift kb.1).body_in_ball2 hthick)
          exact hεd_avoid _ y w' hw'.le
            (Or.inl (Or.inr (mem_iUnion.mpr ⟨kb.1, hw_eq ▸ hyw.symm ▸ h4⟩)))
    · exact Set.disjoint_left.mp (out kb).himg_disj_base h
        (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨kb.1, Or.inl hthick⟩)))))
    · obtain ⟨⟨y, w⟩, hyw⟩ := (out kb).hgc_rng h
      obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε kb y w
      have h4 := Set.image_mono h24 ((pkg.lift kb.1).body_in_ball2 hthick)
      exact hεd_avoid _ y w' hw'.le
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨kb.1, hw_eq ▸ hyw.symm ▸ h4⟩)))
  exact ⟨{
    meridianA_raw := fun k => (out (k, false)).M_raw
    meridianB_raw := fun k => (out (k, true)).M_raw
    meridianA_raw_core_eq := fun k => (out (k, false)).hraw_core
    meridianB_raw_core_eq := fun k => (out (k, true)).hraw_core
    meridianA_tubed := fun k => (out (k, false)).M_tubed
    meridianB_tubed := fun k => (out (k, true)).M_tubed
    offA := fun k => off_kb (k, false)
    offB := fun k => off_kb (k, true)
    offA_ne := fun k => hoff_ne0 (k, false)
    offB_ne := fun k => hoff_ne0 (k, true)
    gA := fun k => (out (k, false)).g_clear
    gB := fun k => (out (k, true)).g_clear
    gA_core_rng := fun k => (out (k, false)).hgc_rng_core
    gB_core_rng := fun k => (out (k, true)).hgc_rng_core
    gA_framing_sub := fun k y w => by
      obtain ⟨⟨y', w0⟩, heq⟩ := (out (k, false)).hgc_rng ⟨(y, w), rfl⟩
      obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε (k, false) y' w0
      exact ⟨y', w', lt_of_lt_of_le hw' (hεd_le_off _ (k, false) rfl), heq.symm.trans hw_eq⟩
    gB_framing_sub := fun k y w => by
      obtain ⟨⟨y', w0⟩, heq⟩ := (out (k, true)).hgc_rng ⟨(y, w), rfl⟩
      obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε (k, true) y' w0
      exact ⟨y', w', lt_of_lt_of_le hw' (hεd_le_off _ (k, true) rfl), heq.symm.trans hw_eq⟩
    meridianA_dual_prep := fun k => (out (k, false)).hprep
    meridianB_dual_prep := fun k => (out (k, true)).hprep
    meridianA_tubed_clear := fun k => (out (k, false)).hclear
    meridianB_tubed_clear := fun k => (out (k, true)).hclear
    meridianA_tubed_bij := fun k => (out (k, false)).hbij
    meridianB_tubed_bij := fun k => (out (k, true)).hbij
    meridianA_tubed_int_disj_core := fun k => hint_core (k, false)
    meridianB_tubed_int_disj_core := fun k => hint_core (k, true)
    meridianA_tubed_outer_eq := fun k p hp => (out (k, false)).hout_316 p (by linarith)
    meridianB_tubed_outer_eq := fun k p hp => (out (k, true)).hout_316 p (by linarith)
    meridianA_tubed_collar_clear := fun k l => hcol_clear (k, false) l
    meridianB_tubed_collar_clear := fun k l => hcol_clear (k, true) l
    imgBallA := fun k => (out (k, false)).imgBall
    imgBallB := fun k => (out (k, true)).imgBall
    meridianA_tubed_rng_sub := fun k => (out (k, false)).hrng_sub
    meridianB_tubed_rng_sub := fun k => (out (k, true)).hrng_sub
    imgBallA_whitney_clear := fun k =>
      (out (k, false)).himg_disj_base.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    imgBallB_whitney_clear := fun k =>
      (out (k, true)).himg_disj_base.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    pipe_and_raw_whitney_clear := fun k b => by
      cases b <;> rw [Set.disjoint_left] <;> rintro m ⟨hm, hng⟩ hW
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hW
        rcases (out (k, false)).hrng_sub hm with (h | h) | h
        · exact Set.disjoint_left.mp (B.hmerA_raw_disj_whitney k l) h hl
        · exact Set.disjoint_left.mp (out (k, false)).himg_disj_base h
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hl⟩))))))
        · exact hng h
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hW
        rcases (out (k, true)).hrng_sub hm with (h | h) | h
        · exact Set.disjoint_left.mp (B.hmerB_raw_disj_whitney k l) h hl
        · exact Set.disjoint_left.mp (out (k, true)).himg_disj_base h
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hl⟩))))))
        · exact hng h
    transverse_small := fun k => (henv_small k).mono (hsub_env k)
    meridianB_small_with_tubNhd := fun k => (henv_small k).mono (by
      rintro m (hB | ⟨z, ⟨hz2, _⟩, rfl⟩)
      · exact hsub_env k (Or.inr hB)
      · exact Or.inl (Or.inl (himg_sub_N k
          ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le ⟨z, h24 hz2, rfl⟩))))
    transverse_lf := henv_lf.subset hsub_env
    added := addedSet
    cap_cases := fun k b p => by
      by_cases h : (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖
      · left; cases b
        · exact (out (k, false)).hout_316 p h
        · exact (out (k, true)).hout_316 p h
      · right; cases b
        · exact (out (k, false)).hin_added p (lt_of_not_ge h)
        · exact (out (k, true)).hin_added p (lt_of_not_ge h)
    added_foreign_body := fun k l hkl b => by
      rw [Set.disjoint_left]; rintro m ((h | h) | h) hbody
      · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
          (by rcases b with _ | _
              · exact pkg.rawMeridianFraming_subset_imgBall k false (Set.image_subset_range _ _ h)
              · exact pkg.rawMeridianFraming_subset_imgBall k true (Set.image_subset_range _ _ h))
          (pkg.body_and_puncture_subset_imgBall l (Or.inl hbody))
      · exact Set.disjoint_left.mp (out (k, b)).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inl hbody⟩)))))
      · obtain ⟨⟨y, w⟩, hyw⟩ := (out (k, b)).hgc_rng h
        obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε (k, b) y w
        exact hεd_avoid _ y w' hw'.le
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hw_eq ▸ hyw.symm ▸ Set.image_mono h24 ((pkg.lift l).body_in_ball2 hbody)⟩)))
    added_puncture := fun k l b => by
      rw [Set.disjoint_left]; rintro m ((h | h) | h) hpunc
      · by_cases hkl : k = l
        · subst hkl; cases b
          · exact Set.disjoint_left.mp (pkg.lift k).meridianA_disjoint_puncture (Set.image_subset_range _ _ h) hpunc
          · exact Set.disjoint_left.mp (pkg.lift k).meridianB_disjoint_puncture (Set.image_subset_range _ _ h) hpunc
        · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
            (by rcases b with _ | _
                · exact pkg.rawMeridianFraming_subset_imgBall k false (Set.image_subset_range _ _ h)
                · exact pkg.rawMeridianFraming_subset_imgBall k true (Set.image_subset_range _ _ h))
            (pkg.body_and_puncture_subset_imgBall l (Or.inr hpunc))
      · exact Set.disjoint_left.mp (out (k, b)).himg_disj_base h
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, Or.inr hpunc⟩)))))
      · obtain ⟨⟨y, w⟩, hyw⟩ := (out (k, b)).hgc_rng h
        obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε (k, b) y w
        exact hεd_avoid _ y w' hw'.le
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hw_eq ▸ hyw.symm ▸ Set.image_mono h24 ((pkg.lift l).puncture_in_ball2 hpunc)⟩)))
    added_outer_meridian := fun k l b b' => by
      rw [Set.disjoint_left]; rintro m ((⟨q, hq, rfl⟩ | h) | h) ⟨p, hp, hpeq⟩
      · have hfr : (swarmW12RawMerDisc B (l, b')).framing p = (swarmW12RawMerDisc B (k, b)).framing q := by
          rcases b' with _ | _ <;> exact hpeq
        have hne : ((l, b'), p) ≠ ((k, b), q) := fun he => by
          have hpq : p = q := (Prod.mk.inj he).2
          subst hpq; linarith [show ‖(p.1 : Euc 2)‖ ≤ 3 / 8 from hq, show (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ from hp]
        exact hRaw_disj_all (l, b') (k, b) p q hne hfr
      · exact Set.disjoint_left.mp (out (k, b)).himg_disj_base h
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(l, b'), p, hp, hpeq⟩))))
      · obtain ⟨⟨y, w⟩, hyw⟩ := (out (k, b)).hgc_rng h
        obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε (k, b) y w
        have hm_ball : (A.G (swarmW12TargetDisc B (k, b))).framing (y, w') ∈
            (pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
          rw [← hw_eq, hyw, ← hpeq]
          cases b'
          · exact Set.image_mono h24 ((pkg.lift l).meridianA_in_ball2 ⟨p, rfl⟩)
          · exact Set.image_mono h24 ((pkg.lift l).meridianB_in_ball2 ⟨p, rfl⟩)
        exact hεd_avoid (swarmW12TargetDisc B (k, b)) y w' hw'.le (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hm_ball⟩)))
    cap_transverse := fun k l b b' x y hne => by
      by_cases hkb : (k, b) = (l, b')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
        have hxy : x ≠ y := fun h => hne (by subst h; rfl)
        cases b
        · exact (hSelf_all (k, false)).1 x y hxy
        · exact (hSelf_all (k, true)).1 x y hxy
      · cases b <;> cases b'
        · exact (hPair_all (k, false) (l, false) hkb).1 x y
        · exact (hPair_all (k, false) (l, true) hkb).1 x y
        · exact (hPair_all (k, true) (l, false) hkb).1 x y
        · exact (hPair_all (k, true) (l, true) hkb).1 x y
    distinct_pair_fill := fun k l b b' hne => by
      cases b <;> cases b'
      · exact (hPair_all (k, false) (l, false) hne).2
      · exact (hPair_all (k, false) (l, true) hne).2
      · exact (hPair_all (k, true) (l, false) hne).2
      · exact (hPair_all (k, true) (l, true) hne).2
    self_pair_fill := fun k b => by
      cases b
      · exact (hSelf_all (k, false)).2
      · exact (hSelf_all (k, true)).2
  }⟩

end UncondMeridianTubing

end Poincare4DModern.Core
