import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 12 — Step 3A: Regular Immersed Sphere Reparametrization & Fine Filling Upgrade

Provides standalone, **100% unconditional** differential-topology primitives for turning
`07B`/`10B1`'s `g_m` dual-sphere range-preserving tubing output directly into exact transversality,
sign-preservation, and Clause-6 `bodyObstacle_v4`-avoiding filling discs without duplicating `07B`:

1. **`swarmW12_isConnected_euc2_sdiff_finite` / `swarmW12_isConnected_sphere_sdiff_finite`**:
   removing any finite set from `Euc 2` or `SphereS2` leaves a connected open space.
2. **`swarmW12_sphere_reparam_of_range_eq`**: given two regular `CInfFramedSphere`s `g₁, g₂` with
   `range g₂.core = range g₁.core`, matching clean pole `u₀`, finite self-double points of `g₁`,
   and no triple points of `g₁`, lifts `g₂.core = g₁.core ∘ ψ` to a **global homeomorphism**
   `ψ : SphereS2 ≃ₜ SphereS2` fixing `u₀` whose stereographic chart expression `T_ψ : Euc 2 → Euc 2`
   is a global `C^∞` diffeomorphism with **constant Jacobian determinant sign** `ε ∈ {1, -1}`!
3. **`swarmW12_stereoAtInv_sign_const`**: proves `swarmW10StereoAtInv u₀` has globally constant
   orientation sign `σ ∈ {1, -1}` relative to `sphereLocalParam4D` across all of `Euc 2`.
4. **`swarmW12_sphere_constPushoff_no_triple`**: small constant normal pushoffs of a triple-point-free
   regular framed sphere remain triple-point-free.
5. **`swarmW12_upgrade_core_filling_via_reparam`**: upgrades any `chainControlRadius η_fill 3`-small
   core stereographic `G₁–G₂` filling disc avoiding closed `Obs` to a literal `whitneySegLoop` filling
   disc of diameter `< η_fill` avoiding `Obs` across arbitrary global homeomorphisms `ψ₁, ψ₂` fixing
   the perturbed poles `u_g1, u_g2` (using contractibility of `S² \ {u_g} ≃ₜ Euc 2` and
   `hasControlDiameter_star_union`).
6. **`swarmW12FineFillRadius`** and its exact scale-headroom lemmas below `η_fill`.

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FineRadius

/-- Fine core-filling radius `chainControlRadius η_fill 3`, leaving 3-link star-union headroom
to absorb both `G_i.framing`, `G_j.framing`, and both endpoint chart balls into `η_fill`. -/
def swarmW12FineFillRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius η_fill 3 (by omega)

lemma swarmW12_fineFillRadius_one_lipschitz (η_fill : ControlRadius) :
    ∀ x y : HalfLine,
      |swarmW12FineFillRadius η_fill x - swarmW12FineFillRadius η_fill y| ≤ dist x y :=
  chainControlRadius_one_lipschitz η_fill (by omega)

lemma swarmW12_rebasedOuter_fine_eq (η_fill : ControlRadius) (t : HalfLine) :
    p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) t =
      p1aRebasedOuterRadius η_fill t / 12 := by
  unfold p1aRebasedOuterRadius swarmW12FineFillRadius
  have h1 := chainControlRadius_one_lipschitz η_fill (N := 3) (by omega)
  have h2 := chainControlRadius_one_lipschitz
    (chainControlRadius η_fill 3 (by omega)) (N := 3) (by omega)
  have h3 := chainControlRadius_one_lipschitz
    (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 3 (by omega)) (N := 5) (by omega)
  have h4 := chainControlRadius_one_lipschitz
    (chainControlRadius η_fill 3 (by omega)) (N := 5) (by omega)
  rw [chainControlRadius_eq_div_of_one_lipschitz _ h3,
      chainControlRadius_eq_div_of_one_lipschitz _ h2,
      chainControlRadius_eq_div_of_one_lipschitz _ h1,
      chainControlRadius_eq_div_of_one_lipschitz _ h4,
      chainControlRadius_eq_div_of_one_lipschitz _ h1]
  norm_num; ring

lemma swarmW12_gropeTarget_le_rebasedOuter_fine (η_fill : ControlRadius) (t : HalfLine) :
    stage4GropeTargetRadius_A3 η_fill t ≤
      p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) t := by
  rw [swarmW12_rebasedOuter_fine_eq]
  unfold stage4GropeTargetRadius_A3
  have h1 : chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega) t ≤
      gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill) t / (4 * (3 : ℝ)) :=
    chainControlRadius_le _ (by omega) t
  have h2 := gropeHeightRaisingRadius_le_self (p1aRebasedOuterRadius η_fill) t
  linarith

lemma swarmW12_stage4Piece_le_chain3_outer_fine (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤
      chainControlRadius (p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill)) 3 (by omega) t := by
  have hlip : ∀ x y : HalfLine,
      |p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) x -
       p1aRebasedOuterRadius (swarmW12FineFillRadius η_fill) y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  rw [chainControlRadius_eq_div_of_one_lipschitz _ hlip, stage4PieceRadius_eq_div_A3]
  have hle := swarmW12_gropeTarget_le_rebasedOuter_fine η_fill t
  have hpos := (stage4GropeTargetRadius_A3 η_fill).pos t
  norm_num; linarith

lemma swarmW12_stage4Piece_le_pipe_fine (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤
      chainControlRadius (chainControlRadius (swarmW12FineFillRadius η_fill) 3 (by omega))
        5 (by omega) t :=
  (swarmW12_stage4Piece_le_chain3_outer_fine η_fill t).trans
    ((chainControlRadius_le_self _ (by omega) t).trans
      (chainControlRadius_le_self _ (by omega) t))

lemma swarmW12_discLoop_le_excision_fine (η_fill : ControlRadius) (t : HalfLine) :
    stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)) t ≤
      chainControlRadius (swarmW12FineFillRadius η_fill) 3 (by omega) t :=
  (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill) t).trans
    ((swarmW12_stage4Piece_le_pipe_fine η_fill t).trans
      (chainControlRadius_le_self _ (by omega) t))

lemma swarmW12_casson_le_fine (η_fill : ControlRadius) (t : HalfLine) :
    p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤
      swarmW12FineFillRadius η_fill t :=
  (swarmW02_cassonRadius_le_piece η_fill t).trans
    ((swarmW12_stage4Piece_le_pipe_fine η_fill t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t)))

end FineRadius

section PuncturedConnectedness

/-- Removing any finite set from `Euc 2` leaves a path-connected (hence connected) set. -/
lemma swarmW12_isConnected_euc2_sdiff_finite {F : Set (Euc 2)} (hF : F.Finite) :
    IsConnected (Fᶜ : Set (Euc 2)) := by
  have hne : (Fᶜ : Set (Euc 2)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at h
    have hinj : Function.Injective (fun t : ℝ => (WithLp.toLp 2 ![t, 0] : Euc 2)) := fun s t he => by
      simpa using congrArg (fun v : Euc 2 => v 0) he
    rw [h] at hF
    exact (Set.infinite_univ.image hinj.injOn) (hF.subset (Set.subset_univ _))
  refine IsPathConnected.isConnected ⟨hne.some, hne.some_mem, fun y hy => ?_⟩
  set x := hne.some
  have hx : x ∈ Fᶜ := hne.some_mem
  by_cases hxy : x = y
  · subst hxy; exact JoinedIn.refl hx
  · let d : Euc 2 := y - x
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    let perp : Euc 2 := WithLp.toLp 2 ![-d 1, d 0]
    have hdet : d 0 * perp 1 - d 1 * perp 0 ≠ 0 := by
      have : d 0 * perp 1 - d 1 * perp 0 = d 0 ^ 2 + d 1 ^ 2 := by simp [perp]; ring
      rw [this]; intro h0; apply hd_ne; ext i; fin_cases i <;> simp <;>
        nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    -- For each `p ∈ F`, at most 1 value of `t : ℝ` puts `p` on `[x, m_t]`, and at most 1 on `[m_t, y]`.
    let mid : ℝ → Euc 2 := fun t => (1 / 2 : ℝ) • (x + y) + t • perp
    let badL (p : Euc 2) : Set ℝ := {t | ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • x + s • mid t = p}
    let badR (p : Euc 2) : Set ℝ := {t | ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • mid t + s • y = p}
    have hsubL : ∀ p ∈ F, (badL p).Subsingleton := by
      intro p hp t₁ ⟨s₁, hs₁, h₁⟩ t₂ ⟨s₂, hs₂, h₂⟩
      have hne0 : ∀ (t s : ℝ), (1 - s) • x + s • mid t = p → s ≠ 0 := by
        rintro t s h rfl; simp at h; exact hx (h ▸ hp)
      have hs10 : s₁ ≠ 0 := hne0 t₁ s₁ h₁
      have hs20 : s₂ ≠ 0 := hne0 t₂ s₂ h₂
      have hlin : ∀ (t s : ℝ), (1 - s) • x + s • mid t - x = (s / 2) • d + (s * t) • perp := by
        intro t s; ext i; fin_cases i <;> simp [mid, d, perp] <;> ring
      have heq : (s₁ / 2) • d + (s₁ * t₁) • perp = (s₂ / 2) • d + (s₂ * t₂) • perp := by
        rw [← hlin, ← hlin, h₁, h₂]
      have hc0 := congrArg (fun v : Euc 2 => v 0) heq
      have hc1 := congrArg (fun v : Euc 2 => v 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
      have hds : ((s₁ - s₂) / 2) * (d 0 * perp 1 - d 1 * perp 0) = 0 := by
        calc ((s₁ - s₂) / 2) * (d 0 * perp 1 - d 1 * perp 0)
            = ((s₁ / 2 * d 0 + s₁ * t₁ * perp 0) - (s₂ / 2 * d 0 + s₂ * t₂ * perp 0)) * perp 1 -
              ((s₁ / 2 * d 1 + s₁ * t₁ * perp 1) - (s₂ / 2 * d 1 + s₂ * t₂ * perp 1)) * perp 0 := by ring
          _ = 0 := by rw [hc0, hc1]; ring
      have hs_eq : s₁ = s₂ := by
        have := (mul_eq_zero.mp hds).resolve_right hdet; linarith
      subst hs_eq
      have hdt : (s₁ * (t₁ - t₂)) * (d 0 * perp 1 - d 1 * perp 0) = 0 := by
        calc (s₁ * (t₁ - t₂)) * (d 0 * perp 1 - d 1 * perp 0)
            = d 0 * ((s₁ / 2 * d 1 + s₁ * t₁ * perp 1) - (s₁ / 2 * d 1 + s₁ * t₂ * perp 1)) -
              d 1 * ((s₁ / 2 * d 0 + s₁ * t₁ * perp 0) - (s₁ / 2 * d 0 + s₁ * t₂ * perp 0)) := by ring
          _ = 0 := by rw [hc0, hc1]; ring
      have := (mul_eq_zero.mp ((mul_eq_zero.mp hdt).resolve_right hdet)).resolve_left hs10
      linarith
    have hsubR : ∀ p ∈ F, (badR p).Subsingleton := by
      intro p hp t₁ ⟨s₁, hs₁, h₁⟩ t₂ ⟨s₂, hs₂, h₂⟩
      have hne1 : ∀ (t s : ℝ), (1 - s) • mid t + s • y = p → 1 - s ≠ 0 := by
        intro t s h h0; have : s = 1 := by linarith
        subst this; simp at h; exact hy (h ▸ hp)
      have hs11 : 1 - s₁ ≠ 0 := hne1 t₁ s₁ h₁
      have hlin : ∀ (t s : ℝ), (1 - s) • mid t + s • y - y =
          (-((1 - s) / 2)) • d + ((1 - s) * t) • perp := by
        intro t s; ext i; fin_cases i <;> simp [mid, d, perp] <;> ring
      have heq : (-((1 - s₁) / 2)) • d + ((1 - s₁) * t₁) • perp =
          (-((1 - s₂) / 2)) • d + ((1 - s₂) * t₂) • perp := by
        rw [← hlin, ← hlin, h₁, h₂]
      have hc0 := congrArg (fun v : Euc 2 => v 0) heq
      have hc1 := congrArg (fun v : Euc 2 => v 1) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
      have hds : ((s₁ - s₂) / 2) * (d 0 * perp 1 - d 1 * perp 0) = 0 := by
        calc ((s₁ - s₂) / 2) * (d 0 * perp 1 - d 1 * perp 0)
            = ((-( (1 - s₁) / 2) * d 0 + (1 - s₁) * t₁ * perp 0) -
               (-((1 - s₂) / 2) * d 0 + (1 - s₂) * t₂ * perp 0)) * perp 1 -
              ((-((1 - s₁) / 2) * d 1 + (1 - s₁) * t₁ * perp 1) -
               (-((1 - s₂) / 2) * d 1 + (1 - s₂) * t₂ * perp 1)) * perp 0 := by ring
          _ = 0 := by rw [hc0, hc1]; ring
      have hs_eq : s₁ = s₂ := by
        have := (mul_eq_zero.mp hds).resolve_right hdet; linarith
      subst hs_eq
      have hdt : ((1 - s₁) * (t₁ - t₂)) * (d 0 * perp 1 - d 1 * perp 0) = 0 := by
        calc ((1 - s₁) * (t₁ - t₂)) * (d 0 * perp 1 - d 1 * perp 0)
            = d 0 * ((-((1 - s₁) / 2) * d 1 + (1 - s₁) * t₁ * perp 1) -
                     (-((1 - s₁) / 2) * d 1 + (1 - s₁) * t₂ * perp 1)) -
              d 1 * ((-((1 - s₁) / 2) * d 0 + (1 - s₁) * t₁ * perp 0) -
                     (-((1 - s₁) / 2) * d 0 + (1 - s₁) * t₂ * perp 0)) := by ring
          _ = 0 := by rw [hc0, hc1]; ring
      have := (mul_eq_zero.mp ((mul_eq_zero.mp hdt).resolve_right hdet)).resolve_left hs11
      linarith
    have hbad_fin : (⋃ p ∈ F, badL p ∪ badR p).Finite :=
      hF.biUnion fun p hp => (hsubL p hp).finite.union (hsubR p hp).finite
    have hex_t : ∃ t : ℝ, t ∉ ⋃ p ∈ F, badL p ∪ badR p := by
      by_contra h; push Not at h
      exact Set.not_infinite.mpr (by rwa [Set.eq_univ_of_forall h] at hbad_fin) Set.infinite_univ
    obtain ⟨t, ht⟩ := hex_t
    have hsegL : JoinedIn Fᶜ x (mid t) := by
      refine ⟨{ toFun := fun s => (1 - (s : ℝ)) • x + (s : ℝ) • mid t
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun s hp => ht (mem_iUnion₂.mpr ⟨_, hp, Or.inl ⟨s.1, s.2, rfl⟩⟩)⟩
    have hsegR : JoinedIn Fᶜ (mid t) y := by
      refine ⟨{ toFun := fun s => (1 - (s : ℝ)) • mid t + (s : ℝ) • y
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun s hp => ht (mem_iUnion₂.mpr ⟨_, hp, Or.inr ⟨s.1, s.2, rfl⟩⟩)⟩
    exact hsegL.trans hsegR

/-- Removing the center from an open ball in `Euc 2` leaves a connected set. -/
lemma swarmW12_isConnected_puncturedBall2 (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ) :
    IsConnected (Metric.ball c ρ \ {c}) := by
  have hne : (Metric.ball c ρ \ {c}).Nonempty := by
    refine ⟨c + (ρ / 2) • WithLp.toLp 2 ![(1 : ℝ), 0], ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      rw [hn, mul_one]; linarith
    · intro h; have := congrArg (fun v : Euc 2 => v 0) (add_eq_left.mp h)
      simp at this; linarith
  let f : Euc 2 → Euc 2 := fun v => c + (ρ / (1 + ‖v‖)) • v
  have hcont : Continuous f := by
    refine continuous_const.add ((continuous_const.div (continuous_const.add continuous_norm)
      (fun v => by dsimp only [Pi.add_apply]; linarith [norm_nonneg v])).smul continuous_id)
  have hconn := (swarmW12_isConnected_euc2_sdiff_finite (Set.finite_singleton (0 : Euc 2))).image f
    hcont.continuousOn
  have heq : f '' ({(0 : Euc 2)}ᶜ) = Metric.ball c ρ \ {c} := by
    ext y; constructor
    · rintro ⟨v, hv, rfl⟩
      have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (by simpa using hv)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity)]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 1 + ‖v‖)]; nlinarith
      · intro h; have := smul_eq_zero.mp (add_eq_left.mp h)
        rcases this with h1 | h2
        · have : 0 < ρ / (1 + ‖v‖) := by positivity
          linarith
        · exact hv (by simpa using h2)
    · rintro ⟨hyb, hyne⟩
      set u := y - c
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hyne))
      have hu_lt : ‖u‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm, u] using hyb
      refine ⟨(1 / (ρ - ‖u‖)) • u, fun h => ?_, ?_⟩
      · have := smul_eq_zero.mp (by simpa using h : (1 / (ρ - ‖u‖)) • u = 0)
        rcases this with h1 | h2
        · have : 0 < 1 / (ρ - ‖u‖) := div_pos zero_lt_one (by linarith); linarith
        · exact hu_pos.ne' (norm_eq_zero.mpr h2)
      · dsimp only [f]
        have hnv : ‖(1 / (ρ - ‖u‖)) • u‖ = ‖u‖ / (ρ - ‖u‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
        rw [hnv, smul_smul]
        have hcoeff : ρ / (1 + ‖u‖ / (ρ - ‖u‖)) * (1 / (ρ - ‖u‖)) = 1 := by
          have hd : ρ - ‖u‖ ≠ 0 := by linarith
          field_simp [hd]; ring
        rw [hcoeff, one_smul]; simp [u]
  rwa [heq] at hconn

private def swarmW12SphereReflectCLM (x₀ : SphereS2) : Euc 3 →L[ℝ] Euc 3 where
  toFun := sphereReflectTo x₀
  map_add' u v := by
    unfold sphereReflectTo
    split_ifs
    · rfl
    · simp only [inner_add_left]
      have hsc : 2 * (inner ℝ u (x₀.1 - northPoleS2.1) + inner ℝ v (x₀.1 - northPoleS2.1)) /
            ‖x₀.1 - northPoleS2.1‖ ^ 2 =
          2 * inner ℝ u (x₀.1 - northPoleS2.1) / ‖x₀.1 - northPoleS2.1‖ ^ 2 +
            2 * inner ℝ v (x₀.1 - northPoleS2.1) / ‖x₀.1 - northPoleS2.1‖ ^ 2 := by ring
      rw [hsc, add_smul]; abel
  map_smul' c v := by
    change sphereReflectTo x₀ (c • v) = c • sphereReflectTo x₀ v
    exact sphereReflectTo_smul x₀ c v
  cont := continuous_sphereReflectTo x₀

/-- Removing any finite set from `SphereS2` leaves a connected set. -/
lemma swarmW12_isConnected_sphere_sdiff_finite {F : Set SphereS2} (hF : F.Finite) :
    IsConnected (Fᶜ : Set SphereS2) := by
  have hp_ex : ∃ p : SphereS2, p ∉ F := by
    by_contra h; push Not at h
    have hinj : Function.Injective (swarmW10StereoAtInv northPoleS2) := fun w₁ w₂ he => by
      have := congrArg (swarmW10StereoAt northPoleS2) he
      simpa [swarmW10_stereoAt_left_inv] using this
    have hinf : (Set.univ : Set SphereS2).Infinite := by
      refine Set.infinite_univ.image hinj.injOn |>.mono (Set.subset_univ _)
    exact hinf (by rwa [Set.eq_univ_of_forall h] at hF)
  obtain ⟨p, hp⟩ := hp_ex
  let G : Set (Euc 2) := swarmW10StereoAtInv p ⁻¹' F
  have hinj : Function.Injective (swarmW10StereoAtInv p) := fun w₁ w₂ he => by
    have := congrArg (swarmW10StereoAt p) he
    simpa [swarmW10_stereoAt_left_inv] using this
  have hG_fin : G.Finite := hF.preimage hinj.injOn
  have hImg_conn : IsConnected (swarmW10StereoAtInv p '' Gᶜ) :=
    (swarmW12_isConnected_euc2_sdiff_finite hG_fin).image _
      (swarmW10_continuous_stereoAtInv p).continuousOn
  have hImg_eq : swarmW10StereoAtInv p '' Gᶜ = Fᶜ \ {p} := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw, swarmW10_stereoAtInv_ne p w⟩
    · rintro ⟨hyF, hyp⟩
      refine ⟨swarmW10StereoAt p y, ?_, swarmW10_stereoAt_right_inv p hyp⟩
      change swarmW10StereoAtInv p (swarmW10StereoAt p y) ∉ F
      rwa [swarmW10_stereoAt_right_inv p hyp]
  rw [hImg_eq] at hImg_conn
  refine ⟨⟨p, hp⟩, hImg_conn.isPreconnected.subset_closure sdiff_subset ?_⟩
  intro y hy
  by_cases hyp : y = p
  · subst y
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hseq_tend : Tendsto (fun t : ℝ => swarmW10StereoAtInv p (WithLp.toLp 2 ![t, 0]))
        atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      refine ⟨max 1 (4 / δ), fun t ht => ?_⟩
      have htδ : 4 / δ ≤ t := le_trans (le_max_right _ _) ht
      have hden : stereoDenom (WithLp.toLp 2 ![t, 0]) = t ^ 2 + 1 := by
        unfold stereoDenom; simp; ring
      have hdist : dist (swarmW10StereoAtInv p (WithLp.toLp 2 ![t, 0])) p =
          ‖sphereS2HemisphereMinus (WithLp.toLp 2 ![t, 0]) - northPoleS2.1‖ := by
        change ‖swarmW12SphereReflectCLM p (sphereS2HemisphereMinus _) - p.1‖ = _
        rw [← sphereReflectTo_northPole p]
        change ‖swarmW12SphereReflectCLM p _ - swarmW12SphereReflectCLM p _‖ = _
        rw [← map_sub]
        exact sphereReflectTo_norm p _
      rw [hdist]
      have hsq : ‖sphereS2HemisphereMinus (WithLp.toLp 2 ![t, 0]) - northPoleS2.1‖ ^ 2 =
          4 / (t ^ 2 + 1) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [sphereS2HemisphereMinus, northPoleS2, hden]
        field_simp [show t ^ 2 + 1 ≠ 0 by positivity]
        simp only [sq_abs]; ring
      have hlt_sq : 4 / (t ^ 2 + 1) < δ ^ 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < t ^ 2 + 1)]
        have : 4 ≤ t * δ := (div_le_iff₀ hδ).mp htδ
        nlinarith [sq_nonneg (t * δ - 4)]
      nlinarith [hsq, hlt_sq, norm_nonneg (sphereS2HemisphereMinus (WithLp.toLp 2 ![t, 0]) - northPoleS2.1)]
    have hinf_t : {t : ℝ | swarmW10StereoAtInv p (WithLp.toLp 2 ![t, 0]) ∈ Metric.ball p ε}.Infinite := by
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hseq_tend) ε hε
      exact (Set.Ici_infinite T).mono fun t ht => Metric.mem_ball.mpr (hT t ht)
    have hbad_t : {t : ℝ | swarmW10StereoAtInv p (WithLp.toLp 2 ![t, 0]) ∈ F}.Finite := by
      refine hF.preimage (hinj.comp ?_).injOn
      intro s t he; simpa using congrArg (fun v : Euc 2 => v 0) he
    obtain ⟨t, htb, htnf⟩ := (hinf_t.sdiff hbad_t).nonempty
    exact ⟨swarmW10StereoAtInv p (WithLp.toLp 2 ![t, 0]),
      ⟨htnf, swarmW10_stereoAtInv_ne p _⟩, by rwa [dist_comm]⟩
  · exact subset_closure ⟨hy, hyp⟩

end PuncturedConnectedness

section StereoSmoothAndSign

/-- `swarmW10StereoAtInv u₀` is `C^∞` as a map `Euc 2 → Euc 3`. -/
lemma swarmW12_contDiff_stereoAtInv_val (u₀ : SphereS2) :
    ContDiff ℝ ∞ (fun w : Euc 2 => (swarmW10StereoAtInv u₀ w).1) := by
  change ContDiff ℝ ∞ (fun w : Euc 2 => swarmW12SphereReflectCLM u₀ (sphereS2HemisphereMinus w))
  have hhm : ContDiff ℝ ∞ sphereS2HemisphereMinus := by
    have h0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hden : ContDiff ℝ ∞ stereoDenom :=
      (contDiff_const.add (h0.pow 2)).add (h1.pow 2)
    have hne : ∀ w, stereoDenom w ≠ 0 := fun w => (stereoDenom_pos w).ne'
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.mul h0).div hden hne
    · exact (contDiff_const.mul h1).div hden hne
    · exact (((h0.pow 2).add (h1.pow 2)).sub contDiff_const).div hden hne
  exact (swarmW12SphereReflectCLM u₀).contDiff.comp hhm

lemma swarmW12_contDiff_hemiPlus : ContDiff ℝ ∞ sphereS2HemispherePlus := by
  have h0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hden : ContDiff ℝ ∞ stereoDenom := (contDiff_const.add (h0.pow 2)).add (h1.pow 2)
  have hne : ∀ w, stereoDenom w ≠ 0 := fun w => (stereoDenom_pos w).ne'
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul h0).div hden hne
  · exact (contDiff_const.mul h1).div hden hne
  · exact ((contDiff_const.sub (h0.pow 2)).sub (h1.pow 2)).div hden hne

lemma swarmW12_contDiff_hemiMinusOriented : ContDiff ℝ ∞ sphereS2HemisphereMinusOriented := by
  have h0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hfl : ContDiff ℝ ∞ (fun u : Euc 2 => (WithLp.toLp 2 ![u 0, -u 1] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact h0
      · exact h1.neg)
  have hhm : ContDiff ℝ ∞ sphereS2HemisphereMinus := by
    have hden : ContDiff ℝ ∞ stereoDenom := (contDiff_const.add (h0.pow 2)).add (h1.pow 2)
    have hne : ∀ w, stereoDenom w ≠ 0 := fun w => (stereoDenom_pos w).ne'
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.mul h0).div hden hne
    · exact (contDiff_const.mul h1).div hden hne
    · exact (((h0.pow 2).add (h1.pow 2)).sub contDiff_const).div hden hne
  exact hhm.comp hfl

lemma swarmW12_contDiff_sphereLocalParam4D (y : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D y) := by
  unfold sphereLocalParam4D; split_ifs
  · exact swarmW12_contDiff_hemiPlus
  · exact swarmW12_contDiff_hemiMinusOriented

lemma swarmW12_hemiPlus_inv {v : Euc 3} (hv : ‖v‖ = 1) (h2 : -1 < v 2) :
    sphereS2HemispherePlus (WithLp.toLp 2 ![v 0 / (1 + v 2), v 1 / (1 + v 2)]) = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_three, hv] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hp : 0 < 1 + v 2 := by linarith
  have hden : stereoDenom (WithLp.toLp 2 ![v 0 / (1 + v 2), v 1 / (1 + v 2)]) = 2 / (1 + v 2) := by
    unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hp.ne']; nlinarith [hsq]
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, hden] <;> field_simp [hp.ne']
  nlinarith [hsq]

lemma swarmW12_hemiMinusOriented_inv {v : Euc 3} (hv : ‖v‖ = 1) (h2 : v 2 < 1) :
    sphereS2HemisphereMinusOriented (WithLp.toLp 2 ![v 0 / (1 - v 2), -(v 1 / (1 - v 2))]) = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_three, hv] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hm : 0 < 1 - v 2 := by linarith
  have hden : stereoDenom (WithLp.toLp 2 ![v 0 / (1 - v 2), v 1 / (1 - v 2)]) = 2 / (1 - v 2) := by
    unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm.ne']; nlinarith [hsq]
  ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, hden] <;>
    field_simp [hm.ne']
  nlinarith [hsq]

lemma swarmW12_sphereLocalParam4D_coord (y : SphereS2) :
    sphereLocalParam4D y (sphereLocalCoord4D y) = y.1 := by
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with h
  · exact swarmW12_hemiPlus_inv (mem_sphere_zero_iff_norm.mp y.2) (by linarith)
  · exact swarmW12_hemiMinusOriented_inv (mem_sphere_zero_iff_norm.mp y.2) (by linarith)

lemma swarmW12_hemiPlus_left_inv (u : Euc 2) :
    let v := sphereS2HemispherePlus u
    (WithLp.toLp 2 ![v 0 / (1 + v 2), v 1 / (1 + v 2)] : Euc 2) = u := by
  have hd : stereoDenom u ≠ 0 := (stereoDenom_pos u).ne'
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom] <;>
    field_simp [hd] <;> ring

lemma swarmW12_hemiMinusOriented_left_inv (u : Euc 2) :
    let v := sphereS2HemisphereMinusOriented u
    (WithLp.toLp 2 ![v 0 / (1 - v 2), -(v 1 / (1 - v 2))] : Euc 2) = u := by
  have hd : stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) ≠ 0 := (stereoDenom_pos _).ne'
  ext i; fin_cases i <;>
    simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom] <;>
    field_simp [hd] <;> ring

private def swarmW12EqTrans (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![u 0 / (u 0 ^ 2 + u 1 ^ 2), -u 1 / (u 0 ^ 2 + u 1 ^ 2)]

private lemma swarmW12_eqTrans_det_pos {u : Euc 2} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ swarmW12EqTrans u ∧
      0 < LinearMap.det (fderiv ℝ swarmW12EqTrans u).toLinearMap := by
  have hr2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra h; apply hu; ext i; fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hden : ContDiff ℝ ∞ (fun v : Euc 2 => v 0 ^ 2 + v 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hcd : ContDiffAt ℝ ∞ swarmW12EqTrans u := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u
      (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact h0.contDiffAt.div hden.contDiffAt hr2.ne'
    · exact h1.neg.contDiffAt.div hden.contDiffAt hr2.ne'
  refine ⟨hcd, ?_⟩
  let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b2.toBasis, Matrix.det_fin_two]
  have hdiff := hcd.differentiableAt (by simp)
  have hcol : ∀ (j : Fin 2) (v : Euc 2),
      HasDerivAt (fun t : ℝ => swarmW12EqTrans (u + t • EuclideanSpace.single j 1)) v 0 →
      fderiv ℝ swarmW12EqTrans u (EuclideanSpace.single j 1) = v := fun j v hd => by
    have hg : HasDerivAt (fun t : ℝ => u + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add u
    have hf : HasFDerivAt swarmW12EqTrans (fderiv ℝ swarmW12EqTrans u)
        ((fun t : ℝ => u + t • EuclideanSpace.single j (1 : ℝ)) 0) := by
      simpa using hdiff.hasFDerivAt
    have hcd0 : HasDerivAt (swarmW12EqTrans ∘ fun t : ℝ => u + t • EuclideanSpace.single j (1 : ℝ))
        (fderiv ℝ swarmW12EqTrans u (EuclideanSpace.single j (1 : ℝ))) 0 :=
      hf.comp_hasDerivAt 0 hg
    exact hcd0.unique hd
  set r2 := u 0 ^ 2 + u 1 ^ 2
  have he0 : fderiv ℝ swarmW12EqTrans u (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![(u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2, (2 * u 0 * u 1) / r2 ^ 2] := by
    apply hcol 0
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    have hdu : HasDerivAt (fun t : ℝ => u 0 + t) 1 0 := by simpa using (hasDerivAt_id 0).const_add (u 0)
    have hdd : HasDerivAt (fun t : ℝ => (u 0 + t) ^ 2 + u 1 ^ 2) (2 * u 0) 0 := by
      simpa using ((hdu.pow 2).add_const (u 1 ^ 2))
    fin_cases i
    · have hq := hdu.div hdd (by simpa [r2] using hr2.ne')
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
      change ((1 * ((u 0 + 0) ^ 2 + u 1 ^ 2) - (u 0 + 0) * (2 * u 0)) /
        ((u 0 + 0) ^ 2 + u 1 ^ 2) ^ 2) = (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2
      dsimp only [r2]; ring
    · have hq := (hasDerivAt_const (0 : ℝ) (-u 1)).div hdd (by simpa [r2] using hr2.ne')
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
      change ((0 * ((u 0 + 0) ^ 2 + u 1 ^ 2) - (-u 1) * (2 * u 0)) /
        ((u 0 + 0) ^ 2 + u 1 ^ 2) ^ 2) = (2 * u 0 * u 1) / r2 ^ 2
      dsimp only [r2]; ring
  have he1 : fderiv ℝ swarmW12EqTrans u (EuclideanSpace.single 1 1) =
      WithLp.toLp 2 ![-(2 * u 0 * u 1) / r2 ^ 2, (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2] := by
    apply hcol 1
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    have hdu : HasDerivAt (fun t : ℝ => u 1 + t) 1 0 := by simpa using (hasDerivAt_id 0).const_add (u 1)
    have hdd : HasDerivAt (fun t : ℝ => u 0 ^ 2 + (u 1 + t) ^ 2) (2 * u 1) 0 := by
      simpa using ((hdu.pow 2).const_add (u 0 ^ 2))
    fin_cases i
    · have hq := (hasDerivAt_const (0 : ℝ) (u 0)).div hdd (by simpa [r2] using hr2.ne')
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
      change ((0 * (u 0 ^ 2 + (u 1 + 0) ^ 2) - u 0 * (2 * u 1)) /
        (u 0 ^ 2 + (u 1 + 0) ^ 2) ^ 2) = -(2 * u 0 * u 1) / r2 ^ 2
      dsimp only [r2]; ring
    · have hq := hdu.neg.div hdd (by simpa [r2] using hr2.ne')
      refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)).congr_deriv ?_
      change ((-1 * (u 0 ^ 2 + (u 1 + 0) ^ 2) - -(u 1 + 0) * (2 * u 1)) /
        (u 0 ^ 2 + (u 1 + 0) ^ 2) ^ 2) = (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2
      dsimp only [r2]; ring
  have hm : ∀ i j : Fin 2,
      LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ swarmW12EqTrans u).toLinearMap i j =
        (fderiv ℝ swarmW12EqTrans u (EuclideanSpace.single j 1)) i := fun i j => by
    rw [LinearMap.toMatrix_apply]
    have hbj : b2.toBasis j = EuclideanSpace.single j (1 : ℝ) := by
      ext m; simp [b2, EuclideanSpace.single]
    rw [hbj]; rfl
  rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0, he0, he1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid : (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2 * ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) -
      -(2 * u 0 * u 1) / r2 ^ 2 * (2 * u 0 * u 1 / r2 ^ 2) = 1 / r2 ^ 2 := by
    have hr2' : r2 ≠ 0 := hr2.ne'
    field_simp [hr2']; dsimp only [r2]; ring
  rw [hid]; positivity

private lemma swarmW12_det_ne_zero_iff_bijective {n : ℕ} (f : Euc n →L[ℝ] Euc n) :
    LinearMap.det f.toLinearMap ≠ 0 ↔ Function.Bijective f := by
  constructor
  · intro hdet
    obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det f.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective f := fun x y hxy => by
      have hx := congrArg (fun (L : Euc n →ₗ[ℝ] Euc n) => L x) u.inv_mul
      have hy := congrArg (fun (L : Euc n →ₗ[ℝ] Euc n) => L y) u.inv_mul
      simp only [Module.End.mul_apply, Module.End.one_apply, hu, ContinuousLinearMap.coe_coe] at hx hy
      rw [← hx, ← hy, hxy]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · intro hbij
    let e : Euc n ≃ₗ[ℝ] Euc n := LinearEquiv.ofBijective f.toLinearMap hbij
    have hmul : LinearMap.det f.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : f.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => e.apply_symm_apply x
      rw [hcomp, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul

/-- Locally constant nonzero continuous-derivative determinant sign on connected `Euc 2`. -/
lemma swarmW12_det_sign_const_euc2 {f : Euc 2 → Euc 2}
    (hf : ContDiff ℝ ∞ f) (hbij : ∀ w, Function.Bijective (fderiv ℝ f w)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ w : Euc 2, (if 0 < LinearMap.det (fderiv ℝ f w).toLinearMap then (1 : ℤ) else -1) = ε := by
  let g : Euc 2 → ℝ := fun w => LinearMap.det (fderiv ℝ f w).toLinearMap
  have hg_cont : Continuous g := by
    let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
    have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have hEq : g = fun w =>
        (fderiv ℝ f w (EuclideanSpace.single 0 1)) 0 *
          (fderiv ℝ f w (EuclideanSpace.single 1 1)) 1 -
        (fderiv ℝ f w (EuclideanSpace.single 1 1)) 0 *
          (fderiv ℝ f w (EuclideanSpace.single 0 1)) 1 := by
      funext w; dsimp only [g]
      rw [← LinearMap.det_toMatrix b2.toBasis, Matrix.det_fin_two]
      have hm : ∀ i j : Fin 2,
          LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ f w).toLinearMap i j =
            (fderiv ℝ f w (EuclideanSpace.single j 1)) i := fun i j => by
        rw [LinearMap.toMatrix_apply]
        have hbj : b2.toBasis j = EuclideanSpace.single j (1 : ℝ) := by
          ext m; simp [b2, EuclideanSpace.single]
        rw [hbj]; rfl
      rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0]
    rw [hEq]
    have hcomp : ∀ (i j : Fin 2), Continuous (fun w => (fderiv ℝ f w (EuclideanSpace.single j 1)) i) :=
      fun i j => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Euc 2) (EuclideanSpace.single j 1)).continuous.comp hfd_cont)
    exact ((hcomp 0 0).mul (hcomp 1 1)).sub ((hcomp 0 1).mul (hcomp 1 0))
  have hg_ne : ∀ w, g w ≠ 0 := fun w => (swarmW12_det_ne_zero_iff_bijective (fderiv ℝ f w)).mpr (hbij w)
  let Upos : Set (Euc 2) := {w | 0 < g w}
  let Uneg : Set (Euc 2) := {w | g w < 0}
  have hcov : (Set.univ : Set (Euc 2)) ⊆ Upos ∪ Uneg := fun w _ =>
    lt_or_gt_of_ne (Ne.symm (hg_ne w))
  have hdisj : Disjoint Upos Uneg := Set.disjoint_left.mpr fun _ h1 h2 => by
    change 0 < g _ at h1; change g _ < 0 at h2; linarith
  by_cases h0 : 0 < g 0
  · refine ⟨1, Or.inl rfl, fun w => ?_⟩
    have hsub := isPreconnected_univ.subset_left_of_subset_union
      (isOpen_lt continuous_const hg_cont) (isOpen_lt hg_cont continuous_const)
      hdisj hcov ⟨0, trivial, h0⟩
    have hw : 0 < LinearMap.det (fderiv ℝ f w).toLinearMap := hsub trivial
    simp only [hw, ↓reduceIte]
  · refine ⟨-1, Or.inr rfl, fun w => ?_⟩
    have h0' : g 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hg_ne 0)
    have hsub := isPreconnected_univ.subset_right_of_subset_union
      (isOpen_lt continuous_const hg_cont) (isOpen_lt hg_cont continuous_const)
      hdisj hcov ⟨0, trivial, h0'⟩
    have hw : ¬ 0 < LinearMap.det (fderiv ℝ f w).toLinearMap := not_lt.mpr (hsub trivial).le
    simp only [hw, ↓reduceIte]

/-- Global constant orientation sign of `swarmW10StereoAtInv u₀` relative to `sphereLocalParam4D`. -/
theorem swarmW12_stereoAtInv_sign_const (u₀ : SphereS2) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ w : Euc 2,
        let y := swarmW10StereoAtInv u₀ w
        let τ : Euc 2 → Euc 2 := fun v =>
          let p := (swarmW10StereoAtInv u₀ v).1
          if 0 ≤ y.1 2 then WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]
          else WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]
        ContDiffAt ℝ ∞ τ w ∧
        τ w = sphereLocalCoord4D y ∧
        (∀ᶠ v in 𝓝 w, sphereLocalParam4D y (τ v) = (swarmW10StereoAtInv u₀ v).1) ∧
        LinearMap.det (fderiv ℝ τ w).toLinearMap ≠ 0 ∧
        (if 0 < LinearMap.det (fderiv ℝ τ w).toLinearMap then (1 : ℤ) else -1) = σ := by
  let φ : Euc 2 → Euc 3 := fun v => (swarmW10StereoAtInv u₀ v).1
  have hφ_cd : ContDiff ℝ ∞ φ := swarmW12_contDiff_stereoAtInv_val u₀
  let τP : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![φ v 0 / (1 + φ v 2), φ v 1 / (1 + φ v 2)]
  let τM : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![φ v 0 / (1 - φ v 2), -(φ v 1 / (1 - φ v 2))]
  have hτP_cd : ∀ w, -1 < φ w 2 → ContDiffAt ℝ ∞ τP w := fun w hw => by
    have hp : 1 + φ w 2 ≠ 0 := by linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w
      (contDiffAt_pi.mpr fun i => ?_)
    have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun v => φ v j) w :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp w hφ_cd.contDiffAt
    fin_cases i
    · exact (hc 0).div (contDiffAt_const.add (hc 2)) hp
    · exact (hc 1).div (contDiffAt_const.add (hc 2)) hp
  have hτM_cd : ∀ w, φ w 2 < 1 → ContDiffAt ℝ ∞ τM w := fun w hw => by
    have hm : 1 - φ w 2 ≠ 0 := by linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w
      (contDiffAt_pi.mpr fun i => ?_)
    have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun v => φ v j) w :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp w hφ_cd.contDiffAt
    fin_cases i
    · exact (hc 0).div (contDiffAt_const.sub (hc 2)) hm
    · exact ((hc 1).div (contDiffAt_const.sub (hc 2)) hm).neg
  have hτP_bij : ∀ w, -1 < φ w 2 → LinearMap.det (fderiv ℝ τP w).toLinearMap ≠ 0 := fun w hw => by
    let inv : Euc 2 → Euc 2 := fun u =>
      swarmW10StereoMinusInv (sphereReflectTo u₀ (sphereS2HemispherePlus u))
    have hne : sphereReflectTo u₀ (sphereS2HemispherePlus (τP w)) ≠ northPoleS2.1 := by
      have he : sphereS2HemispherePlus (τP w) = φ w :=
        swarmW12_hemiPlus_inv (mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ w).2) hw
      rw [he]
      exact fun h => swarmW10_stereoAtInv_ne u₀ w
        ((swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ _).mp h)
    have hinv_2 : (sphereReflectTo u₀ (sphereS2HemispherePlus (τP w))) 2 ≠ 1 := by
      intro h1; apply hne
      have hsq : ‖sphereReflectTo u₀ (sphereS2HemispherePlus (τP w))‖ ^ 2 = 1 := by
        rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere _)]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      ext i; fin_cases i <;> simp [northPoleS2] <;> nlinarith
    have hinv_cd : ContDiffAt ℝ ∞ inv (τP w) := by
      let L : Euc 3 →L[ℝ] Euc 3 := swarmW12SphereReflectCLM u₀
      have hg : ContDiff ℝ ∞ (fun u => L (sphereS2HemispherePlus u)) :=
        L.contDiff.comp swarmW12_contDiff_hemiPlus
      have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun u => L (sphereS2HemispherePlus u) j) (τP w) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _ hg.contDiffAt
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hc 0).div (contDiffAt_const.sub (hc 2)) (sub_ne_zero.mpr hinv_2.symm)
      · exact (hc 1).div (contDiffAt_const.sub (hc 2)) (sub_ne_zero.mpr hinv_2.symm)
    have hev : inv ∘ τP =ᶠ[𝓝 w] id := by
      have ho : IsOpen {v : Euc 2 | -1 < φ v 2} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous)
      filter_upwards [ho.mem_nhds hw] with v hv
      change swarmW10StereoMinusInv (sphereReflectTo u₀ (sphereS2HemispherePlus (τP v))) = v
      rw [swarmW12_hemiPlus_inv (mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ v).2) hv]
      exact swarmW10_stereoAt_left_inv u₀ v
    have hc := (hinv_cd.differentiableAt (by simp)).hasFDerivAt.comp w
      ((hτP_cd w hw).differentiableAt (by simp)).hasFDerivAt
    have hfd : fderiv ℝ (inv ∘ τP) w = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [hev.fderiv_eq, fderiv_id]
    have hmul : LinearMap.det (fderiv ℝ inv (τP w)).toLinearMap *
        LinearMap.det (fderiv ℝ τP w).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det ((fderiv ℝ inv (τP w)).comp (fderiv ℝ τP w)).toLinearMap = 1
      rw [← hc.fderiv, hfd]; simp
    exact right_ne_zero_of_mul_eq_one hmul
  have hτM_bij : ∀ w, φ w 2 < 1 → LinearMap.det (fderiv ℝ τM w).toLinearMap ≠ 0 := fun w hw => by
    let inv : Euc 2 → Euc 2 := fun u =>
      swarmW10StereoMinusInv (sphereReflectTo u₀ (sphereS2HemisphereMinusOriented u))
    have hne : sphereReflectTo u₀ (sphereS2HemisphereMinusOriented (τM w)) ≠ northPoleS2.1 := by
      have he : sphereS2HemisphereMinusOriented (τM w) = φ w :=
        swarmW12_hemiMinusOriented_inv (mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ w).2) hw
      rw [he]
      exact fun h => swarmW10_stereoAtInv_ne u₀ w
        ((swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ _).mp h)
    have hinv_2 : (sphereReflectTo u₀ (sphereS2HemisphereMinusOriented (τM w))) 2 ≠ 1 := by
      intro h1; apply hne
      have hsq : ‖sphereReflectTo u₀ (sphereS2HemisphereMinusOriented (τM w))‖ ^ 2 = 1 := by
        unfold sphereS2HemisphereMinusOriented
        rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinus_mem_sphere _)]
        norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      ext i; fin_cases i <;> simp [northPoleS2] <;> nlinarith
    have hinv_cd : ContDiffAt ℝ ∞ inv (τM w) := by
      let L : Euc 3 →L[ℝ] Euc 3 := swarmW12SphereReflectCLM u₀
      have hg : ContDiff ℝ ∞ (fun u => L (sphereS2HemisphereMinusOriented u)) :=
        L.contDiff.comp swarmW12_contDiff_hemiMinusOriented
      have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun u => L (sphereS2HemisphereMinusOriented u) j) (τM w) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _ hg.contDiffAt
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hc 0).div (contDiffAt_const.sub (hc 2)) (sub_ne_zero.mpr hinv_2.symm)
      · exact (hc 1).div (contDiffAt_const.sub (hc 2)) (sub_ne_zero.mpr hinv_2.symm)
    have hev : inv ∘ τM =ᶠ[𝓝 w] id := by
      have ho : IsOpen {v : Euc 2 | φ v 2 < 1} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous) continuous_const
      filter_upwards [ho.mem_nhds hw] with v hv
      change swarmW10StereoMinusInv (sphereReflectTo u₀ (sphereS2HemisphereMinusOriented (τM v))) = v
      rw [swarmW12_hemiMinusOriented_inv (mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ v).2) hv]
      exact swarmW10_stereoAt_left_inv u₀ v
    have hc := (hinv_cd.differentiableAt (by simp)).hasFDerivAt.comp w
      ((hτM_cd w hw).differentiableAt (by simp)).hasFDerivAt
    have hfd : fderiv ℝ (inv ∘ τM) w = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [hev.fderiv_eq, fderiv_id]
    have hmul : LinearMap.det (fderiv ℝ inv (τM w)).toLinearMap *
        LinearMap.det (fderiv ℝ τM w).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det ((fderiv ℝ inv (τM w)).comp (fderiv ℝ τM w)).toLinearMap = 1
      rw [← hc.fderiv, hfd]; simp
    exact right_ne_zero_of_mul_eq_one hmul
  have hoverlap : ∀ w, -1 < φ w 2 → φ w 2 < 1 →
      (0 < LinearMap.det (fderiv ℝ τP w).toLinearMap ↔
       0 < LinearMap.det (fderiv ℝ τM w).toLinearMap) := by
    intro w hlo hhi
    have hτP_ne : τP w ≠ 0 := by
      intro h0
      have hsq : φ w 0 ^ 2 + φ w 1 ^ 2 + φ w 2 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (φ w)
        rw [Fin.sum_univ_three, mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ w).2] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hc0 := congrArg (fun v : Euc 2 => v 0) h0
      have hc1 := congrArg (fun v : Euc 2 => v 1) h0
      simp only [τP, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.zero_apply, div_eq_zero_iff] at hc0 hc1
      have hp : 1 + φ w 2 ≠ 0 := by linarith
      have hx0 : φ w 0 = 0 := hc0.resolve_right hp
      have hx1 : φ w 1 = 0 := hc1.resolve_right hp
      nlinarith
    obtain ⟨heq_cd, heq_pos⟩ := swarmW12_eqTrans_det_pos hτP_ne
    have hev : τM =ᶠ[𝓝 w] swarmW12EqTrans ∘ τP := by
      have ho : IsOpen {v : Euc 2 | -1 < φ v 2 ∧ φ v 2 < 1} :=
        (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous)).inter
          (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous) continuous_const)
      filter_upwards [ho.mem_nhds ⟨hlo, hhi⟩] with v ⟨hvlo, hvhi⟩
      have hsq : φ v 0 ^ 2 + φ v 1 ^ 2 + φ v 2 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (φ v)
        rw [Fin.sum_univ_three, mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ v).2] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have h1 : 1 + φ v 2 ≠ 0 := by linarith
      have h2 : 1 - φ v 2 ≠ 0 := by linarith
      have hnum : φ v 0 ^ 2 + φ v 1 ^ 2 = (1 - φ v 2) * (1 + φ v 2) := by nlinarith [hsq]
      have hden_eq : (φ v 0 / (1 + φ v 2)) ^ 2 + (φ v 1 / (1 + φ v 2)) ^ 2 =
          (1 - φ v 2) / (1 + φ v 2) := by
        field_simp [h1]; nlinarith [hnum]
      ext i; fin_cases i <;>
        simp only [τM, τP, swarmW12EqTrans, Function.comp_apply, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq] <;>
        (field_simp [h1, h2])
    have hfd : fderiv ℝ τM w = (fderiv ℝ swarmW12EqTrans (τP w)).comp (fderiv ℝ τP w) := by
      rw [hev.fderiv_eq]
      exact ((heq_cd.differentiableAt (by simp)).hasFDerivAt.comp w
        ((hτP_cd w hlo).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hdet : LinearMap.det (fderiv ℝ τM w).toLinearMap =
        LinearMap.det (fderiv ℝ swarmW12EqTrans (τP w)).toLinearMap *
          LinearMap.det (fderiv ℝ τP w).toLinearMap := by
      rw [hfd]; exact LinearMap.det_comp _ _
    rw [hdet]; exact (mul_pos_iff_of_pos_left heq_pos).symm
  -- Locally constant sign on connected `Euc 2`
  let sgnP (w : Euc 2) : Prop :=
    if 0 ≤ φ w 2 then 0 < LinearMap.det (fderiv ℝ τP w).toLinearMap
    else 0 < LinearMap.det (fderiv ℝ τM w).toLinearMap
  have hdet_cont : ∀ (g : Euc 2 → Euc 2) {w : Euc 2}, ContDiffAt ℝ ∞ g w →
      ContinuousAt (fun v => LinearMap.det (fderiv ℝ g v).toLinearMap) w := fun g w hg => by
    let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
    have hfd := hg.continuousAt_fderiv (by simp)
    have hEq : (fun v => LinearMap.det (fderiv ℝ g v).toLinearMap) = fun v =>
        (fderiv ℝ g v (EuclideanSpace.single 0 1)) 0 * (fderiv ℝ g v (EuclideanSpace.single 1 1)) 1 -
        (fderiv ℝ g v (EuclideanSpace.single 1 1)) 0 * (fderiv ℝ g v (EuclideanSpace.single 0 1)) 1 := by
      funext v; rw [← LinearMap.det_toMatrix b2.toBasis, Matrix.det_fin_two]
      have hm : ∀ i j : Fin 2,
          LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ g v).toLinearMap i j =
            (fderiv ℝ g v (EuclideanSpace.single j 1)) i := fun i j => by
        rw [LinearMap.toMatrix_apply]
        have hbj : b2.toBasis j = EuclideanSpace.single j (1 : ℝ) := by
          ext m; simp [b2, EuclideanSpace.single]
        rw [hbj]; rfl
      rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0]
    rw [hEq]
    have hc : ∀ i j : Fin 2, ContinuousAt (fun v => (fderiv ℝ g v (EuclideanSpace.single j 1)) i) w :=
      fun i j => ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ (Euc 2) (EuclideanSpace.single j 1)).continuous).continuousAt.comp hfd
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have hsgn_open : ∀ b : Bool, IsOpen {w : Euc 2 | decide (sgnP w) = b} := by
    intro b; rw [isOpen_iff_mem_nhds]; intro w hw
    have hc2 : Continuous (fun v => φ v 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous
    by_cases h2 : 0 ≤ φ w 2
    · have hlo : -1 < φ w 2 := by linarith
      have hne := hτP_bij w hlo
      have hnh1 : {v | -1 < φ v 2} ∈ 𝓝 w := (isOpen_lt continuous_const hc2).mem_nhds hlo
      have hnh2 : {v | 0 < LinearMap.det (fderiv ℝ τP v).toLinearMap ↔
          0 < LinearMap.det (fderiv ℝ τP w).toLinearMap} ∈ 𝓝 w := by
        rcases lt_or_gt_of_ne (Ne.symm hne) with hp | hn
        · filter_upwards [(hdet_cont τP (hτP_cd w hlo)).eventually (isOpen_Ioi.mem_nhds hp)] with v hv
          exact iff_of_true hv hp
        · filter_upwards [(hdet_cont τP (hτP_cd w hlo)).eventually (isOpen_Iio.mem_nhds hn)] with v hv
          exact iff_of_false (not_lt.mpr hv.le) (not_lt.mpr hn.le)
      filter_upwards [Filter.inter_mem hnh1 hnh2] with v ⟨hvlo, hviff⟩
      change decide (sgnP v) = b; rw [← hw]; congr 1
      dsimp only [sgnP]; simp only [h2, ↓reduceIte]
      split_ifs with hv2
      · exact propext hviff
      · exact propext ((hoverlap v hvlo (by linarith)).symm.trans hviff)
    · have hhi : φ w 2 < 1 := by linarith
      have hne := hτM_bij w hhi
      have hnh1 : {v | φ v 2 < 1} ∈ 𝓝 w := (isOpen_lt hc2 continuous_const).mem_nhds hhi
      have hnh2 : {v | 0 < LinearMap.det (fderiv ℝ τM v).toLinearMap ↔
          0 < LinearMap.det (fderiv ℝ τM w).toLinearMap} ∈ 𝓝 w := by
        rcases lt_or_gt_of_ne (Ne.symm hne) with hp | hn
        · filter_upwards [(hdet_cont τM (hτM_cd w hhi)).eventually (isOpen_Ioi.mem_nhds hp)] with v hv
          exact iff_of_true hv hp
        · filter_upwards [(hdet_cont τM (hτM_cd w hhi)).eventually (isOpen_Iio.mem_nhds hn)] with v hv
          exact iff_of_false (not_lt.mpr hv.le) (not_lt.mpr hn.le)
      filter_upwards [Filter.inter_mem hnh1 hnh2] with v ⟨hvhi, hviff⟩
      change decide (sgnP v) = b; rw [← hw]; congr 1
      dsimp only [sgnP]; simp only [h2, ↓reduceIte]
      split_ifs with hv2
      · exact propext ((hoverlap v (by linarith) hvhi).trans hviff)
      · exact propext hviff
  have hall : ∀ w : Euc 2, sgnP w ↔ sgnP 0 := by
    have hcov : (Set.univ : Set (Euc 2)) ⊆
        {w | decide (sgnP w) = true} ∪ {w | decide (sgnP w) = false} :=
      fun w _ => by
        change decide (sgnP w) = true ∨ decide (sgnP w) = false
        cases decide (sgnP w) <;> simp
    have hdisj : Disjoint {w | decide (sgnP w) = true} {w | decide (sgnP w) = false} :=
      Set.disjoint_left.mpr fun _ h1 h2 => by simp_all
    by_cases h0 : sgnP 0
    · have hs := isPreconnected_univ.subset_left_of_subset_union (hsgn_open true) (hsgn_open false)
        hdisj hcov ⟨0, trivial, by simp [h0]⟩
      exact fun w => iff_of_true (of_decide_eq_true (hs trivial)) h0
    · have hs := isPreconnected_univ.subset_right_of_subset_union (hsgn_open true) (hsgn_open false)
        hdisj hcov ⟨0, trivial, by simp [h0]⟩
      exact fun w => iff_of_false (of_decide_eq_false (hs trivial)) h0
  refine ⟨if sgnP 0 then 1 else -1, by split_ifs <;> simp, fun w => ?_⟩
  have hc2 : Continuous (fun v => φ v 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hφ_cd.continuous
  dsimp only
  by_cases h2 : 0 ≤ φ w 2
  · have h2' : 0 ≤ (swarmW10StereoAtInv u₀ w).1 2 := h2
    simp only [h2', ↓reduceIte]
    refine ⟨hτP_cd w (by linarith), by simp [sphereLocalCoord4D, h2'], ?_,
      hτP_bij w (by linarith), ?_⟩
    · filter_upwards [(isOpen_lt continuous_const hc2).mem_nhds (show -1 < φ w 2 by linarith)] with v hv
      unfold sphereLocalParam4D; simp only [h2', ↓reduceIte]
      exact swarmW12_hemiPlus_inv (mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ v).2) hv
    · have hw := hall w; dsimp only [sgnP] at hw; simp only [h2, ↓reduceIte] at hw
      change (if 0 < LinearMap.det (fderiv ℝ τP w).toLinearMap then (1 : ℤ) else -1) = _
      by_cases hp : sgnP 0
      · have hpos : 0 < LinearMap.det (fderiv ℝ τP w).toLinearMap := hw.mpr hp
        simp only [hp, hpos, ↓reduceIte]
      · have hneg : ¬ 0 < LinearMap.det (fderiv ℝ τP w).toLinearMap := fun h => hp (hw.mp h)
        simp only [hp, hneg, ↓reduceIte]
  · have h2' : ¬ 0 ≤ (swarmW10StereoAtInv u₀ w).1 2 := h2
    simp only [h2', ↓reduceIte]
    refine ⟨hτM_cd w (by linarith), by simp [sphereLocalCoord4D, h2'], ?_,
      hτM_bij w (by linarith), ?_⟩
    · filter_upwards [(isOpen_lt hc2 continuous_const).mem_nhds (show φ w 2 < 1 by linarith)] with v hv
      unfold sphereLocalParam4D; simp only [h2', ↓reduceIte]
      exact swarmW12_hemiMinusOriented_inv (mem_sphere_zero_iff_norm.mp (swarmW10StereoAtInv u₀ v).2) hv
    · have hw := hall w; dsimp only [sgnP] at hw; simp only [h2, ↓reduceIte] at hw
      change (if 0 < LinearMap.det (fderiv ℝ τM w).toLinearMap then (1 : ℤ) else -1) = _
      by_cases hp : sgnP 0
      · have hpos : 0 < LinearMap.det (fderiv ℝ τM w).toLinearMap := hw.mpr hp
        simp only [hp, hpos, ↓reduceIte]
      · have hneg : ¬ 0 < LinearMap.det (fderiv ℝ τM w).toLinearMap := fun h => hp (hw.mp h)
        simp only [hp, hneg, ↓reduceIte]

end StereoSmoothAndSign

section SphereReparam

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

private lemma swarmW12_sphere_local_chart (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (y : SphereS2) :
    ∃ (r_b : ℝ) (e : OpenPartialHomeomorph M Euc4),
      0 < r_b ∧
      e.target = Metric.ball (euc2ProdToEuc4 (sphereLocalCoord4D y, 0)) r_b ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source ∧
      (∀ z ∈ e.target, e.symm z = sphereLocalFramedMap4D g y z) ∧
      (∀ z ∈ e.target, e (sphereLocalFramedMap4D g y z) = z) ∧
      (∀ u ∈ Metric.ball (sphereLocalCoord4D y) r_b,
        g.core ⟨sphereLocalParam4D y u, swarmW09C_sphereLocalParam4D_mem_sphere y u⟩ ∈ e.source ∧
        e (g.core ⟨sphereLocalParam4D y u, swarmW09C_sphereLocalParam4D_mem_sphere y u⟩) =
          euc2ProdToEuc4 (u, 0)) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, 0)
  have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y) :=
    g.contMDiff_extMap.comp ((((swarmW12_contDiff_sphereLocalParam4D y).comp
      (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff)
  have hbij0 : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (sphereLocalFramedMap4D g y z₀) ∘ sphereLocalFramedMap4D g y) z₀) := by
    have heq : sphereLocalFramedMap4D g y z₀ = g.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      dsimp only [sphereLocalFramedMap4D, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        swarmW12_sphereLocalParam4D_coord]
      exact g.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
    rw [heq]; exact hg_bij y ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨U_inj, hU_nhds, hU_inj⟩ := locally_inj_of_bijective_fderiv
    (hsm.contMDiffAt (x := z₀)) hbij0
  let c₀ := chartAt Euc4 (sphereLocalFramedMap4D g y z₀)
  have hc₀_max : c₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hc₀_cd : ContDiffAt ℝ ∞ (c₀ ∘ sphereLocalFramedMap4D g y) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := sphereLocalFramedMap4D g y z₀)).contMDiffAt
        (c₀.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hsm.contMDiffAt)
  have hW_nhds : {z | sphereLocalFramedMap4D g y z ∈ c₀.source ∧
      Function.Bijective (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z)} ∈ 𝓝 z₀ := by
    have hsrc_nhds : sphereLocalFramedMap4D g y ⁻¹' c₀.source ∈ 𝓝 z₀ :=
      hsm.continuous.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds (mem_chart_source Euc4 _))
    have hdet_ne0 : LinearMap.det (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z₀).toLinearMap ≠ 0 :=
      (swarmW12_det_ne_zero_iff_bijective _).mpr hbij0
    let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
    have hdet_cont : ContinuousAt
        (fun z => LinearMap.det (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z).toLinearMap) z₀ := by
      have hEq : (fun z => LinearMap.det (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z).toLinearMap) =
          fun z => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin 4, (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z (b4.toBasis i)) (σ i) := by
        funext z
        rw [← LinearMap.det_toMatrix b4.toBasis, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [LinearMap.toMatrix_apply]; rfl
      rw [hEq]
      have hfd_c := hc₀_cd.continuousAt_fderiv (by simp)
      have hent : ∀ i j : Fin 4, ContinuousAt
          (fun z => (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z (b4.toBasis i)) j) z₀ :=
        fun i j => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (ContinuousLinearMap.apply ℝ Euc4 (b4.toBasis i)).continuous).continuousAt.comp hfd_c
      have hterm : ∀ σ : Equiv.Perm (Fin 4), ContinuousAt (fun z =>
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin 4, (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z (b4.toBasis i)) (σ i)) z₀ :=
        fun σ => continuousAt_const.mul (by
          simp only [Fin.prod_univ_four]
          exact (((hent 0 (σ 0)).mul (hent 1 (σ 1))).mul (hent 2 (σ 2))).mul (hent 3 (σ 3)))
      have hsum : ∀ s : Finset (Equiv.Perm (Fin 4)), ContinuousAt (fun z =>
          ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin 4, (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z (b4.toBasis i)) (σ i)) z₀ :=
        fun s => Finset.induction_on s continuousAt_const fun a s ha ih => by
          have : (fun z => ∑ σ ∈ insert a s, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin 4, (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z (b4.toBasis i)) (σ i)) =
              fun z => ((Equiv.Perm.sign a : ℤ) : ℝ) *
                (∏ i : Fin 4, (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z (b4.toBasis i)) (a i)) +
                ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                  ∏ i : Fin 4, (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z (b4.toBasis i)) (σ i) :=
            funext fun z => Finset.sum_insert ha
          rw [this]; exact (hterm a).add ih
      exact hsum Finset.univ
    have hbij_nhds : {z | Function.Bijective (fderiv ℝ (c₀ ∘ sphereLocalFramedMap4D g y) z)} ∈ 𝓝 z₀ := by
      filter_upwards [hdet_cont.eventually (isOpen_ne.mem_nhds hdet_ne0)] with z hz
      exact (swarmW12_det_ne_zero_iff_bijective _).mp hz
    exact Filter.inter_mem hsrc_nhds hbij_nhds
  obtain ⟨r_b, hr_pos, hBsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_nhds hW_nhds)
  have hBbij : ∀ z ∈ Metric.ball z₀ r_b,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (sphereLocalFramedMap4D g y z) ∘
        sphereLocalFramedMap4D g y) z) := fun z hz =>
    (bijective_fderiv_iff_chart_4d (hsm.contMDiffAt (x := z)) hc₀_max (hBsub hz).2.1).mpr (hBsub hz).2.2
  obtain ⟨e, he_max, he_src, he_tgt, he_symm, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball
      hsm.contMDiffOn (hU_inj.mono fun z hz => (hBsub hz).1) hBbij
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he_max
  refine ⟨r_b, e, hr_pos, he_tgt, he_sm, he_tgt ▸ he_symm, he_tgt ▸ he_apply, fun u hu => ?_⟩
  have hzu : euc2ProdToEuc4 (u, 0) ∈ Metric.ball z₀ r_b := by
    rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
    have hsub : euc2ProdToEuc4 (u, 0) - z₀ = euc2ProdToEuc4 (u - sphereLocalCoord4D y, 0) := by
      ext i; fin_cases i <;> simp [z₀, euc2ProdToEuc4]
    rw [hsub]
    have hn : ‖euc2ProdToEuc4 (u - sphereLocalCoord4D y, 0)‖ = ‖u - sphereLocalCoord4D y‖ := by
      have hsq : ‖euc2ProdToEuc4 (u - sphereLocalCoord4D y, 0)‖ ^ 2 = ‖u - sphereLocalCoord4D y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u - sphereLocalCoord4D y, 0)),
        norm_nonneg (u - sphereLocalCoord4D y)]
    rwa [hn]
  have hcore : g.core ⟨sphereLocalParam4D y u, swarmW09C_sphereLocalParam4D_mem_sphere y u⟩ =
      sphereLocalFramedMap4D g y (euc2ProdToEuc4 (u, 0)) := by
    dsimp only [sphereLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (g.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
  rw [hcore]
  exact ⟨he_src ▸ ⟨_, hzu, rfl⟩, he_apply _ hzu⟩

private lemma swarmW12_sphere_param_isOpen_ball (y : SphereS2) {r : ℝ} (_hr : 0 < r) :
    IsOpen ((fun u => (⟨sphereLocalParam4D y u,
      swarmW09C_sphereLocalParam4D_mem_sphere y u⟩ : SphereS2)) ''
      Metric.ball (sphereLocalCoord4D y) r) := by
  unfold sphereLocalParam4D; split_ifs with h
  · let U : Set SphereS2 := {p | -1 < p.1 2 ∧
      (WithLp.toLp 2 ![p.1 0 / (1 + p.1 2), p.1 1 / (1 + p.1 2)] : Euc 2) ∈
        Metric.ball (sphereLocalCoord4D y) r}
    have hUo : IsOpen U := by
      let V : Set SphereS2 := {p | -1 < p.1 2}
      have hVo : IsOpen V := isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
      have hc : ContinuousOn (fun p : SphereS2 =>
          (WithLp.toLp 2 ![p.1 0 / (1 + p.1 2), p.1 1 / (1 + p.1 2)] : Euc 2)) V :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr fun i => by
            have hp : ∀ j : Fin 3, ContinuousOn (fun p : SphereS2 => p.1 j) V :=
              fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).continuousOn
            fin_cases i
            · exact (hp 0).div (continuousOn_const.add (hp 2)) (fun p hpv => by
                change -1 < p.1 2 at hpv; linarith)
            · exact (hp 1).div (continuousOn_const.add (hp 2)) (fun p hpv => by
                change -1 < p.1 2 at hpv; linarith))
      exact hc.isOpen_inter_preimage hVo Metric.isOpen_ball
    convert hUo using 1; ext p; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, by simpa [swarmW12_hemiPlus_left_inv u] using hu⟩
      change -1 < (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u
      rw [lt_div_iff₀ (stereoDenom_pos u)]; unfold stereoDenom; linarith
    · rintro ⟨hp2, hpb⟩
      exact ⟨_, hpb, Subtype.ext (swarmW12_hemiPlus_inv (mem_sphere_zero_iff_norm.mp p.2) hp2)⟩
  · let U : Set SphereS2 := {p | p.1 2 < 1 ∧
      (WithLp.toLp 2 ![p.1 0 / (1 - p.1 2), -(p.1 1 / (1 - p.1 2))] : Euc 2) ∈
        Metric.ball (sphereLocalCoord4D y) r}
    have hUo : IsOpen U := by
      let V : Set SphereS2 := {p | p.1 2 < 1}
      have hVo : IsOpen V := isOpen_lt
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
      have hc : ContinuousOn (fun p : SphereS2 =>
          (WithLp.toLp 2 ![p.1 0 / (1 - p.1 2), -(p.1 1 / (1 - p.1 2))] : Euc 2)) V :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr fun i => by
            have hp : ∀ j : Fin 3, ContinuousOn (fun p : SphereS2 => p.1 j) V :=
              fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).continuousOn
            fin_cases i
            · exact (hp 0).div (continuousOn_const.sub (hp 2)) (fun p hpv => by
                change p.1 2 < 1 at hpv; dsimp only [Pi.sub_apply]; linarith)
            · exact ((hp 1).div (continuousOn_const.sub (hp 2)) (fun p hpv => by
                change p.1 2 < 1 at hpv; dsimp only [Pi.sub_apply]; linarith)).neg)
      exact hc.isOpen_inter_preimage hVo Metric.isOpen_ball
    convert hUo using 1; ext p; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, by simpa [swarmW12_hemiMinusOriented_left_inv u] using hu⟩
      change (u 0 ^ 2 + (-u 1) ^ 2 - 1) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) < 1
      rw [div_lt_iff₀ (stereoDenom_pos _)]; unfold stereoDenom; simp; linarith
    · rintro ⟨hp2, hpb⟩
      exact ⟨_, hpb, Subtype.ext (swarmW12_hemiMinusOriented_inv (mem_sphere_zero_iff_norm.mp p.2) hp2)⟩

private lemma swarmW12_sphere_param_inj (y : SphereS2) :
    Function.Injective (fun u => (⟨sphereLocalParam4D y u,
      swarmW09C_sphereLocalParam4D_mem_sphere y u⟩ : SphereS2)) := by
  intro u₁ u₂ h
  have h1 := congrArg Subtype.val h
  dsimp only [sphereLocalParam4D] at h1
  split_ifs at h1
  · have := congrArg (fun v : Euc 3 => (WithLp.toLp 2 ![v 0 / (1 + v 2), v 1 / (1 + v 2)] : Euc 2)) h1
    simpa [swarmW12_hemiPlus_left_inv] using this
  · have := congrArg (fun v : Euc 3 => (WithLp.toLp 2 ![v 0 / (1 - v 2), -(v 1 / (1 - v 2))] : Euc 2)) h1
    simpa [swarmW12_hemiMinusOriented_left_inv] using this

private lemma swarmW12_sphere_fiber_finite (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (m : M) : (g.core ⁻¹' {m}).Finite := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hcl : IsCompact (g.core ⁻¹' {m}) :=
    (isClosed_singleton.preimage g.core.continuous).isCompact
  have hcov : ∀ y ∈ g.core ⁻¹' {m}, ∃ U : Set SphereS2, IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, g.core z = m → z = y := by
    intro y hy
    obtain ⟨r_b, e, hr_pos, _, _, _, _, heu⟩ := swarmW12_sphere_local_chart g hg_bij y
    let param : Euc 2 → SphereS2 := fun u =>
      ⟨sphereLocalParam4D y u, swarmW09C_sphereLocalParam4D_mem_sphere y u⟩
    refine ⟨param '' Metric.ball (sphereLocalCoord4D y) r_b,
      swarmW12_sphere_param_isOpen_ball y hr_pos,
      ⟨sphereLocalCoord4D y, Metric.mem_ball_self hr_pos,
        Subtype.ext (swarmW12_sphereLocalParam4D_coord y)⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ hz
    have h1 := (heu u hu).2
    have h2 := (heu (sphereLocalCoord4D y) (Metric.mem_ball_self hr_pos)).2
    have hy' : param (sphereLocalCoord4D y) = y := Subtype.ext (swarmW12_sphereLocalParam4D_coord y)
    rw [show g.core (param u) = g.core (param (sphereLocalCoord4D y)) by
      rw [hy']; exact hz.trans hy.symm] at h1
    have hu_eq : u = sphereLocalCoord4D y := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
        congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) (h1.symm.trans h2)
    rw [hu_eq, hy']
  choose U hUo hyU hUuniq using fun y : (g.core ⁻¹' {m}) => hcov y.1 y.2
  obtain ⟨t, ht⟩ := hcl.elim_finite_subcover (fun y : (g.core ⁻¹' {m}) => U y) hUo
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩)
  refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
  obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp (ht hz)
  exact ⟨y, hyt, (hUuniq y z hzy hz).symm⟩

private lemma swarmW12_local_lift_smooth (g₁ g₂ : CInfFramedSphere M K)
    (hg₂_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g₂.framing (y, v)) ∘ sphereLocalFramedMap4D g₂ y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {ψ : SphereS2 → SphereS2} {y₀ : SphereS2} {r_x : ℝ} {e : OpenPartialHomeomorph M Euc4}
    (hsm_e : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source)
    (hsymm_e : ∀ z ∈ e.target, e.symm z = sphereLocalFramedMap4D g₁ (ψ y₀) z)
    (heu : ∀ u ∈ Metric.ball (sphereLocalCoord4D (ψ y₀)) r_x,
      g₁.core ⟨sphereLocalParam4D (ψ y₀) u, swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀) u⟩ ∈ e.source ∧
      e (g₁.core ⟨sphereLocalParam4D (ψ y₀) u, swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀) u⟩) =
        euc2ProdToEuc4 (u, 0))
    (heq : ∀ y, g₂.core y = g₁.core (ψ y))
    (hmaps : ∀ᶠ y in 𝓝 y₀, ψ y ∈ (fun u => (⟨sphereLocalParam4D (ψ y₀) u,
      swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀) u⟩ : SphereS2)) ''
        Metric.ball (sphereLocalCoord4D (ψ y₀)) r_x) :
    let h : Euc 2 → Euc 2 := fun v => (euc4ToEuc2Prod (e (sphereLocalCoreMap4D g₂ y₀ v))).1
    ContDiffAt ℝ ∞ h (sphereLocalCoord4D y₀) ∧
    Function.Bijective (fderiv ℝ h (sphereLocalCoord4D y₀)) ∧
    ContinuousAt ψ y₀ ∧
    (∀ᶠ v in 𝓝 (sphereLocalCoord4D y₀),
      ψ ⟨sphereLocalParam4D y₀ v, swarmW09C_sphereLocalParam4D_mem_sphere y₀ v⟩ =
        ⟨sphereLocalParam4D (ψ y₀) (h v), swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀) (h v)⟩) := by
  intro h
  let p₁ : Euc 2 → SphereS2 := fun u =>
    ⟨sphereLocalParam4D (ψ y₀) u, swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀) u⟩
  let p₂ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereLocalParam4D y₀ v, swarmW09C_sphereLocalParam4D_mem_sphere y₀ v⟩
  have hp₂_cont : Continuous p₂ := (swarmW12_contDiff_sphereLocalParam4D y₀).continuous.subtype_mk _
  have hp₂0 : p₂ (sphereLocalCoord4D y₀) = y₀ := Subtype.ext (swarmW12_sphereLocalParam4D_coord y₀)
  have hmaps_v : ∀ᶠ v in 𝓝 (sphereLocalCoord4D y₀),
      ∃ u ∈ Metric.ball (sphereLocalCoord4D (ψ y₀)) r_x, ψ (p₂ v) = p₁ u := by
    have h1 : ∀ᶠ v in 𝓝 (sphereLocalCoord4D y₀), ψ (p₂ v) ∈ p₁ '' Metric.ball (sphereLocalCoord4D (ψ y₀)) r_x :=
      hp₂_cont.continuousAt.eventually (by rw [hp₂0]; exact hmaps)
    exact h1.mono fun v ⟨u, hu, he⟩ => ⟨u, hu, he.symm⟩
  have hev_eq : ∀ᶠ v in 𝓝 (sphereLocalCoord4D y₀),
      ψ (p₂ v) = p₁ (h v) ∧
      sphereLocalCoreMap4D g₂ y₀ v ∈ e.source ∧
      e (sphereLocalCoreMap4D g₂ y₀ v) = euc2ProdToEuc4 (h v, 0) := by
    filter_upwards [hmaps_v] with v ⟨u, hu, hψ⟩
    have hc2 : sphereLocalCoreMap4D g₂ y₀ v = g₁.core (p₁ u) := by
      rw [← hψ, ← heq]; exact g₂.extMap_eq (p₂ v) ⟨0, mem_closedBall_self zero_le_one⟩
    have hv_src : sphereLocalCoreMap4D g₂ y₀ v ∈ e.source := hc2 ▸ (heu u hu).1
    have hv_e : e (sphereLocalCoreMap4D g₂ y₀ v) = euc2ProdToEuc4 (u, 0) := by
      rw [hc2]; exact (heu u hu).2
    have hhv : h v = u := by dsimp only [h]; rw [hv_e, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hhv]; exact ⟨hψ, hv_src, hv_e⟩
  have hsm_g₂ : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g₂ y₀) :=
    g₂.contMDiff_extMap.comp
      (((swarmW12_contDiff_sphereLocalParam4D y₀).prodMk contDiff_const).contMDiff)
  have he_g₂_cd : ContDiffAt ℝ ∞ (e ∘ sphereLocalCoreMap4D g₂ y₀) (sphereLocalCoord4D y₀) :=
    contMDiffAt_iff_contDiffAt.mp
      ((hsm_e.contMDiffAt (e.open_source.mem_nhds hev_eq.self_of_nhds.2.1)).comp _ hsm_g₂.contMDiffAt)
  have hh_cd : ContDiffAt ℝ ∞ h (sphereLocalCoord4D y₀) :=
    (contDiff_fst.comp euc4ProdCLE.contDiff).contDiffAt.comp _ he_g₂_cd
  -- Injectivity (hence bijectivity) of `fderiv ℝ h (sphereLocalCoord4D y₀)`
  have he_g₂_inj : Function.Injective
      (fderiv ℝ (e ∘ sphereLocalCoreMap4D g₂ y₀) (sphereLocalCoord4D y₀)) := by
    let m₀ := sphereLocalCoreMap4D g₂ y₀ (sphereLocalCoord4D y₀)
    have hm₀ : m₀ = g₂.framing (y₀, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      dsimp only [m₀, sphereLocalCoreMap4D]; rw [swarmW12_sphereLocalParam4D_coord]
      exact g₂.extMap_eq y₀ ⟨0, mem_closedBall_self zero_le_one⟩
    let incl : Euc 2 →L[ℝ] Euc4 := {
      toFun := fun u => euc2ProdToEuc4 (u, 0)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      cont := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)
    }
    have hsm_f : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g₂ y₀) :=
      g₂.contMDiff_extMap.comp ((((swarmW12_contDiff_sphereLocalParam4D y₀).comp
        (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff)
    have hc_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m₀) m₀ :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := m₀)).contMDiffAt
        ((chartAt Euc4 m₀).open_source.mem_nhds (mem_chart_source Euc4 m₀))
    have hcg_inj : Function.Injective
        (fderiv ℝ (chartAt Euc4 m₀ ∘ sphereLocalCoreMap4D g₂ y₀) (sphereLocalCoord4D y₀)) := by
      have hf_at : sphereLocalFramedMap4D g₂ y₀ (euc2ProdToEuc4 (sphereLocalCoord4D y₀, 0)) = m₀ := by
        dsimp only [sphereLocalFramedMap4D, m₀, sphereLocalCoreMap4D]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hc_sm_f : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m₀)
          (sphereLocalFramedMap4D g₂ y₀ (euc2ProdToEuc4 (sphereLocalCoord4D y₀, 0))) := by
        rw [hf_at]; exact hc_sm
      have hfd_f := (contMDiffAt_iff_contDiffAt.mp
        (hc_sm_f.comp (euc2ProdToEuc4 (sphereLocalCoord4D y₀, 0)) hsm_f.contMDiffAt)).differentiableAt (by simp)
      have hcomp_eq : chartAt Euc4 m₀ ∘ sphereLocalCoreMap4D g₂ y₀ =
          (chartAt Euc4 m₀ ∘ sphereLocalFramedMap4D g₂ y₀) ∘ incl := by
        funext u
        have hi : incl u = euc2ProdToEuc4 (u, 0) := rfl
        simp only [Function.comp_apply, sphereLocalCoreMap4D, sphereLocalFramedMap4D, hi,
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hcomp_eq, (hfd_f.hasFDerivAt.comp (sphereLocalCoord4D y₀) incl.hasFDerivAt).fderiv]
      have hb : Function.Bijective (fderiv ℝ (chartAt Euc4 m₀ ∘ sphereLocalFramedMap4D g₂ y₀)
          (euc2ProdToEuc4 (sphereLocalCoord4D y₀, 0))) := by
        rw [hm₀]; exact hg₂_bij y₀ ⟨0, mem_closedBall_self zero_le_one⟩
      exact hb.1.comp fun u v huv => by
        simpa [incl] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) huv
    have htr_cd : ContDiffAt ℝ ∞ (chartAt Euc4 m₀ ∘ e.symm) (e m₀) := by
      have hsrc : m₀ ∈ e.source := hev_eq.self_of_nhds.2.1
      have hsm_g1 : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g₁ (ψ y₀)) :=
        g₁.contMDiff_extMap.comp ((((swarmW12_contDiff_sphereLocalParam4D (ψ y₀)).comp
          (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff)
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e m₀) :=
        hsm_g1.contMDiffAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (e.open_target.mem_nhds (e.map_source hsrc)) hsymm_e)
      have hc_sm' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m₀) (e.symm (e m₀)) := by
        rw [e.left_inv hsrc]; exact hc_sm
      exact contMDiffAt_iff_contDiffAt.mp (hc_sm'.comp (e m₀) h1)
    intro u₁ u₂ hu; exact hcg_inj (by
      have hev_c : chartAt Euc4 m₀ ∘ sphereLocalCoreMap4D g₂ y₀ =ᶠ[𝓝 (sphereLocalCoord4D y₀)]
          (chartAt Euc4 m₀ ∘ e.symm) ∘ (e ∘ sphereLocalCoreMap4D g₂ y₀) := by
        filter_upwards [hev_eq] with v hv
        change chartAt Euc4 m₀ _ = chartAt Euc4 m₀ (e.symm (e _)); rw [e.left_inv hv.2.1]
      rw [hev_c.fderiv_eq,
          ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp (sphereLocalCoord4D y₀)
            (he_g₂_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      exact congrArg (fderiv ℝ (chartAt Euc4 m₀ ∘ e.symm) (e m₀)) hu)
  have hh_inj : Function.Injective (fderiv ℝ h (sphereLocalCoord4D y₀)) := by
    let incl : Euc 2 →L[ℝ] Euc4 := {
      toFun := fun u => euc2ProdToEuc4 (u, 0)
      map_add' := fun u v => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      cont := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)
    }
    have hev_i : e ∘ sphereLocalCoreMap4D g₂ y₀ =ᶠ[𝓝 (sphereLocalCoord4D y₀)] incl ∘ h := by
      filter_upwards [hev_eq] with v hv; exact hv.2.2
    intro u₁ u₂ hu; apply he_g₂_inj
    rw [hev_i.fderiv_eq, (incl.hasFDerivAt.comp _ (hh_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact congrArg incl hu
  have hh_bij : Function.Bijective (fderiv ℝ h (sphereLocalCoord4D y₀)) :=
    ⟨hh_inj, LinearMap.injective_iff_surjective.mp hh_inj⟩
  have hcont_ψ : ContinuousAt ψ y₀ := by
    have hcomp : ContinuousAt (ψ ∘ p₂) (sphereLocalCoord4D y₀) := by
      have hp₁_cont : Continuous p₁ :=
        (swarmW12_contDiff_sphereLocalParam4D (ψ y₀)).continuous.subtype_mk
          (swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀))
      refine (hp₁_cont.continuousAt.comp hh_cd.continuousAt).congr ?_
      filter_upwards [hev_eq] with v hv; exact hv.1.symm
    rw [ContinuousAt, Filter.tendsto_def]
    intro W hW
    have hpre : (ψ ∘ p₂) ⁻¹' W ∈ 𝓝 (sphereLocalCoord4D y₀) := by
      have := Filter.tendsto_def.mp hcomp W (by rwa [Function.comp_apply, hp₂0])
      exact this
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hpre
    refine Filter.mem_of_superset
      ((swarmW12_sphere_param_isOpen_ball y₀ hρ_pos).mem_nhds
        ⟨sphereLocalCoord4D y₀, Metric.mem_ball_self hρ_pos, hp₂0⟩) ?_
    rintro _ ⟨v, hv, rfl⟩; exact hρ_sub hv
  exact ⟨hh_cd, hh_bij, hcont_ψ, hev_eq.mono fun _ hv => hv.1⟩

private lemma swarmW12_local_open_of_bij {ψ : SphereS2 → SphereS2} {y₀ : SphereS2}
    {h : Euc 2 → Euc 2}
    (hh_cd : ContDiffAt ℝ ∞ h (sphereLocalCoord4D y₀))
    (hh_bij : Function.Bijective (fderiv ℝ h (sphereLocalCoord4D y₀)))
    (hev : ∀ᶠ v in 𝓝 (sphereLocalCoord4D y₀),
      ψ ⟨sphereLocalParam4D y₀ v, swarmW09C_sphereLocalParam4D_mem_sphere y₀ v⟩ =
        ⟨sphereLocalParam4D (ψ y₀) (h v), swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀) (h v)⟩)
    {W : Set SphereS2} (hW : W ∈ 𝓝 y₀) : ψ '' W ∈ 𝓝 (ψ y₀) := by
  let p₁ : Euc 2 → SphereS2 := fun u =>
    ⟨sphereLocalParam4D (ψ y₀) u, swarmW09C_sphereLocalParam4D_mem_sphere (ψ y₀) u⟩
  let p₂ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereLocalParam4D y₀ v, swarmW09C_sphereLocalParam4D_mem_sphere y₀ v⟩
  have hp₂0 : p₂ (sphereLocalCoord4D y₀) = y₀ := Subtype.ext (swarmW12_sphereLocalParam4D_coord y₀)
  have hp₁0 : p₁ (h (sphereLocalCoord4D y₀)) = ψ y₀ := by
    have ht := hev.self_of_nhds
    change ψ (p₂ (sphereLocalCoord4D y₀)) = p₁ (h (sphereLocalCoord4D y₀)) at ht
    rw [hp₂0] at ht; exact ht.symm
  have hh0 : h (sphereLocalCoord4D y₀) = sphereLocalCoord4D (ψ y₀) :=
    swarmW12_sphere_param_inj (ψ y₀) (hp₁0.trans (Subtype.ext (swarmW12_sphereLocalParam4D_coord (ψ y₀))).symm)
  have hp₂_cont : Continuous p₂ := (swarmW12_contDiff_sphereLocalParam4D y₀).continuous.subtype_mk _
  have hmem_v : {v | p₂ v ∈ W ∧ ψ (p₂ v) = p₁ (h v)} ∈ 𝓝 (sphereLocalCoord4D y₀) :=
    Filter.inter_mem (hp₂_cont.continuousAt.preimage_mem_nhds (by rwa [hp₂0])) hev
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hmem_v
  let L : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ h (sphereLocalCoord4D y₀)).toLinearMap hh_bij).toContinuousLinearEquiv
  have hstr : HasStrictFDerivAt h (L : Euc 2 →L[ℝ] Euc 2) (sphereLocalCoord4D y₀) := by
    have hL : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ h (sphereLocalCoord4D y₀) := by ext; rfl
    rw [hL]; exact hh_cd.hasStrictFDerivAt_fderiv (by simp)
  have himg_nhds : h '' Metric.ball (sphereLocalCoord4D y₀) ρ ∈ 𝓝 (sphereLocalCoord4D (ψ y₀)) := by
    rw [← hh0]; exact hstr.map_nhds_eq_of_equiv.symm ▸
      Filter.image_mem_map (Metric.ball_mem_nhds _ hρ_pos)
  obtain ⟨σ, hσ_pos, hσ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
  refine Filter.mem_of_superset
    ((swarmW12_sphere_param_isOpen_ball (ψ y₀) hσ_pos).mem_nhds
      ⟨sphereLocalCoord4D (ψ y₀), Metric.mem_ball_self hσ_pos,
        Subtype.ext (swarmW12_sphereLocalParam4D_coord (ψ y₀))⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hσ_sub hu
  exact ⟨p₂ v, (hρ_sub hv).1, (hρ_sub hv).2⟩

set_option maxHeartbeats 1200000 in
/-- **Global Smooth Reparametrization of Equal-Range Regular Immersed 2-Spheres**:
If `g₁, g₂ : CInfFramedSphere M K` are regular with `range g₂.core = range g₁.core`, matching clean
pole `u₀`, finite self-double points of `g₁`, and no triple points of `g₁`, then there exists a
global homeomorphism `ψ : SphereS2 ≃ₜ SphereS2` fixing `u₀` with `g₂.core = g₁.core ∘ ψ`, whose
stereographic conjugate `T_ψ := swarmW10StereoAt u₀ ∘ ψ ∘ swarmW10StereoAtInv u₀` is a global `C^∞`
diffeomorphism of `Euc 2` with constant Jacobian determinant sign `ε ∈ {1, -1}`! -/
theorem swarmW12_sphere_reparam_of_range_eq
    (g₁ g₂ : CInfFramedSphere M K)
    (hg₁_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g₁.framing (y, v)) ∘ sphereLocalFramedMap4D g₁ y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (hg₂_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g₂.framing (y, v)) ∘ sphereLocalFramedMap4D g₂ y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (hrange : Set.range g₂.core = Set.range g₁.core)
    (u₀ : SphereS2)
    (hpole : ∀ y : SphereS2, ∃ y' : SphereS2, (y' = u₀ ↔ y = u₀) ∧ g₂.core y = g₁.core y')
    (hdp_fin : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g₁.core p.1 = g₁.core p.2}.Finite)
    (hno_triple : ∀ a b c : SphereS2, a ≠ b → a ≠ c → b ≠ c →
      g₁.core a = g₁.core b → g₁.core a ≠ g₁.core c)
    (hu₀_clean : ∀ a : SphereS2, g₁.core a = g₁.core u₀ → a = u₀) :
    ∃ (ψ : SphereS2 ≃ₜ SphereS2) (ε : ℤ),
      ψ u₀ = u₀ ∧
      (∀ y : SphereS2, g₂.core y = g₁.core (ψ y)) ∧
      (ε = 1 ∨ ε = -1) ∧
      let T : Euc 2 → Euc 2 := fun w => swarmW10StereoAt u₀ (ψ (swarmW10StereoAtInv u₀ w))
      ContDiff ℝ ∞ T ∧
      (∀ w : Euc 2, Function.Bijective (fderiv ℝ T w)) ∧
      (∀ w : Euc 2, (if 0 < LinearMap.det (fderiv ℝ T w).toLinearMap then (1 : ℤ) else -1) = ε) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let D₁ : Set SphereS2 := Prod.fst '' {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g₁.core p.1 = g₁.core p.2}
  have hD₁_fin : D₁.Finite := hdp_fin.image Prod.fst
  let X : Set SphereS2 := D₁ᶜ
  have hX_open : IsOpen X := hD₁_fin.isClosed.isOpen_compl
  have hX_conn : IsConnected X := swarmW12_isConnected_sphere_sdiff_finite hD₁_fin
  have hX_uniq : ∀ x ∈ X, ∀ a : SphereS2, g₁.core a = g₁.core x → a = x := fun x hx a ha => by
    by_contra hne; exact hx ⟨(x, a), ⟨Ne.symm hne, ha.symm⟩, rfl⟩
  have hu₀_X : u₀ ∈ X := by
    rintro ⟨⟨a, b⟩, ⟨hne, heq⟩, rfl⟩; exact hne (hu₀_clean b heq.symm).symm
  let Y : Set SphereS2 := g₂.core ⁻¹' (g₁.core '' D₁)ᶜ
  have hY_open : IsOpen Y := (hD₁_fin.image g₁.core).isClosed.isOpen_compl.preimage g₂.core.continuous
  have hYc_fin : Yᶜ.Finite := by
    have heq : Yᶜ = ⋃ m ∈ g₁.core '' D₁, g₂.core ⁻¹' {m} := by
      ext y; simp [Y]
    rw [heq]; exact (hD₁_fin.image g₁.core).biUnion fun m _ => swarmW12_sphere_fiber_finite g₂ hg₂_bij m
  have hu₀_Y : u₀ ∈ Y := by
    rintro ⟨a, ha, heq⟩
    obtain ⟨u', hu', h2⟩ := hpole u₀
    have hu'eq : u' = u₀ := hu'.mpr rfl
    rw [hu'eq] at h2
    exact ha |> fun h => hu₀_X (hu₀_clean a (heq.trans h2) ▸ h)
  have hψ₀_ex : ∀ y : SphereS2, y ∈ Y → ∃ x : SphereS2, x ∈ X ∧ g₁.core x = g₂.core y := by
    intro y hy
    have hmem : g₂.core y ∈ Set.range g₁.core := hrange ▸ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, fun hxD => hy ⟨x, hxD, hx⟩, hx⟩
  -- Define `ψ₀ : SphereS2 → SphereS2` on `Y` (extended later on finite `Yᶜ`)
  let ψ₀ : SphereS2 → SphereS2 := fun y =>
    if hy : y ∈ Y then (hψ₀_ex y hy).choose else u₀
  have hψ₀_X : ∀ {y}, y ∈ Y → ψ₀ y ∈ X := fun {y} hy => by
    simp only [ψ₀, hy, ↓reduceDIte]; exact (hψ₀_ex y hy).choose_spec.1
  have hψ₀_eq : ∀ {y}, y ∈ Y → g₁.core (ψ₀ y) = g₂.core y := fun {y} hy => by
    simp only [ψ₀, hy, ↓reduceDIte]; exact (hψ₀_ex y hy).choose_spec.2
  have hψ₀_u₀ : ψ₀ u₀ = u₀ := hu₀_clean _ ((hψ₀_eq hu₀_Y).trans (by
    obtain ⟨u', hu', h2⟩ := hpole u₀; rwa [hu'.mpr rfl] at h2))
  -- On `Y`, `ψ₀` is locally smooth with bijective fderiv (hence continuous and open)
  have hψ₀_loc : ∀ y ∈ Y, ∃ (h : Euc 2 → Euc 2),
      ContDiffAt ℝ ∞ h (sphereLocalCoord4D y) ∧
      Function.Bijective (fderiv ℝ h (sphereLocalCoord4D y)) ∧
      ContinuousAt ψ₀ y ∧
      (∀ᶠ v in 𝓝 (sphereLocalCoord4D y),
        ψ₀ ⟨sphereLocalParam4D y v, swarmW09C_sphereLocalParam4D_mem_sphere y v⟩ =
          ⟨sphereLocalParam4D (ψ₀ y) (h v), swarmW09C_sphereLocalParam4D_mem_sphere (ψ₀ y) (h v)⟩) := by
    intro y hy
    let x := ψ₀ y
    obtain ⟨r_x, e, hr_x, _, he_sm, he_symm, _, heu⟩ := swarmW12_sphere_local_chart g₁ hg₁_bij x
    let B_x := (fun u => (⟨sphereLocalParam4D x u,
      swarmW09C_sphereLocalParam4D_mem_sphere x u⟩ : SphereS2)) '' Metric.ball (sphereLocalCoord4D x) r_x
    have hBx_o : IsOpen B_x := swarmW12_sphere_param_isOpen_ball x hr_x
    have hBx_mem : x ∈ B_x := ⟨sphereLocalCoord4D x, Metric.mem_ball_self hr_x,
      Subtype.ext (swarmW12_sphereLocalParam4D_coord x)⟩
    have hcl_miss : g₂.core y ∉ g₁.core '' B_xᶜ := by
      rintro ⟨a, ha, hae⟩
      exact ha ((hX_uniq x (hψ₀_X hy) a (hae.trans (hψ₀_eq hy).symm)).symm ▸ hBx_mem)
    have hnh : ∀ᶠ z in 𝓝 y, z ∈ Y ∧ g₂.core z ∉ g₁.core '' B_xᶜ :=
      Filter.inter_mem (hY_open.mem_nhds hy)
        (g₂.core.continuous.continuousAt.preimage_mem_nhds
          ((hBx_o.isClosed_compl.isCompact.image g₁.core.continuous).isClosed.isOpen_compl.mem_nhds hcl_miss))
    have hmaps : ∀ᶠ z in 𝓝 y, ψ₀ z ∈ B_x := by
      filter_upwards [hnh] with z ⟨hzY, hznc⟩
      by_contra hnb; exact hznc ⟨ψ₀ z, hnb, hψ₀_eq hzY⟩
    -- Build temporary `ψ_tmp` agreeing with `ψ₀` on `Y` (we only need `heq` near `y`)
    let ψ_tmp : SphereS2 → SphereS2 := fun z =>
      if hz : z ∈ Y then ψ₀ z else (show g₂.core z ∈ Set.range g₁.core from hrange ▸ ⟨z, rfl⟩).choose
    have htmp_eq : ∀ z, g₂.core z = g₁.core (ψ_tmp z) := fun z => by
      dsimp only [ψ_tmp]; split_ifs with hz
      · exact (hψ₀_eq hz).symm
      · exact (show g₂.core z ∈ Set.range g₁.core from hrange ▸ ⟨z, rfl⟩).choose_spec.symm
    have htmp_ev : ψ_tmp =ᶠ[𝓝 y] ψ₀ := by
      filter_upwards [hY_open.mem_nhds hy] with z hz; simp [ψ_tmp, hz]
    have htmp_y : ψ_tmp y = x := by simp [ψ_tmp, hy, x]
    have hmaps' : ∀ᶠ z in 𝓝 y, ψ_tmp z ∈ B_x := hmaps.congr (htmp_ev.symm.mono fun _ h => by rw [h])
    obtain ⟨hh_cd, hh_bij, hcont, hev⟩ := swarmW12_local_lift_smooth g₁ g₂ hg₂_bij
      he_sm (htmp_y.symm ▸ he_symm) (htmp_y.symm ▸ heu) htmp_eq (htmp_y.symm ▸ hmaps')
    refine ⟨_, hh_cd, hh_bij, hcont.congr htmp_ev, ?_⟩
    have hp₂_cont : Continuous (fun v : Euc 2 => (⟨sphereLocalParam4D y v,
        swarmW09C_sphereLocalParam4D_mem_sphere y v⟩ : SphereS2)) :=
      (swarmW12_contDiff_sphereLocalParam4D y).continuous.subtype_mk _
    have hp₂0 : (⟨sphereLocalParam4D y (sphereLocalCoord4D y),
        swarmW09C_sphereLocalParam4D_mem_sphere y (sphereLocalCoord4D y)⟩ : SphereS2) = y :=
      Subtype.ext (swarmW12_sphereLocalParam4D_coord y)
    have hvy : ∀ᶠ v in 𝓝 (sphereLocalCoord4D y),
        ψ_tmp ⟨sphereLocalParam4D y v, swarmW09C_sphereLocalParam4D_mem_sphere y v⟩ =
          ψ₀ ⟨sphereLocalParam4D y v, swarmW09C_sphereLocalParam4D_mem_sphere y v⟩ := by
      have h_at : ∀ᶠ z in 𝓝 ((⟨sphereLocalParam4D y (sphereLocalCoord4D y),
          swarmW09C_sphereLocalParam4D_mem_sphere y (sphereLocalCoord4D y)⟩ : SphereS2)),
          ψ_tmp z = ψ₀ z := by rw [hp₂0]; exact htmp_ev
      exact hp₂_cont.continuousAt.eventually h_at
    filter_upwards [hev, hvy] with v hv1 hv2
    rw [← hv2, hv1]; simp [htmp_y, x]
  -- `ψ₀` is injective on `Y` (connectedness of `X` + fiber size 1 at `u₀`)!
  have hψ₀_inj : Set.InjOn ψ₀ Y := by
    let S₁ : Set SphereS2 := {x ∈ X | ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ψ₀ y₁ = x → ψ₀ y₂ = x → y₁ = y₂}
    let S₂ : Set SphereS2 := {x ∈ X | ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ ψ₀ y₁ = x ∧ ψ₀ y₂ = x}
    have hS₁_o : IsOpen S₁ := by
      rw [isOpen_iff_mem_nhds]; intro x ⟨hxX, hxuniq⟩
      have hsurj : ∃ y ∈ Y, ψ₀ y = x := by
        obtain ⟨y, hy⟩ : g₁.core x ∈ Set.range g₂.core := hrange.symm ▸ ⟨x, rfl⟩
        have hyY : y ∈ Y := by
          rintro ⟨a, haD, hae⟩; rw [hy] at hae
          exact hxX ((hX_uniq x hxX a hae) ▸ haD)
        exact ⟨y, hyY, hX_uniq x hxX _ ((hψ₀_eq hyY).trans hy)⟩
      obtain ⟨y, hyY, rfl⟩ := hsurj
      obtain ⟨r_y, e_y, hr_y, _, _, _, _, heu_y⟩ := swarmW12_sphere_local_chart g₂ hg₂_bij y
      let p_y : Euc 2 → SphereS2 := fun v =>
        ⟨sphereLocalParam4D y v, swarmW09C_sphereLocalParam4D_mem_sphere y v⟩
      let W_y := p_y '' Metric.ball (sphereLocalCoord4D y) r_y ∩ Y
      have hWy_o : IsOpen W_y := (swarmW12_sphere_param_isOpen_ball y hr_y).inter hY_open
      have hy_W : y ∈ W_y := ⟨⟨sphereLocalCoord4D y, Metric.mem_ball_self hr_y,
        Subtype.ext (swarmW12_sphereLocalParam4D_coord y)⟩, hyY⟩
      have hWy_inj : Set.InjOn g₂.core W_y := by
        rintro _ ⟨⟨v₁, hv₁, rfl⟩, _⟩ _ ⟨⟨v₂, hv₂, rfl⟩, _⟩ heq
        have h1 := (heu_y v₁ hv₁).2; have h2 := (heu_y v₂ hv₂).2
        rw [heq] at h1
        have hv : v₁ = v₂ := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using
            congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) (h1.symm.trans h2)
        rw [hv]
      have hmiss : g₁.core (ψ₀ y) ∉ g₂.core '' W_yᶜ := by
        rintro ⟨z, hzW, hze⟩
        have hzY : z ∈ Y := by
          rintro ⟨a, haD, hae⟩
          exact hxX ((hX_uniq _ hxX a (hae.trans hze)) ▸ haD)
        have hψz : ψ₀ z = ψ₀ y := hX_uniq _ hxX _ ((hψ₀_eq hzY).trans hze)
        exact hzW ((hxuniq z hzY y hyY hψz rfl).symm ▸ hy_W)
      have hU : X ∩ g₁.core ⁻¹' (g₂.core '' W_yᶜ)ᶜ ∈ 𝓝 (ψ₀ y) :=
        Filter.inter_mem (hX_open.mem_nhds hxX)
          (g₁.core.continuous.continuousAt.preimage_mem_nhds
            ((hWy_o.isClosed_compl.isCompact.image g₂.core.continuous).isClosed.isOpen_compl.mem_nhds hmiss))
      refine Filter.mem_of_superset hU fun x' ⟨hx'X, hx'm⟩ => ⟨hx'X, fun y₁ hy₁ y₂ hy₂ h1 h2 => ?_⟩
      have hy₁W : y₁ ∈ W_y := by by_contra h; exact hx'm ⟨y₁, h, (hψ₀_eq hy₁).symm.trans (congrArg g₁.core h1)⟩
      have hy₂W : y₂ ∈ W_y := by by_contra h; exact hx'm ⟨y₂, h, (hψ₀_eq hy₂).symm.trans (congrArg g₁.core h2)⟩
      exact hWy_inj hy₁W hy₂W ((hψ₀_eq hy₁).symm.trans (by rw [h1, ← h2]; exact hψ₀_eq hy₂))
    have hS₂_o : IsOpen S₂ := by
      rw [isOpen_iff_mem_nhds]; rintro x ⟨hxX, y₁, hy₁, y₂, hy₂, hne, rfl, h2⟩
      obtain ⟨U₁, U₂, hU₁o, hU₂o, hy₁U, hy₂U, hdisj⟩ := t2_separation hne
      obtain ⟨h₁, hcd₁, hbij₁, _, hev₁⟩ := hψ₀_loc y₁ hy₁
      obtain ⟨h₂, hcd₂, hbij₂, _, hev₂⟩ := hψ₀_loc y₂ hy₂
      have hn1 : ψ₀ '' (U₁ ∩ Y) ∈ 𝓝 (ψ₀ y₁) :=
        swarmW12_local_open_of_bij hcd₁ hbij₁ hev₁ ((hU₁o.inter hY_open).mem_nhds ⟨hy₁U, hy₁⟩)
      have hn2 : ψ₀ '' (U₂ ∩ Y) ∈ 𝓝 (ψ₀ y₁) := by
        rw [← h2]; exact swarmW12_local_open_of_bij hcd₂ hbij₂ hev₂
          ((hU₂o.inter hY_open).mem_nhds ⟨hy₂U, hy₂⟩)
      refine Filter.mem_of_superset (Filter.inter_mem (hX_open.mem_nhds hxX) (Filter.inter_mem hn1 hn2)) ?_
      rintro x' ⟨hx'X, ⟨z₁, ⟨hz₁U, hz₁Y⟩, rfl⟩, ⟨z₂, ⟨hz₂U, hz₂Y⟩, hz₂eq⟩⟩
      exact ⟨hx'X, z₁, hz₁Y, z₂, hz₂Y, fun he => Set.disjoint_left.mp hdisj hz₁U (he ▸ hz₂U), rfl, hz₂eq⟩
    have hu₀_S₁ : u₀ ∈ S₁ := by
      refine ⟨hu₀_X, fun y₁ hy₁ y₂ hy₂ h1 h2 => ?_⟩
      have h_eq_u0 : ∀ {y}, y ∈ Y → ψ₀ y = u₀ → y = u₀ := fun {y} hy hψy => by
        obtain ⟨y', hy', hgy⟩ := hpole y
        exact hy'.mp (hu₀_clean y' (hgy.symm.trans ((hψ₀_eq hy).symm.trans (congrArg g₁.core hψy))))
      exact (h_eq_u0 hy₁ h1).trans (h_eq_u0 hy₂ h2).symm
    have hcov : X ⊆ S₁ ∪ S₂ := fun x hx => by
      by_cases h : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ψ₀ y₁ = x → ψ₀ y₂ = x → y₁ = y₂
      · exact Or.inl ⟨hx, h⟩
      · push Not at h; obtain ⟨y₁, hy₁, y₂, hy₂, h1, h2, hne⟩ := h
        exact Or.inr ⟨hx, y₁, hy₁, y₂, hy₂, hne, h1, h2⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 ⟨_, y₁, hy₁, y₂, hy₂, hne, e1, e2⟩ =>
      hne (h1.2 y₁ hy₁ y₂ hy₂ e1 e2)
    have hsub := hX_conn.isPreconnected.subset_left_of_subset_union hS₁_o hS₂_o hdisj hcov
      ⟨u₀, hu₀_X, hu₀_S₁⟩
    intro y₁ hy₁ y₂ hy₂ heq
    exact (hsub (hψ₀_X hy₁)).2 y₁ hy₁ y₂ hy₂ rfl heq.symm
  -- Extend `ψ₀` smoothly across every isolated point `y₀ ∈ Yᶜ`!
  have hext_pt : ∀ y₀ : SphereS2, y₀ ∈ Yᶜ → ∃ a : SphereS2,
      g₁.core a = g₂.core y₀ ∧
      ∀ (U : Set SphereS2), U ∈ 𝓝 a → ∀ᶠ z in 𝓝[≠] y₀, ψ₀ z ∈ U := by
    intro y₀ hy₀
    have hmem : g₂.core y₀ ∈ g₁.core '' D₁ := by simpa [Y] using hy₀
    obtain ⟨a, haD, hae⟩ := hmem
    obtain ⟨⟨a', b⟩, ⟨hab', heq_ab⟩, ha'⟩ := haD
    dsimp only at ha'; subst a'
    have hba : g₁.core b = g₂.core y₀ := heq_ab.symm.trans hae
    -- Pick disjoint small open chart balls `B_a ∋ a`, `B_b ∋ b`
    obtain ⟨ra0, _, hra0, _, _, _, _, _⟩ := swarmW12_sphere_local_chart g₁ hg₁_bij a
    obtain ⟨rb0, _, hrb0, _, _, _, _, _⟩ := swarmW12_sphere_local_chart g₁ hg₁_bij b
    obtain ⟨Ua, Ub, hUao, hUbo, haU, hbU, hUdisj⟩ := t2_separation hab'
    let pa : Euc 2 → SphereS2 := fun u =>
      ⟨sphereLocalParam4D a u, swarmW09C_sphereLocalParam4D_mem_sphere a u⟩
    let pb : Euc 2 → SphereS2 := fun u =>
      ⟨sphereLocalParam4D b u, swarmW09C_sphereLocalParam4D_mem_sphere b u⟩
    have hpa0 : pa (sphereLocalCoord4D a) = a := Subtype.ext (swarmW12_sphereLocalParam4D_coord a)
    have hpb0 : pb (sphereLocalCoord4D b) = b := Subtype.ext (swarmW12_sphereLocalParam4D_coord b)
    have hpa_c : Continuous pa := (swarmW12_contDiff_sphereLocalParam4D a).continuous.subtype_mk _
    have hpb_c : Continuous pb := (swarmW12_contDiff_sphereLocalParam4D b).continuous.subtype_mk _
    -- Shrunk radii avoiding `D₁ \ {a}` and `D₁ \ {b}` and staying in `Ua, Ub`
    have hD1a_o : IsOpen (Ua ∩ (D₁ \ {a})ᶜ) := hUao.inter (hD₁_fin.sdiff.isClosed.isOpen_compl)
    have hD1b_o : IsOpen (Ub ∩ (D₁ \ {b})ᶜ) := hUbo.inter (hD₁_fin.sdiff.isClosed.isOpen_compl)
    obtain ⟨ra, hra_pos, hra_sub⟩ := Metric.mem_nhds_iff.mp
      (hpa_c.continuousAt.preimage_mem_nhds (by rw [hpa0]; exact hD1a_o.mem_nhds ⟨haU, fun h => h.2 rfl⟩))
    obtain ⟨rb, hrb_pos, hrb_sub⟩ := Metric.mem_nhds_iff.mp
      (hpb_c.continuousAt.preimage_mem_nhds (by rw [hpb0]; exact hD1b_o.mem_nhds ⟨hbU, fun h => h.2 rfl⟩))
    let Ba := pa '' Metric.ball (sphereLocalCoord4D a) ra
    let Bb := pb '' Metric.ball (sphereLocalCoord4D b) rb
    have hBao : IsOpen Ba := swarmW12_sphere_param_isOpen_ball a hra_pos
    have hBbo : IsOpen Bb := swarmW12_sphere_param_isOpen_ball b hrb_pos
    have hBab_disj : Disjoint Ba Bb := hUdisj.mono
      (by rintro _ ⟨u, hu, rfl⟩; exact (hra_sub hu).1)
      (by rintro _ ⟨u, hu, rfl⟩; exact (hrb_sub hu).1)
    have hmiss : g₂.core y₀ ∉ g₁.core '' (Ba ∪ Bb)ᶜ := by
      rintro ⟨c, hc, hce⟩
      have hca : c ≠ a := fun h => hc (Or.inl (h ▸ ⟨_, Metric.mem_ball_self hra_pos, hpa0⟩))
      have hcb : c ≠ b := fun h => hc (Or.inr (h ▸ ⟨_, Metric.mem_ball_self hrb_pos, hpb0⟩))
      exact hno_triple a b c hab' hca.symm hcb.symm heq_ab (hae.trans hce.symm)
    let py : Euc 2 → SphereS2 := fun v =>
      ⟨sphereLocalParam4D y₀ v, swarmW09C_sphereLocalParam4D_mem_sphere y₀ v⟩
    have hpy0 : py (sphereLocalCoord4D y₀) = y₀ := Subtype.ext (swarmW12_sphereLocalParam4D_coord y₀)
    have hpy_c : Continuous py := (swarmW12_contDiff_sphereLocalParam4D y₀).continuous.subtype_mk _
    have hVy_o : IsOpen ((Yᶜ \ {y₀})ᶜ ∩ g₂.core ⁻¹' (g₁.core '' (Ba ∪ Bb)ᶜ)ᶜ) :=
      (hYc_fin.sdiff.isClosed.isOpen_compl).inter
        (((hBao.union hBbo).isClosed_compl.isCompact.image g₁.core.continuous).isClosed.isOpen_compl.preimage
          g₂.core.continuous)
    obtain ⟨ry, hry_pos, hry_sub⟩ := Metric.mem_nhds_iff.mp
      (hpy_c.continuousAt.preimage_mem_nhds (by rw [hpy0]; exact hVy_o.mem_nhds ⟨fun h => h.2 rfl, hmiss⟩))
    let P_ball : Set SphereS2 := py '' (Metric.ball (sphereLocalCoord4D y₀) ry \ {sphereLocalCoord4D y₀})
    have hP_conn : IsConnected P_ball :=
      (swarmW12_isConnected_puncturedBall2 (sphereLocalCoord4D y₀) hry_pos).image py hpy_c.continuousOn
    have hP_subY : P_ball ⊆ Y := by
      rintro _ ⟨v, ⟨hv, hvne⟩, rfl⟩
      by_contra hnot
      exact (hry_sub hv).1 ⟨hnot, fun he => hvne (swarmW12_sphere_param_inj y₀ (he.trans hpy0.symm))⟩
    have hP_maps : ψ₀ '' P_ball ⊆ Ba ∪ Bb := by
      rintro _ ⟨_, ⟨v, ⟨hv, hvne⟩, rfl⟩, rfl⟩
      have hzY : py v ∈ Y := hP_subY ⟨v, ⟨hv, hvne⟩, rfl⟩
      by_contra hnot; exact (hry_sub hv).2 ⟨ψ₀ (py v), hnot, hψ₀_eq hzY⟩
    have hψP_conn : IsConnected (ψ₀ '' P_ball) :=
      hP_conn.image ψ₀ (fun z hz => (hψ₀_loc z (hP_subY hz)).choose_spec.2.2.1.continuousWithinAt)
    obtain ⟨z₀, hz₀P⟩ := hP_conn.nonempty
    have hbranch : ψ₀ '' P_ball ⊆ Ba ∨ ψ₀ '' P_ball ⊆ Bb := by
      rcases hP_maps ⟨z₀, hz₀P, rfl⟩ with hza | hzb
      · exact Or.inl (hψP_conn.isPreconnected.subset_left_of_subset_union hBao hBbo hBab_disj hP_maps
          ⟨ψ₀ z₀, ⟨z₀, hz₀P, rfl⟩, hza⟩)
      · exact Or.inr (hψP_conn.isPreconnected.subset_right_of_subset_union hBao hBbo hBab_disj hP_maps
          ⟨ψ₀ z₀, ⟨z₀, hz₀P, rfl⟩, hzb⟩)
    rcases hbranch with hBa | hBb
    · refine ⟨a, hae, fun U hU => ?_⟩
      obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.mem_nhds_iff.mp
        (hpa_c.continuousAt.preimage_mem_nhds (by rwa [hpa0]))
      let Wa := pa '' Metric.ball (sphereLocalCoord4D a) (min ra rU)
      have hWao : IsOpen Wa := swarmW12_sphere_param_isOpen_ball a (lt_min hra_pos hrU_pos)
      have hmiss2 : g₂.core y₀ ∉ g₁.core '' (Waᶜ ∩ Bbᶜ) := by
        rintro ⟨x, ⟨hxW, hxB⟩, hxe⟩
        have hxa : x ≠ a := fun h => hxW (h ▸ ⟨_, Metric.mem_ball_self (lt_min hra_pos hrU_pos), hpa0⟩)
        have hxb : x ≠ b := fun h => hxB (h ▸ ⟨_, Metric.mem_ball_self hrb_pos, hpb0⟩)
        exact hno_triple a b x hab' hxa.symm hxb.symm heq_ab (hae.trans hxe.symm)
      have hnh1 := (swarmW12_sphere_param_isOpen_ball y₀ hry_pos).mem_nhds ⟨_, Metric.mem_ball_self hry_pos, hpy0⟩
      have hnh2 := g₂.core.continuous.continuousAt.preimage_mem_nhds
        (((hWao.isClosed_compl.inter hBbo.isClosed_compl).isCompact.image g₁.core.continuous).isClosed.isOpen_compl.mem_nhds hmiss2)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Filter.inter_mem hnh1 hnh2] with z ⟨⟨v, hv, hvz⟩, hzm⟩ hzne
      subst hvz
      have hzP : py v ∈ P_ball := ⟨v, ⟨hv, fun h => hzne (by
        have h' : v = sphereLocalCoord4D y₀ := h
        change py v = y₀; rw [h', hpy0])⟩, rfl⟩
      have hψ_in : ψ₀ (py v) ∈ Wa := by
        by_contra hnot
        exact hzm ⟨ψ₀ (py v), ⟨hnot, Set.disjoint_left.mp hBab_disj (hBa ⟨py v, hzP, rfl⟩)⟩,
          hψ₀_eq (hP_subY hzP)⟩
      obtain ⟨u, hu, huq⟩ := hψ_in
      exact huq ▸ hrU_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _)))
    · refine ⟨b, hba, fun U hU => ?_⟩
      obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.mem_nhds_iff.mp
        (hpb_c.continuousAt.preimage_mem_nhds (by rwa [hpb0]))
      let Wb := pb '' Metric.ball (sphereLocalCoord4D b) (min rb rU)
      have hWbo : IsOpen Wb := swarmW12_sphere_param_isOpen_ball b (lt_min hrb_pos hrU_pos)
      have hmiss2 : g₂.core y₀ ∉ g₁.core '' (Wbᶜ ∩ Baᶜ) := by
        rintro ⟨x, ⟨hxW, hxA⟩, hxe⟩
        have hxa : x ≠ a := fun h => hxA (h ▸ ⟨_, Metric.mem_ball_self hra_pos, hpa0⟩)
        have hxb : x ≠ b := fun h => hxW (h ▸ ⟨_, Metric.mem_ball_self (lt_min hrb_pos hrU_pos), hpb0⟩)
        exact hno_triple a b x hab' hxa.symm hxb.symm heq_ab (hae.trans hxe.symm)
      have hnh1 := (swarmW12_sphere_param_isOpen_ball y₀ hry_pos).mem_nhds ⟨_, Metric.mem_ball_self hry_pos, hpy0⟩
      have hnh2 := g₂.core.continuous.continuousAt.preimage_mem_nhds
        (((hWbo.isClosed_compl.inter hBao.isClosed_compl).isCompact.image g₁.core.continuous).isClosed.isOpen_compl.mem_nhds hmiss2)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Filter.inter_mem hnh1 hnh2] with z ⟨⟨v, hv, hvz⟩, hzm⟩ hzne
      subst hvz
      have hzP : py v ∈ P_ball := ⟨v, ⟨hv, fun h => hzne (by
        have h' : v = sphereLocalCoord4D y₀ := h
        change py v = y₀; rw [h', hpy0])⟩, rfl⟩
      have hψ_in : ψ₀ (py v) ∈ Wb := by
        by_contra hnot
        exact hzm ⟨ψ₀ (py v), ⟨hnot, Set.disjoint_right.mp hBab_disj (hBb ⟨py v, hzP, rfl⟩)⟩,
          hψ₀_eq (hP_subY hzP)⟩
      obtain ⟨u, hu, huq⟩ := hψ_in
      exact huq ▸ hrU_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _)))
  -- Assemble global `ψFun : SphereS2 → SphereS2`
  let ψFun : SphereS2 → SphereS2 := fun y =>
    if hy : y ∈ Y then ψ₀ y else (hext_pt y hy).choose
  have hψ_on_Y : ∀ {y}, y ∈ Y → ψFun y = ψ₀ y := fun hy => by simp only [ψFun, hy, ↓reduceDIte]
  have hψ_eq : ∀ y : SphereS2, g₂.core y = g₁.core (ψFun y) := fun y => by
    dsimp only [ψFun]; split_ifs with hy
    · exact (hψ₀_eq hy).symm
    · exact (hext_pt y hy).choose_spec.1.symm
  have hψ_u₀ : ψFun u₀ = u₀ := by rw [hψ_on_Y hu₀_Y, hψ₀_u₀]
  have hψ_loc : ∀ y : SphereS2, ∃ (h : Euc 2 → Euc 2),
      ContDiffAt ℝ ∞ h (sphereLocalCoord4D y) ∧
      Function.Bijective (fderiv ℝ h (sphereLocalCoord4D y)) ∧
      ContinuousAt ψFun y ∧
      (∀ᶠ v in 𝓝 (sphereLocalCoord4D y),
        ψFun ⟨sphereLocalParam4D y v, swarmW09C_sphereLocalParam4D_mem_sphere y v⟩ =
          ⟨sphereLocalParam4D (ψFun y) (h v), swarmW09C_sphereLocalParam4D_mem_sphere (ψFun y) (h v)⟩) := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨h, hcd, hbij, hcont, hev⟩ := hψ₀_loc y hy
      have hevy : ψFun =ᶠ[𝓝 y] ψ₀ := Filter.eventually_of_mem (hY_open.mem_nhds hy) fun _ hz => hψ_on_Y hz
      refine ⟨h, hcd, hbij, hcont.congr hevy.symm, ?_⟩
      have hp_c : Continuous (fun v : Euc 2 => (⟨sphereLocalParam4D y v,
          swarmW09C_sphereLocalParam4D_mem_sphere y v⟩ : SphereS2)) :=
        (swarmW12_contDiff_sphereLocalParam4D y).continuous.subtype_mk _
      have hp0 : (⟨sphereLocalParam4D y (sphereLocalCoord4D y),
          swarmW09C_sphereLocalParam4D_mem_sphere y (sphereLocalCoord4D y)⟩ : SphereS2) = y :=
        Subtype.ext (swarmW12_sphereLocalParam4D_coord y)
      have h_at : ∀ᶠ z in 𝓝 ((⟨sphereLocalParam4D y (sphereLocalCoord4D y),
          swarmW09C_sphereLocalParam4D_mem_sphere y (sphereLocalCoord4D y)⟩ : SphereS2)),
          ψFun z = ψ₀ z := by rw [hp0]; exact hevy
      filter_upwards [hev, hp_c.continuousAt.eventually h_at] with v hv1 hv2
      rw [hv2, hv1, hψ_on_Y hy]
    · obtain ⟨rx, ex, hrx, _, hex_sm, hex_symm, _, hexu⟩ := swarmW12_sphere_local_chart g₁ hg₁_bij (ψFun y)
      let Bx := (fun u => (⟨sphereLocalParam4D (ψFun y) u,
        swarmW09C_sphereLocalParam4D_mem_sphere (ψFun y) u⟩ : SphereS2)) ''
          Metric.ball (sphereLocalCoord4D (ψFun y)) rx
      have hBx_nh : Bx ∈ 𝓝 (ψFun y) := (swarmW12_sphere_param_isOpen_ball (ψFun y) hrx).mem_nhds
        ⟨sphereLocalCoord4D (ψFun y), Metric.mem_ball_self hrx,
          Subtype.ext (swarmW12_sphereLocalParam4D_coord (ψFun y))⟩
      have hspec := (hext_pt y hy).choose_spec.2 Bx (by simpa [ψFun, hy] using hBx_nh)
      have hmaps : ∀ᶠ z in 𝓝 y, ψFun z ∈ Bx := by
        have hYnear : ∀ᶠ z in 𝓝[≠] y, z ∈ Y := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [((hYc_fin.sdiff (t := {y})).isClosed.isOpen_compl).mem_nhds
            (fun h => h.2 (Set.mem_singleton y))] with z hz hzne
          by_contra hny; exact hz ⟨hny, hzne⟩
        have h1 : ∀ᶠ z in 𝓝[≠] y, ψFun z ∈ Bx := by
          filter_upwards [hspec, hYnear] with z hz hzY; rwa [hψ_on_Y hzY]
        rw [eventually_nhdsWithin_iff] at h1
        filter_upwards [h1] with z hz
        by_cases hzy : z = y
        · subst hzy; exact mem_of_mem_nhds hBx_nh
        · exact hz hzy
      exact ⟨_, swarmW12_local_lift_smooth g₁ g₂ hg₂_bij hex_sm hex_symm hexu hψ_eq hmaps⟩
  have hψ_cont : Continuous ψFun := continuous_iff_continuousAt.mpr fun y => (hψ_loc y).choose_spec.2.2.1
  have hψ_open : IsOpenMap ψFun := fun U hU => isOpen_iff_mem_nhds.mpr <| by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, hcd, hbij, _, hev⟩ := hψ_loc y
    exact swarmW12_local_open_of_bij hcd hbij hev (hU.mem_nhds hy)
  have hX_dense : Dense X := fun x => by
    rw [Metric.mem_closure_iff]; intro ε hε
    by_cases hx : x ∈ X
    · exact ⟨x, hx, by simpa⟩
    · have hinf : (Metric.ball x ε).Infinite := by
        obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
          (((swarmW12_contDiff_sphereLocalParam4D x).continuous.subtype_mk _).continuousAt.preimage_mem_nhds
            (by rw [show (⟨sphereLocalParam4D x (sphereLocalCoord4D x), _⟩ : SphereS2) = x from
              Subtype.ext (swarmW12_sphereLocalParam4D_coord x)]; exact Metric.ball_mem_nhds x hε))
        have hseg_inf : (Set.Ioo (0 : ℝ) r).Infinite := Set.Ioo_infinite hr
        let γ : ℝ → SphereS2 := fun t =>
          ⟨sphereLocalParam4D x (sphereLocalCoord4D x + WithLp.toLp 2 ![t, 0]),
            swarmW09C_sphereLocalParam4D_mem_sphere x _⟩
        have hγ_inj : Function.Injective γ := fun s t he => by
          have := add_left_cancel (swarmW12_sphere_param_inj x he)
          simpa using congrArg (fun v : Euc 2 => v 0) this
        refine (hseg_inf.image hγ_inj.injOn).mono ?_
        rintro _ ⟨t, ⟨ht0, htr⟩, rfl⟩
        exact hr_sub (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          have hn : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ = t := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq ht0.le]
          rwa [hn])
      obtain ⟨z, hzb, hzn⟩ := (hinf.sdiff hD₁_fin).nonempty
      exact ⟨z, hzn, by rwa [dist_comm]⟩
  have hψ_inj : Function.Injective ψFun := by
    intro y₁ y₂ heq; by_contra hne
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hy₁, hy₂, hdisj⟩ := t2_separation hne
    have ho : IsOpen (ψFun '' U₁ ∩ ψFun '' U₂) := (hψ_open U₁ hU₁o).inter (hψ_open U₂ hU₂o)
    have hne_i : (ψFun '' U₁ ∩ ψFun '' U₂).Nonempty := ⟨ψFun y₁, ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, heq.symm⟩⟩
    obtain ⟨x, ⟨⟨z₁, hz₁, hx1⟩, ⟨z₂, hz₂, hx2⟩⟩, hxX⟩ := hX_dense.inter_open_nonempty _ ho hne_i
    have hz₁Y : z₁ ∈ Y := by
      rintro ⟨a, haD, hae⟩; rw [hψ_eq z₁, hx1] at hae
      exact hxX ((hX_uniq x hxX a hae) ▸ haD)
    have hz₂Y : z₂ ∈ Y := by
      rintro ⟨a, haD, hae⟩; rw [hψ_eq z₂, hx2] at hae
      exact hxX ((hX_uniq x hxX a hae) ▸ haD)
    have hez : z₁ = z₂ := hψ₀_inj hz₁Y hz₂Y (by rw [← hψ_on_Y hz₁Y, ← hψ_on_Y hz₂Y, hx1, hx2])
    exact Set.disjoint_left.mp hdisj hz₁ (hez ▸ hz₂)
  have hψ_surj : Function.Surjective ψFun := by
    have hcl : IsClosed (Set.range ψFun) := (isCompact_range hψ_cont).isClosed
    have hsub : X ⊆ Set.range ψFun := fun x hx => by
      obtain ⟨y, hy⟩ : g₁.core x ∈ Set.range g₂.core := hrange.symm ▸ ⟨x, rfl⟩
      have hyY : y ∈ Y := by rintro ⟨a, haD, hae⟩; rw [hy] at hae; exact hx ((hX_uniq x hx a hae) ▸ haD)
      exact ⟨y, by rw [hψ_on_Y hyY]; exact hX_uniq x hx _ ((hψ₀_eq hyY).trans hy)⟩
    intro x
    have := hcl.closure_eq ▸ closure_mono hsub (hX_dense x)
    exact this
  let ψ : SphereS2 ≃ₜ SphereS2 :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψFun ⟨hψ_inj, hψ_surj⟩) hψ_cont)
  -- Smoothness & bijective fderiv of stereographic conjugate `T : Euc 2 → Euc 2`
  let T : Euc 2 → Euc 2 := fun w => swarmW10StereoAt u₀ (ψ (swarmW10StereoAtInv u₀ w))
  have hT_cd_bij : ∀ w : Euc 2, ContDiffAt ℝ ∞ T w ∧ Function.Bijective (fderiv ℝ T w) := by
    intro w
    set y := swarmW10StereoAtInv u₀ w
    have hy_ne : y ≠ u₀ := swarmW10_stereoAtInv_ne u₀ w
    have hψy_ne : ψ y ≠ u₀ := fun h => hy_ne (ψ.injective (h.trans hψ_u₀.symm))
    obtain ⟨_, _, hst_spec⟩ := swarmW12_stereoAtInv_sign_const u₀
    obtain ⟨hτ_cd, hτ_w, hτ_ev, hτ_det, _⟩ := hst_spec w
    let τ : Euc 2 → Euc 2 := fun v =>
      let p := (swarmW10StereoAtInv u₀ v).1
      if 0 ≤ y.1 2 then WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]
      else WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]
    obtain ⟨h, hh_cd, hh_bij, _, hh_ev⟩ := hψ_loc y
    let ρ : Euc 2 → Euc 2 := fun u =>
      swarmW10StereoMinusInv (sphereReflectTo u₀ (sphereLocalParam4D (ψ y) u))
    have hρ_cd_det : ContDiffAt ℝ ∞ ρ (sphereLocalCoord4D (ψ y)) ∧
        Function.Bijective (fderiv ℝ ρ (sphereLocalCoord4D (ψ y))) := by
      let L : Euc 3 →L[ℝ] Euc 3 := swarmW12SphereReflectCLM u₀
      have hne_np : L (sphereLocalParam4D (ψ y) (sphereLocalCoord4D (ψ y))) ≠ northPoleS2.1 := by
        rw [swarmW12_sphereLocalParam4D_coord]
        exact fun h => hψy_ne ((swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ _).mp h)
      have hne1 : L (sphereLocalParam4D (ψ y) (sphereLocalCoord4D (ψ y))) 2 ≠ 1 := by
        intro h1; apply hne_np
        have hsq : ‖L (sphereLocalParam4D (ψ y) (sphereLocalCoord4D (ψ y)))‖ ^ 2 = 1 := by
          change ‖sphereReflectTo u₀ _‖ ^ 2 = 1
          rw [sphereReflectTo_norm, swarmW12_sphereLocalParam4D_coord,
              mem_sphere_zero_iff_norm.mp (ψ y).2]; norm_num
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        ext i; fin_cases i <;> simp [northPoleS2] <;> nlinarith
      have hLg : ContDiff ℝ ∞ (fun u => L (sphereLocalParam4D (ψ y) u)) :=
        L.contDiff.comp (swarmW12_contDiff_sphereLocalParam4D (ψ y))
      have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun u => L (sphereLocalParam4D (ψ y) u) j)
          (sphereLocalCoord4D (ψ y)) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _ hLg.contDiffAt
      have hρ_cd : ContDiffAt ℝ ∞ ρ (sphereLocalCoord4D (ψ y)) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _
          (contDiffAt_pi.mpr fun i => by
            fin_cases i
            · exact (hc 0).div (contDiffAt_const.sub (hc 2)) (sub_ne_zero.mpr hne1.symm)
            · exact (hc 1).div (contDiffAt_const.sub (hc 2)) (sub_ne_zero.mpr hne1.symm))
      obtain ⟨hτ2_cd, hτ2_w, hτ2_ev, hτ2_det, _⟩ := hst_spec (swarmW10StereoAt u₀ (ψ y))
      have hρ0 : ρ (sphereLocalCoord4D (ψ y)) = swarmW10StereoAt u₀ (ψ y) := by
        dsimp only [ρ, swarmW10StereoAt]; rw [swarmW12_sphereLocalParam4D_coord]
      have hright_inv : (fun v =>
          let p := (swarmW10StereoAtInv u₀ v).1
          if 0 ≤ (ψ y).1 2 then WithLp.toLp 2 ![p 0 / (1 + p 2), p 1 / (1 + p 2)]
          else WithLp.toLp 2 ![p 0 / (1 - p 2), -(p 1 / (1 - p 2))]) ∘ ρ =ᶠ[𝓝 (sphereLocalCoord4D (ψ y))] id := by
        have hopen_ne : IsOpen {u : Euc 2 | L (sphereLocalParam4D (ψ y) u) 2 ≠ 1} :=
          isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hLg.continuous)
        filter_upwards [hopen_ne.mem_nhds hne1] with u hu
        have hmem_s : (⟨sphereLocalParam4D (ψ y) u,
            swarmW09C_sphereLocalParam4D_mem_sphere (ψ y) u⟩ : SphereS2) ≠ u₀ := fun h => hu (by
          change sphereReflectTo u₀ _ 2 = 1
          have := (swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ _).mpr h
          rw [this]; rfl)
        have hri : (swarmW10StereoAtInv u₀ (ρ u)).1 = sphereLocalParam4D (ψ y) u :=
          congrArg Subtype.val (swarmW10_stereoAt_right_inv u₀ hmem_s)
        dsimp only [Function.comp_apply, id_eq]; rw [hri]
        unfold sphereLocalParam4D; split_ifs
        · exact swarmW12_hemiPlus_left_inv u
        · exact swarmW12_hemiMinusOriented_left_inv u
      have hst_y : swarmW10StereoAtInv u₀ (swarmW10StereoAt u₀ (ψ y)) = ψ y :=
        swarmW10_stereoAt_right_inv u₀ hψy_ne
      rw [hst_y] at hτ2_cd
      have hcomp := ((hρ0.symm ▸ hτ2_cd).differentiableAt (by simp)).hasFDerivAt.comp _
        (hρ_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd_id := (hright_inv.fderiv_eq (𝕜 := ℝ)).trans (fderiv_id (𝕜 := ℝ))
      have hinj : Function.Injective (fderiv ℝ ρ (sphereLocalCoord4D (ψ y))) := fun u₁ u₂ hu => by
        have := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f u₁) (hcomp.fderiv.symm.trans hfd_id)
        have := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f u₂) (hcomp.fderiv.symm.trans hfd_id)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at *
        grind
      exact ⟨hρ_cd, hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hh0 : h (sphereLocalCoord4D y) = sphereLocalCoord4D (ψ y) := by
      have hself := hh_ev.self_of_nhds
      rw [show (⟨sphereLocalParam4D y (sphereLocalCoord4D y), _⟩ : SphereS2) = y from
        Subtype.ext (swarmW12_sphereLocalParam4D_coord y)] at hself
      exact swarmW12_sphere_param_inj (ψ y) (hself.symm.trans
        (Subtype.ext (swarmW12_sphereLocalParam4D_coord (ψ y))).symm)
    have hτ_w' : τ w = sphereLocalCoord4D y := hτ_w
    have hT_ev : T =ᶠ[𝓝 w] ρ ∘ h ∘ τ := by
      have h_at : ∀ᶠ u in 𝓝 (τ w),
          ψFun ⟨sphereLocalParam4D y u, swarmW09C_sphereLocalParam4D_mem_sphere y u⟩ =
            ⟨sphereLocalParam4D (ψFun y) (h u), swarmW09C_sphereLocalParam4D_mem_sphere (ψFun y) (h u)⟩ := by
        rw [hτ_w']; exact hh_ev
      filter_upwards [hτ_ev, hτ_cd.continuousAt.eventually h_at] with v hv1 hv2
      change swarmW10StereoAt u₀ (ψFun (swarmW10StereoAtInv u₀ v)) = _
      have hev_s : swarmW10StereoAtInv u₀ v =
          ⟨sphereLocalParam4D y (τ v), swarmW09C_sphereLocalParam4D_mem_sphere y (τ v)⟩ :=
        Subtype.ext hv1.symm
      rw [hev_s, hv2]; rfl
    have hht_cd : ContDiffAt ℝ ∞ (h ∘ τ) w := (hτ_w'.symm ▸ hh_cd).comp w hτ_cd
    have hρ_at : ContDiffAt ℝ ∞ ρ (h (τ w)) := by rw [hτ_w', hh0]; exact hρ_cd_det.1
    have hcd : ContDiffAt ℝ ∞ T w := (hρ_at.comp w hht_cd).congr_of_eventuallyEq hT_ev
    have hτ_bij : Function.Bijective (fderiv ℝ τ w) :=
      (swarmW12_det_ne_zero_iff_bijective (fderiv ℝ τ w)).mp hτ_det
    have hfd_T : fderiv ℝ T w =
        (fderiv ℝ ρ (h (τ w))).comp ((fderiv ℝ h (τ w)).comp (fderiv ℝ τ w)) := by
      rw [hT_ev.fderiv_eq]
      have h1 := (hρ_at.differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hτ_w'.symm ▸ hh_cd).differentiableAt (by simp)).hasFDerivAt
      have h3 := (hτ_cd.differentiableAt (by simp)).hasFDerivAt
      exact (h1.comp w (h2.comp w h3)).fderiv
    refine ⟨hcd, ?_⟩
    rw [hfd_T]
    have hb1 : Function.Bijective (fderiv ℝ ρ (h (τ w))) := by rw [hτ_w', hh0]; exact hρ_cd_det.2
    have hb2 : Function.Bijective (fderiv ℝ h (τ w)) := by rw [hτ_w']; exact hh_bij
    exact hb1.comp (hb2.comp hτ_bij)
  have hT_cd : ContDiff ℝ ∞ T := contDiff_iff_contDiffAt.mpr fun w => (hT_cd_bij w).1
  have hT_bij : ∀ w, Function.Bijective (fderiv ℝ T w) := fun w => (hT_cd_bij w).2
  obtain ⟨ε, hεpm, hε_eq⟩ := swarmW12_det_sign_const_euc2 hT_cd hT_bij
  exact ⟨ψ, ε, hψ_u₀, hψ_eq, hεpm, hT_cd, hT_bij, hε_eq⟩

/-- Small constant normal pushoffs of a regular triple-point-free framed sphere remain
triple-point-free. -/
lemma swarmW12_sphere_constPushoff_no_triple
    (G : CInfFramedSphere M K)
    (hno_triple : ∀ a b c : SphereS2, a ≠ b → a ≠ c → b ≠ c →
      G.core a = G.core b → G.core a ≠ G.core c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : ClosedD2), ‖v.1‖ < ε →
        ∀ a b c : SphereS2, a ≠ b → a ≠ c → b ≠ c →
          G.parallelPushoff v a = G.parallelPushoff v b →
          G.parallelPushoff v a ≠ G.parallelPushoff v c := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨δ_inj, ε_inj, hδ_pos, hε_pos, _, hinj⟩ := sphere_framing_uniform_local_inj G
  let T : Set (SphereS2 × SphereS2 × SphereS2) :=
    {t | δ_inj ≤ ‖t.1.1 - t.2.1.1‖ ∧ δ_inj ≤ ‖t.1.1 - t.2.2.1‖ ∧ δ_inj ≤ ‖t.2.1.1 - t.2.2.1‖}
  have hT_cpt : IsCompact T :=
    ((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).norm).inter
    ((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm).inter
    (isClosed_le continuous_const ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm))).isCompact
  let f : (SphereS2 × SphereS2 × SphereS2) × Euc 2 → ℝ := fun p =>
    dist (G.extMap (p.1.1.1, p.2)) (G.extMap (p.1.2.1.1, p.2)) +
      dist (G.extMap (p.1.1.1, p.2)) (G.extMap (p.1.2.2.1, p.2))
  have hf_cont : Continuous f := by
    have hg : Continuous (fun q : SphereS2 × Euc 2 => G.extMap (q.1.1, q.2)) :=
      G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact ((hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
      (hg.comp (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk continuous_snd))).add
      ((hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
      (hg.comp (((continuous_snd.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)))
  have hf_pos : ∀ t ∈ T, 0 < f (t, 0) := by
    intro ⟨a, b, c⟩ ⟨hab, hac, hbc⟩
    have hne_ab : a ≠ b := fun h => by rw [h, sub_self, norm_zero] at hab; linarith
    have hne_ac : a ≠ c := fun h => by rw [h, sub_self, norm_zero] at hac; linarith
    have hne_bc : b ≠ c := fun h => by rw [h, sub_self, norm_zero] at hbc; linarith
    by_contra hle; push Not at hle
    have h1 : G.extMap (a.1, 0) = G.extMap (b.1, 0) := dist_eq_zero.mp (by
      linarith [dist_nonneg (x := G.extMap (a.1, 0)) (y := G.extMap (b.1, 0)),
        dist_nonneg (x := G.extMap (a.1, 0)) (y := G.extMap (c.1, 0))])
    have h2 : G.extMap (a.1, 0) = G.extMap (c.1, 0) := dist_eq_zero.mp (by
      linarith [dist_nonneg (x := G.extMap (a.1, 0)) (y := G.extMap (b.1, 0)),
        dist_nonneg (x := G.extMap (a.1, 0)) (y := G.extMap (c.1, 0))])
    rw [G.extMap_eq a ⟨0, mem_closedBall_self zero_le_one⟩,
        G.extMap_eq b ⟨0, mem_closedBall_self zero_le_one⟩] at h1
    rw [G.extMap_eq a ⟨0, mem_closedBall_self zero_le_one⟩,
        G.extMap_eq c ⟨0, mem_closedBall_self zero_le_one⟩] at h2
    exact hno_triple a b c hne_ab hne_ac hne_bc h1 h2
  have htube : T ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ {p | 0 < f p} := by
    rintro ⟨t, v⟩ ⟨ht, rfl⟩; exact hf_pos t ht
  obtain ⟨U, V, hUo, hVo, hTU, h0V, hUV⟩ :=
    generalized_tube_lemma hT_cpt isCompact_singleton (isOpen_lt continuous_const hf_cont) htube
  obtain ⟨ε_t, hεt_pos, hεt_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
  refine ⟨min (min ε_inj ε_t) (1 / 4), lt_min (lt_min hε_pos hεt_pos) (by norm_num),
    min_le_right _ _, fun v hv a b c hab hac hbc he1 he2 => ?_⟩
  have hvi : ‖v.1‖ < ε_inj := lt_of_lt_of_le hv ((min_le_left _ _).trans (min_le_left _ _))
  have hvt : ‖v.1‖ < ε_t := lt_of_lt_of_le hv ((min_le_left _ _).trans (min_le_right _ _))
  have hsep : ∀ {x y : SphereS2}, x ≠ y → G.parallelPushoff v x = G.parallelPushoff v y →
      δ_inj ≤ ‖x.1 - y.1‖ := fun {x y} hne hxy => by
    by_contra hlt
    exact hinj x y v.1 v.1 (not_le.mp hlt) hvi hvi (Or.inl hne)
      (by rwa [G.extMap_eq x v, G.extMap_eq y v])
  have htT : (a, b, c) ∈ T := ⟨hsep hab he1, hsep hac he2, hsep hbc (he1.symm.trans he2)⟩
  have hp := hUV (Set.mk_mem_prod (hTU htT) (hεt_sub (mem_ball_zero_iff.mpr hvt)))
  change 0 < dist (G.extMap (a.1, v.1)) (G.extMap (b.1, v.1)) +
    dist (G.extMap (a.1, v.1)) (G.extMap (c.1, v.1)) at hp
  change G.framing (a, v) = G.framing (b, v) at he1
  change G.framing (a, v) = G.framing (c, v) at he2
  rw [G.extMap_eq a v, G.extMap_eq b v, G.extMap_eq c v, ← he1, ← he2] at hp
  simp at hp

end SphereReparam

section FineFillingUpgrade

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

private def swarmW12Concat3Homotopy
    (H₁ H₂ H₃ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M))
    (h12 : ∀ t, H₁ (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
      H₂ (⟨0, left_mem_Icc.mpr zero_le_one⟩, t))
    (h23 : ∀ t, H₂ (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
      H₃ (⟨0, left_mem_Icc.mpr zero_le_one⟩, t)) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) := by
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_c : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let f₁ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → M := fun p => H₁ (clamp (3 * p.1.1), p.2)
  let f₂ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → M := fun p => H₂ (clamp (3 * p.1.1 - 1), p.2)
  let f₃ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → M := fun p => H₃ (clamp (3 * p.1.1 - 2), p.2)
  have hc₁ : Continuous f₁ := H₁.continuous.comp ((hcl_c.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  have hc₂ : Continuous f₂ := H₂.continuous.comp ((hcl_c.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd)
  have hc₃ : Continuous f₃ := H₃.continuous.comp ((hcl_c.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd)
  let g₂₃ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → M := fun p => if p.1.1 ≤ 2 / 3 then f₂ p else f₃ p
  have hg₂₃ : Continuous g₂₃ := Continuous.if_le hc₂ hc₃
    (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => by
      dsimp only [f₂, f₃]
      have h1 : clamp (3 * p.1.1 - 1) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext; change max 0 (min 1 (3 * p.1.1 - 1)) = 1; rw [hp]; norm_num
      have h2 : clamp (3 * p.1.1 - 2) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext; change max 0 (min 1 (3 * p.1.1 - 2)) = 0; rw [hp]; norm_num
      rw [h1, h2]; exact h23 p.2
  refine ⟨fun p => if p.1.1 ≤ 1 / 3 then f₁ p else g₂₃ p,
    Continuous.if_le hc₁ hg₂₃ (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => by
      dsimp only [f₁, g₂₃, f₂]
      have hle : p.1.1 ≤ 2 / 3 := by linarith
      simp only [hle, ↓reduceIte]
      have h1 : clamp (3 * p.1.1) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext; change max 0 (min 1 (3 * p.1.1)) = 1; rw [hp]; norm_num
      have h2 : clamp (3 * p.1.1 - 1) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext; change max 0 (min 1 (3 * p.1.1 - 1)) = 0; rw [hp]; norm_num
      rw [h1, h2]; exact h12 p.2⟩

private lemma swarmW12_stereoAt_norm_le_of_dist_ge {u₀ y : SphereS2} {ρ : ℝ}
    (hρ : 0 < ρ) (hd : ρ ≤ dist y u₀) :
    ‖swarmW10StereoAt u₀ y‖ ≤ 2 / ρ := by
  have hy_ne : y ≠ u₀ := fun h => by rw [h, dist_self] at hd; linarith
  set w := swarmW10StereoAt u₀ y
  have hw : swarmW10StereoAtInv u₀ w = y := swarmW10_stereoAt_right_inv u₀ hy_ne
  have hdist : dist y u₀ = ‖sphereS2HemisphereMinus w - northPoleS2.1‖ := by
    rw [← hw]
    change ‖swarmW12SphereReflectCLM u₀ (sphereS2HemisphereMinus w) - u₀.1‖ = _
    rw [← sphereReflectTo_northPole u₀]
    change ‖swarmW12SphereReflectCLM u₀ _ - swarmW12SphereReflectCLM u₀ _‖ = _
    rw [← map_sub]; exact sphereReflectTo_norm u₀ _
  have hsq : ‖sphereS2HemisphereMinus w - northPoleS2.1‖ ^ 2 = 4 / stereoDenom w := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hdn : stereoDenom w ≠ 0 := (stereoDenom_pos w).ne'
    simp [sphereS2HemisphereMinus, northPoleS2]
    field_simp [hdn]; unfold stereoDenom; simp only [sq_abs]; ring
  have hden_eq : stereoDenom w = ‖w‖ ^ 2 + 1 := by
    unfold stereoDenom; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp; ring
  have hρsq : ρ ^ 2 ≤ 4 / (‖w‖ ^ 2 + 1) := by
    rw [← hden_eq, ← hsq, ← hdist]; exact sq_le_sq' (by linarith [dist_nonneg (x := y) (y := u₀)]) hd
  rw [le_div_iff₀ (by positivity : 0 < ‖w‖ ^ 2 + 1)] at hρsq
  have hle_sq : ‖w‖ ^ 2 ≤ (2 / ρ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hρ)]; nlinarith [sq_pos_of_pos hρ]
  nlinarith [norm_nonneg w, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ.le]

private lemma swarmW12_dist_ge_of_stereoAt_norm_le {u₀ : SphereS2} {w : Euc 2} {R : ℝ}
    (hR : 0 ≤ R) (hw : ‖w‖ ≤ R) :
    2 / Real.sqrt (R ^ 2 + 1) ≤ dist (swarmW10StereoAtInv u₀ w) u₀ := by
  have hdist : dist (swarmW10StereoAtInv u₀ w) u₀ = ‖sphereS2HemisphereMinus w - northPoleS2.1‖ := by
    change ‖swarmW12SphereReflectCLM u₀ (sphereS2HemisphereMinus w) - u₀.1‖ = _
    rw [← sphereReflectTo_northPole u₀]
    change ‖swarmW12SphereReflectCLM u₀ _ - swarmW12SphereReflectCLM u₀ _‖ = _
    rw [← map_sub]; exact sphereReflectTo_norm u₀ _
  have hsq : ‖sphereS2HemisphereMinus w - northPoleS2.1‖ ^ 2 = 4 / (‖w‖ ^ 2 + 1) := by
    have hden_eq : stereoDenom w = ‖w‖ ^ 2 + 1 := by
      unfold stereoDenom; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp; ring
    rw [← hden_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hdn : stereoDenom w ≠ 0 := (stereoDenom_pos w).ne'
    simp [sphereS2HemisphereMinus, northPoleS2]
    field_simp [hdn]; unfold stereoDenom; simp only [sq_abs]; ring
  rw [hdist]
  have hle : (2 / Real.sqrt (R ^ 2 + 1)) ^ 2 ≤ 4 / (‖w‖ ^ 2 + 1) := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + 1)]
    norm_num
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [norm_nonneg w]
  rw [← hsq] at hle
  nlinarith [norm_nonneg (sphereS2HemisphereMinus w - northPoleS2.1),
    div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (R ^ 2 + 1))]

set_option maxHeartbeats 1200000 in
/-- **Unified Fine-Scale Clause-6 Filling-Disc Upgrade Across Arbitrary Pole-Fixing Sphere Homeos**:
Upgrades a `swarmW12FineFillRadius η_fill`-controlled core filling disc `D₀` (avoiding closed `Obs`)
for `(G₁, G₂)` at `(p₁, q₁), (p₂, q₂)` to an `η_fill`-controlled `whitneySegLoop` filling disc
avoiding `Obs` for ANY two caps whose cores on `[x₁, x₂]` and `[y₁, y₂]` equal `G₁_v₁ ∘ ψ₁ ∘ stereo`
and `G₂_v₂ ∘ ψ₂ ∘ stereo` for ANY pole-fixing homeomorphisms `ψ₁, ψ₂ : SphereS2 ≃ₜ SphereS2`! -/
theorem swarmW12_upgrade_core_filling_via_reparam
    (η_fill : ControlRadius) (hr : Continuous r)
    {Obs : Set M} (hObs_cl : IsClosed Obs)
    (G₁ G₂ : CInfFramedSphere M K)
    (hG₁_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range G₁.framing))
    (hG₂_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range G₂.framing))
    (u₀₁ u₀₂ p₁ p₂ q₁ q₂ : SphereS2)
    (h₁ : G₁.core p₁ = G₂.core q₁) (h₂ : G₁.core p₂ = G₂.core q₂)
    (hp₁ : p₁ ≠ u₀₁) (hp₂ : p₂ ≠ u₀₁) (hq₁ : q₁ ≠ u₀₂) (hq₂ : q₂ ≠ u₀₂)
    (hG₁_av : ∀ y : SphereS2, y ≠ u₀₁ → G₁.core y ∉ Obs)
    (hG₂_av : ∀ y : SphereS2, y ≠ u₀₂ → G₂.core y ∉ Obs)
    (D₀ : C(ClosedD2, M))
    (hD₀_bdy : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) =
      swarmW10SphereSegLoop G₁ G₂ u₀₁ u₀₂ p₁ p₂ q₁ q₂ h₁ h₂ hp₁ hp₂ hq₁ hq₂ z)
    (hD₀_av : Disjoint (Set.range D₀) Obs)
    (hD₀_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D₀)) :
    ∃ (δ_pt δ_v : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧
      ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2)
        (ψ₁ ψ₂ : SphereS2 ≃ₜ SphereS2)
        (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2)
        (w₁ w₂ z₁ z₂ : Euc 2)
        (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
        ‖v₁.1‖ < δ_v → ‖v₂.1‖ < δ_v →
        dist u_g1 u₀₁ < δ_pt → dist u_g2 u₀₂ < δ_pt →
        ψ₁ u_g1 = u_g1 → ψ₂ u_g2 = u_g2 →
        dist (ψ₁ (swarmW10StereoAtInv u_g1 w₁)) p₁ < δ_pt →
        dist (ψ₁ (swarmW10StereoAtInv u_g1 w₂)) p₂ < δ_pt →
        dist (ψ₂ (swarmW10StereoAtInv u_g2 z₁)) q₁ < δ_pt →
        dist (ψ₂ (swarmW10StereoAtInv u_g2 z₂)) q₂ < δ_pt →
        (∀ y : SphereS2, y ≠ u_g1 → G₁.parallelPushoff v₁ y ∉ Obs) →
        (∀ y : SphereS2, y ≠ u_g2 → G₂.parallelPushoff v₂ y ∉ Obs) →
        (∀ t : Set.Icc (0 : ℝ) 1,
          f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            G₁.parallelPushoff v₁ (ψ₁ (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
        (∀ t : Set.Icc (0 : ℝ) 1,
          g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
            G₂.parallelPushoff v₂ (ψ₂ (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) Obs ∧
          HasControlDiameter r η_fill (Set.range D₁) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  -- Step 1: Small Euclidean chart balls at `m₁ = G₁.core p₁`, `m₂ = G₁.core p₂` inside `Obsᶜ` of diameter `< η_fine`
  have hchart : ∀ (m : M), m ∉ Obs → ∃ (ρ δ_m : ℝ), 0 < ρ ∧ 0 < δ_m ∧
      Metric.ball (chartAt Euc4 m m) ρ ⊆ (chartAt Euc4 m).target ∧
      Disjoint ((chartAt Euc4 m).symm '' Metric.ball (chartAt Euc4 m m) ρ) Obs ∧
      HasControlDiameter r (swarmW12FineFillRadius η_fill)
        ((chartAt Euc4 m).symm '' Metric.ball (chartAt Euc4 m m) ρ) ∧
      ∀ q : M, dist q m < δ_m →
        q ∈ (chartAt Euc4 m).source ∧ chartAt Euc4 m q ∈ Metric.ball (chartAt Euc4 m m) ρ := by
    intro m hm
    let e := chartAt Euc4 m
    have hms : m ∈ e.source := mem_chart_source Euc4 m
    have hmt : e m ∈ e.target := e.map_source hms
    have hsm_pt : HasControlDiameter r (swarmW12FineFillRadius η_fill) {m} := fun x hx y hy => by
      rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, dist_self]
      exact (swarmW12FineFillRadius η_fill).pos _
    obtain ⟨δ_c, hδc_pos, hδc_sm⟩ :=
      swarmW10_hasControlDiameter_thickening_of_compact hr isCompact_singleton hsm_pt
    have hUo : IsOpen (e.target ∩ e.symm ⁻¹' (Obsᶜ ∩ Metric.ball m δ_c)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (hObs_cl.isOpen_compl.inter Metric.isOpen_ball)
    have hmU : e m ∈ e.target ∩ e.symm ⁻¹' (Obsᶜ ∩ Metric.ball m δ_c) :=
      ⟨hmt, by
        change e.symm (e m) ∈ Obsᶜ ∩ Metric.ball m δ_c
        rw [e.left_inv hms]; exact ⟨hm, Metric.mem_ball_self hδc_pos⟩⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hUo (e m) hmU
    have hVo : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e m) ρ) :=
      e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    obtain ⟨δ_m, hδm_pos, hδm_sub⟩ := Metric.isOpen_iff.mp hVo m ⟨hms, Metric.mem_ball_self hρ_pos⟩
    refine ⟨ρ, δ_m, hρ_pos, hδm_pos, fun z hz => (hρ_sub hz).1,
      Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hρ_sub hz).2.1),
      hδc_sm.mono (by rintro _ ⟨z, hz, rfl⟩; rw [Metric.thickening_singleton]; exact (hρ_sub hz).2.2),
      fun q hq => hδm_sub hq⟩
  obtain ⟨ρ₁, δm₁, hρ₁, hδm₁, htgt₁, hav₁, hsm₁, hsrc₁⟩ := hchart (G₁.core p₁) (hG₁_av p₁ hp₁)
  obtain ⟨ρ₂, δm₂, hρ₂, hδm₂, htgt₂, hav₂, hsm₂, hsrc₂⟩ := hchart (G₁.core p₂) (hG₁_av p₂ hp₂)
  -- Step 2: Pole margin `ρ_p` separating `p₁, p₂` from `u₀₁` and `q₁, q₂` from `u₀₂`
  let ρ_p : ℝ := min (min (dist p₁ u₀₁) (dist p₂ u₀₁)) (min (dist q₁ u₀₂) (dist q₂ u₀₂))
  have hρp_pos : 0 < ρ_p := lt_min
    (lt_min (dist_pos.mpr hp₁) (dist_pos.mpr hp₂))
    (lt_min (dist_pos.mpr hq₁) (dist_pos.mpr hq₂))
  -- Safe sphere collar margin for straight push `(s, y) ↦ G.extMap (y, s • v)` away from `u₀`:
  let d_safe : ℝ := 2 / Real.sqrt ((2 / (ρ_p / 2)) ^ 2 + 1)
  have hds_pos : 0 < d_safe := by positivity
  have hpush_av : ∀ (G : CInfFramedSphere M K) (u₀ : SphereS2),
      (∀ y : SphereS2, y ≠ u₀ → G.core y ∉ Obs) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (y : SphereS2) (v : Euc 2),
        d_safe / 2 ≤ dist y u₀ → ‖v‖ < ε → G.extMap (y.1, v) ∉ Obs := by
    intro G u₀ hav
    let Kc : Set SphereS2 := {y | d_safe / 2 ≤ dist y u₀}
    have hKc : IsCompact Kc := (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
    have hg : Continuous (fun q : SphereS2 × Euc 2 => G.extMap (q.1.1, q.2)) :=
      G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨U, V, _, hVo, hKU, h0V, hUV⟩ := generalized_tube_lemma hKc isCompact_singleton
      (hObs_cl.isOpen_compl.preimage hg) (by
        rintro ⟨y, v⟩ ⟨hy, rfl⟩
        change G.extMap (y.1, 0) ∉ Obs
        rw [G.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩]
        exact hav y (fun h => by change d_safe / 2 ≤ dist y u₀ at hy; rw [h, dist_self] at hy; linarith))
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
    exact ⟨ε, hε, fun y v hy hv => hUV (Set.mk_mem_prod (hKU hy) (hεsub (mem_ball_zero_iff.mpr hv)))⟩
  obtain ⟨εp₁, hεp₁, hpush₁⟩ := hpush_av G₁ u₀₁ hG₁_av
  obtain ⟨εp₂, hεp₂, hpush₂⟩ := hpush_av G₂ u₀₂ hG₂_av
  -- Step 3: Endpoint continuity margins so endpoint tracks stay inside `ball m_r δm_r`
  have hep_cont : ∀ (G : CInfFramedSphere M K) (u₀ p : SphereS2) (hp : p ≠ u₀) {δm : ℝ} (hδm : 0 < δm),
      ∃ (dp dv : ℝ), 0 < dp ∧ 0 < dv ∧
        ∀ (a : SphereS2) (v : Euc 2) (s : ℝ),
          dist a p < dp → ‖v‖ < dv → s ∈ Set.Icc (0 : ℝ) 1 →
          dist (G.extMap (a.1, s • v)) (G.core p) < δm ∧
          dist (G.core (swarmW10StereoAtInv u₀ ((1 - s) • swarmW10StereoAt u₀ p + s • swarmW10StereoAt u₀ a)))
            (G.core p) < δm := by
    intro G u₀ p hp δm hδm
    have hg : Continuous (fun q : SphereS2 × Euc 2 => G.extMap (q.1.1, q.2)) :=
      G.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have h0_eq : G.extMap (p.1, 0) = G.core p := G.extMap_eq p ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨r1, hr1, hr1_sub⟩ := Metric.mem_nhds_iff.mp
      ((hg.continuousAt (x := (p, 0))).preimage_mem_nhds
        (show Metric.ball (G.core p) δm ∈ 𝓝 (G.extMap (p.1, 0)) by
          rw [h0_eq]; exact Metric.ball_mem_nhds _ hδm))
    have hst_c : ContinuousAt (swarmW10StereoAt u₀) p := by
      have hne1 : (sphereReflectTo u₀ p.1) 2 ≠ 1 := fun h1 => hp
        ((swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ p).mp (by
          have hsq : ‖sphereReflectTo u₀ p.1‖ ^ 2 = 1 := by
            rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp p.2]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1] at hsq
          simp only [Real.norm_eq_abs, sq_abs] at hsq
          ext i; fin_cases i <;> simp [northPoleS2] <;> nlinarith))
      have hL : Continuous (fun y : SphereS2 => sphereReflectTo u₀ y.1) :=
        (continuous_sphereReflectTo u₀).comp continuous_subtype_val
      have hc : ∀ j : Fin 3, ContinuousAt (fun y : SphereS2 => (sphereReflectTo u₀ y.1) j) p :=
        fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hL).continuousAt
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
        (continuousAt_pi.mpr fun i => by
          fin_cases i
          · exact (hc 0).div (continuousAt_const.sub (hc 2)) (sub_ne_zero.mpr hne1.symm)
          · exact (hc 1).div (continuousAt_const.sub (hc 2)) (sub_ne_zero.mpr hne1.symm))
    obtain ⟨rw_, hrw, hrw_sub⟩ := Metric.mem_nhds_iff.mp
      ((G.core.continuous.comp (swarmW10_continuous_stereoAtInv u₀)).continuousAt.preimage_mem_nhds
        (show Metric.ball (G.core p) δm ∈ 𝓝 (G.core (swarmW10StereoAtInv u₀ (swarmW10StereoAt u₀ p))) by
          rw [swarmW10_stereoAt_right_inv u₀ hp]; exact Metric.ball_mem_nhds _ hδm))
    obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp
      (hst_c.preimage_mem_nhds (Metric.ball_mem_nhds _ hrw))
    refine ⟨min r1 r2, r1, lt_min hr1 hr2, hr1, fun a v s ha hv hs => ⟨?_, ?_⟩⟩
    · have hm_pair : (a, s • v) ∈ Metric.ball (p, (0 : Euc 2)) r1 := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨lt_of_lt_of_le ha (min_le_left _ _), ?_⟩
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs.2) hv
      exact hr1_sub hm_pair
    · refine hrw_sub (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm, show (1 - s) • swarmW10StereoAt u₀ p + s • swarmW10StereoAt u₀ a -
          swarmW10StereoAt u₀ p = s • (swarmW10StereoAt u₀ a - swarmW10StereoAt u₀ p) by module,
        norm_smul, Real.norm_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2)
        (by simpa [dist_eq_norm] using hr2_sub (lt_of_lt_of_le ha (min_le_right _ _)))
  obtain ⟨dp₁, dv₁, hdp₁, hdv₁, hep₁⟩ := hep_cont G₁ u₀₁ p₁ hp₁ hδm₁
  obtain ⟨dp₂, dv₂, hdp₂, hdv₂, hep₂⟩ := hep_cont G₁ u₀₁ p₂ hp₂ hδm₂
  obtain ⟨dq₁, dw₁, hdq₁, hdw₁, heq₁⟩ := hep_cont G₂ u₀₂ q₁ hq₁ hδm₁
  obtain ⟨dq₂, dw₂, hdq₂, hdw₂, heq₂⟩ := hep_cont G₂ u₀₂ q₂ hq₂ hδm₂
  let δ_pt := min (min (ρ_p / 4) (d_safe / 2)) (min (min dp₁ dp₂) (min dq₁ dq₂))
  let δ_v := min (min εp₁ εp₂) (min (min dv₁ dv₂) (min dw₁ dw₂))
  refine ⟨δ_pt, δ_v,
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min hdp₁ hdp₂) (lt_min hdq₁ hdq₂)),
    lt_min (lt_min hεp₁ hεp₂) (lt_min (lt_min hdv₁ hdv₂) (lt_min hdw₁ hdw₂)),
    ?_⟩
  intro v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
    hv₁ hv₂ hug₁ hug₂ hψ₁0 hψ₂0 ha₁ ha₂ hb₁ hb₂ hgv₁ hgv₂ hf_eq hg_eq
  -- Build side homotopy helper `mkSide`
  have mkSide : ∀ (G : CInfFramedSphere M K) (u₀ u_g pA pB : SphereS2)
      (hpA : pA ≠ u₀) (hpB : pB ≠ u₀) (v : ClosedD2) (ψ : SphereS2 ≃ₜ SphereS2)
      (h : C(ClosedD2, M)) (cA cB : ClosedD2) (uA uB : Euc 2),
      ρ_p ≤ dist pA u₀ → ρ_p ≤ dist pB u₀ →
      dist u_g u₀ < min (ρ_p / 4) (d_safe / 2) →
      dist (ψ (swarmW10StereoAtInv u_g uA)) pA < ρ_p / 4 →
      dist (ψ (swarmW10StereoAtInv u_g uB)) pB < ρ_p / 4 →
      ψ u_g = u_g →
      (∀ y, y ≠ u₀ → G.core y ∉ Obs) →
      (∀ y, y ≠ u_g → G.parallelPushoff v y ∉ Obs) →
      (∀ y (w : Euc 2), d_safe / 2 ≤ dist y u₀ → ‖w‖ ≤ ‖v.1‖ → G.extMap (y.1, w) ∉ Obs) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        dist (G.extMap ((ψ (swarmW10StereoAtInv u_g uA)).1, s • v.1)) (G.core pA) < δm₁ ∧
        dist (G.core (swarmW10StereoAtInv u₀ ((1 - s) • swarmW10StereoAt u₀ pA +
          s • swarmW10StereoAt u₀ (ψ (swarmW10StereoAtInv u_g uA))))) (G.core pA) < δm₁) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        dist (G.extMap ((ψ (swarmW10StereoAtInv u_g uB)).1, s • v.1)) (G.core pB) < δm₂ ∧
        dist (G.core (swarmW10StereoAtInv u₀ ((1 - s) • swarmW10StereoAt u₀ pB +
          s • swarmW10StereoAt u₀ (ψ (swarmW10StereoAtInv u_g uB))))) (G.core pB) < δm₂) →
      (∀ t : Set.Icc (0 : ℝ) 1,
        h (closedD2Seg cA cB t.1 t.2.1 t.2.2) =
          G.parallelPushoff v (ψ (swarmW10StereoAtInv u_g ((1 - t.1) • uA + t.1 • uB)))) →
      ∃ K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
        (∀ t, K (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
          G.core (swarmW10StereoAtInv u₀ ((1 - t.1) • swarmW10StereoAt u₀ pA + t.1 • swarmW10StereoAt u₀ pB))) ∧
        (∀ t, K (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = h (closedD2Seg cA cB t.1 t.2.1 t.2.2)) ∧
        Disjoint (Set.range K) Obs ∧
        Set.range K ⊆ Set.range G.framing ∧
        (∀ s, dist (K (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) (G.core pA) < δm₁) ∧
        (∀ s, dist (K (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) (G.core pB) < δm₂) := by
    intro G u₀ u_g pA pB hpA hpB v ψ h cA cB uA uB hdA hdB hug hda hdb hψ0
      hav0 havv hpush hedA hedB hheq
    set aA := ψ (swarmW10StereoAtInv u_g uA)
    set aB := ψ (swarmW10StereoAtInv u_g uB)
    have haA_g : ρ_p / 2 ≤ dist aA u_g := by
      have h1 := dist_triangle pA aA u_g
      have h2 := dist_triangle pA u_g u₀
      rw [dist_comm pA aA] at h1
      linarith [lt_of_lt_of_le hug (min_le_left _ _)]
    have haB_g : ρ_p / 2 ≤ dist aB u_g := by
      have h1 := dist_triangle pB aB u_g
      have h2 := dist_triangle pB u_g u₀
      rw [dist_comm pB aB] at h1
      linarith [lt_of_lt_of_le hug (min_le_left _ _)]
    have haA_ne : aA ≠ u_g := fun he => by rw [he, dist_self] at haA_g; linarith
    have haB_ne : aB ≠ u_g := fun he => by rw [he, dist_self] at haB_g; linarith
    let seg_g : Set.Icc (0 : ℝ) 1 → SphereS2 := fun t =>
      swarmW10StereoAtInv u_g ((1 - t.1) • swarmW10StereoAt u_g aA + t.1 • swarmW10StereoAt u_g aB)
    have hseg_g_c : Continuous seg_g := (swarmW10_continuous_stereoAtInv u_g).comp (by fun_prop)
    have hseg_g_far : ∀ t, d_safe / 2 ≤ dist (seg_g t) u₀ := fun t => by
      have hnA := swarmW12_stereoAt_norm_le_of_dist_ge (half_pos hρp_pos) haA_g
      have hnB := swarmW12_stereoAt_norm_le_of_dist_ge (half_pos hρp_pos) haB_g
      have hnt : ‖(1 - t.1) • swarmW10StereoAt u_g aA + t.1 • swarmW10StereoAt u_g aB‖ ≤ 2 / (ρ_p / 2) :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1]
          nlinarith [t.2.1, t.2.2])
      have hdg : d_safe ≤ dist (seg_g t) u_g :=
        swarmW12_dist_ge_of_stereoAt_norm_le (by positivity) hnt
      have htri := dist_triangle (seg_g t) u₀ u_g
      rw [dist_comm u₀ u_g] at htri
      linarith [lt_of_lt_of_le hug (min_le_right _ _)]
    have hseg_g_ne0 : ∀ t, seg_g t ≠ u₀ := fun t he => by
      have := hseg_g_far t; rw [he, dist_self] at this; linarith
    have hst_cont_on : ∀ (up : SphereS2) {f_s : Set.Icc (0 : ℝ) 1 → SphereS2},
        Continuous f_s → (∀ t, f_s t ≠ up) → Continuous (fun t => swarmW10StereoAt up (f_s t)) := by
      intro up f_s hfc hfne
      have hne1 : ∀ t, (sphereReflectTo up (f_s t).1) 2 ≠ 1 := fun t h1 => hfne t
        ((swarmW10_sphereReflectTo_apply_eq_northPole_iff up _).mp (by
          have hsq : ‖sphereReflectTo up (f_s t).1‖ ^ 2 = 1 := by
            rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp (f_s t).2]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1] at hsq
          simp only [Real.norm_eq_abs, sq_abs] at hsq
          ext i; fin_cases i <;> simp [northPoleS2] <;> nlinarith))
      have hL : Continuous (fun t => sphereReflectTo up (f_s t).1) :=
        (continuous_sphereReflectTo up).comp (continuous_subtype_val.comp hfc)
      have hc : ∀ j : Fin 3, Continuous (fun t => (sphereReflectTo up (f_s t).1) j) :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hL
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (hc 0).div (continuous_const.sub (hc 2)) (fun t => sub_ne_zero.mpr (hne1 t).symm)
        · exact (hc 1).div (continuous_const.sub (hc 2)) (fun t => sub_ne_zero.mpr (hne1 t).symm))
    let H₁ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
      ⟨fun p => G.core (swarmW10StereoAtInv u₀
        ((1 - p.1.1) • ((1 - p.2.1) • swarmW10StereoAt u₀ pA + p.2.1 • swarmW10StereoAt u₀ pB) +
          p.1.1 • swarmW10StereoAt u₀ (seg_g p.2))),
       G.core.continuous.comp ((swarmW10_continuous_stereoAtInv u₀).comp
         (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (by fun_prop)).add
           ((continuous_subtype_val.comp continuous_fst).smul
             ((hst_cont_on u₀ hseg_g_c hseg_g_ne0).comp continuous_snd))))⟩
    let H₂ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
      ⟨fun p => G.extMap ((seg_g p.2).1, p.1.1 • v.1),
       G.contMDiff_extMap.continuous.comp
         ((continuous_subtype_val.comp (hseg_g_c.comp continuous_snd)).prodMk
           ((continuous_subtype_val.comp continuous_fst).smul continuous_const))⟩
    let γ_in : Set.Icc (0 : ℝ) 1 → SphereS2 := fun t =>
      ψ (swarmW10StereoAtInv u_g ((1 - t.1) • uA + t.1 • uB))
    have hγ_c : Continuous γ_in := ψ.continuous.comp ((swarmW10_continuous_stereoAtInv u_g).comp (by fun_prop))
    have hγ_ne : ∀ t, γ_in t ≠ u_g := fun t he =>
      swarmW10_stereoAtInv_ne u_g _ (ψ.injective (he.trans hψ0.symm))
    let H₃ : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
      ⟨fun p => G.parallelPushoff v (swarmW10StereoAtInv u_g
        ((1 - p.1.1) • ((1 - p.2.1) • swarmW10StereoAt u_g aA + p.2.1 • swarmW10StereoAt u_g aB) +
          p.1.1 • swarmW10StereoAt u_g (γ_in p.2))),
       (G.parallelPushoff v).continuous.comp ((swarmW10_continuous_stereoAtInv u_g).comp
         (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (by fun_prop)).add
           ((continuous_subtype_val.comp continuous_fst).smul
             ((hst_cont_on u_g hγ_c hγ_ne).comp continuous_snd))))⟩
    have h12 : ∀ t, H₁ (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
        H₂ (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) := fun t => by
      dsimp only [H₁, H₂, ContinuousMap.coe_mk]
      simp only [sub_self, zero_smul, zero_add, one_smul, swarmW10_stereoAt_right_inv u₀ (hseg_g_ne0 t)]
      exact (G.extMap_eq (seg_g t) ⟨0, mem_closedBall_self zero_le_one⟩).symm
    have h23 : ∀ t, H₂ (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
        H₃ (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) := fun t => by
      dsimp only [H₂, H₃, ContinuousMap.coe_mk, seg_g]
      simp only [one_smul, sub_zero, zero_smul, add_zero]
      exact G.extMap_eq _ v
    let K := swarmW12Concat3Homotopy H₁ H₂ H₃ h12 h23
    have hK_rng : ∀ p, K p ∈ Set.range H₁ ∪ Set.range H₂ ∪ Set.range H₃ := fun p => by
      dsimp only [K, swarmW12Concat3Homotopy, ContinuousMap.coe_mk]
      split_ifs
      · exact Or.inl (Or.inl ⟨_, rfl⟩)
      · exact Or.inl (Or.inr ⟨_, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
    have hseg0 : seg_g ⟨0, left_mem_Icc.mpr zero_le_one⟩ = aA := by
      dsimp only [seg_g]; simp [swarmW10_stereoAt_right_inv u_g haA_ne]
    have hseg1 : seg_g ⟨1, right_mem_Icc.mpr zero_le_one⟩ = aB := by
      dsimp only [seg_g]; simp [swarmW10_stereoAt_right_inv u_g haB_ne]
    refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; dsimp only [K, swarmW12Concat3Homotopy, ContinuousMap.coe_mk]
      simp only [show (0 : ℝ) ≤ 1 / 3 by norm_num, ↓reduceIte]
      change H₁ (⟨max 0 (min 1 (3 * 0)), _⟩, t) = _
      simp [H₁]
    · intro t; dsimp only [K, swarmW12Concat3Homotopy, ContinuousMap.coe_mk]
      simp only [show ¬ ((1 : ℝ) ≤ 1 / 3) by norm_num, show ¬ ((1 : ℝ) ≤ 2 / 3) by norm_num, ↓reduceIte]
      change H₃ (⟨max 0 (min 1 (3 * 1 - 2)), _⟩, t) = _
      rw [hheq t]
      have h1 : max (0 : ℝ) (min 1 (3 * 1 - 2)) = 1 := by norm_num
      dsimp only [H₃, ContinuousMap.coe_mk]; rw [h1]
      simp [swarmW10_stereoAt_right_inv u_g (hγ_ne t), γ_in]
    · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      rcases hK_rng p with (⟨q, hq⟩ | ⟨q, hq⟩) | ⟨q, hq⟩ <;> rw [← hq]
      · exact hav0 _ (swarmW10_stereoAtInv_ne u₀ _)
      · refine hpush _ _ (hseg_g_far q.2) ?_
        rw [norm_smul, Real.norm_of_nonneg q.1.2.1]; exact mul_le_of_le_one_left (norm_nonneg _) q.1.2.2
      · exact havv _ (swarmW10_stereoAtInv_ne u_g _)
    · rintro _ ⟨p, rfl⟩
      rcases hK_rng p with (⟨q, hq⟩ | ⟨q, hq⟩) | ⟨q, hq⟩ <;> rw [← hq]
      · exact G.range_core_subset ⟨_, rfl⟩
      · let sv : ClosedD2 := ⟨q.1.1 • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) q.1.2.2).trans (norm_le_one_of_closedD2 v))⟩
        exact ⟨(seg_g q.2, sv), (G.extMap_eq (seg_g q.2) sv).symm⟩
      · exact ⟨(_, v), rfl⟩
    · intro s; dsimp only [K, swarmW12Concat3Homotopy, ContinuousMap.coe_mk]
      split_ifs
      · dsimp only [H₁, ContinuousMap.coe_mk]; simp only [sub_zero, one_smul, zero_smul, add_zero, hseg0]
        exact (hedA _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).2
      · dsimp only [H₂, ContinuousMap.coe_mk]; rw [hseg0]
        exact (hedA _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).1
      · dsimp only [H₃, ContinuousMap.coe_mk]
        have hγ0 : γ_in ⟨0, left_mem_Icc.mpr zero_le_one⟩ = aA := by simp [γ_in, aA]
        rw [hγ0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [show (1 - max 0 (min 1 (3 * s.1 - 2))) • swarmW10StereoAt u_g aA +
            max 0 (min 1 (3 * s.1 - 2)) • swarmW10StereoAt u_g aA = swarmW10StereoAt u_g aA by module,
          swarmW10_stereoAt_right_inv u_g haA_ne]
        change dist (G.framing (aA, v)) (G.core pA) < δm₁
        simpa [G.extMap_eq aA v] using (hedA 1 (right_mem_Icc.mpr zero_le_one)).1
    · intro s; dsimp only [K, swarmW12Concat3Homotopy, ContinuousMap.coe_mk]
      split_ifs
      · dsimp only [H₁, ContinuousMap.coe_mk]; simp only [sub_self, zero_smul, zero_add, one_smul, hseg1]
        exact (hedB _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).2
      · dsimp only [H₂, ContinuousMap.coe_mk]; rw [hseg1]
        exact (hedB _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).1
      · dsimp only [H₃, ContinuousMap.coe_mk]
        have hγ1 : γ_in ⟨1, right_mem_Icc.mpr zero_le_one⟩ = aB := by simp [γ_in, aB]
        rw [hγ1]; simp only [sub_self, zero_smul, zero_add, one_smul]
        rw [show (1 - max 0 (min 1 (3 * s.1 - 2))) • swarmW10StereoAt u_g aB +
            max 0 (min 1 (3 * s.1 - 2)) • swarmW10StereoAt u_g aB = swarmW10StereoAt u_g aB by module,
          swarmW10_stereoAt_right_inv u_g haB_ne]
        change dist (G.framing (aB, v)) (G.core pB) < δm₂
        simpa [G.extMap_eq aB v] using (hedB 1 (right_mem_Icc.mpr zero_le_one)).1
  have hδpt_1 : δ_pt ≤ min (ρ_p / 4) (d_safe / 2) := min_le_left _ _
  have hδpt_r : δ_pt ≤ ρ_p / 4 := hδpt_1.trans (min_le_left _ _)
  obtain ⟨K_up, hKu0, hKu1, hKu_av, hKu_rng, hKu_l, hKu_r⟩ := mkSide G₁ u₀₁ u_g1 p₁ p₂ hp₁ hp₂ v₁ ψ₁
    f x₁ x₂ w₁ w₂
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (lt_of_lt_of_le hug₁ hδpt_1) (lt_of_lt_of_le ha₁ hδpt_r) (lt_of_lt_of_le ha₂ hδpt_r)
    hψ₁0 hG₁_av hgv₁
    (fun y w hy hw => hpush₁ y w hy (lt_of_le_of_lt hw (lt_of_lt_of_le hv₁ ((min_le_left _ _).trans (min_le_left _ _)))))
    (fun s hs => hep₁ _ v₁.1 s
      (lt_of_lt_of_le ha₁ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (lt_of_lt_of_le hv₁ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) hs)
    (fun s hs => hep₂ _ v₁.1 s
      (lt_of_lt_of_le ha₂ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      (lt_of_lt_of_le hv₁ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hs)
    hf_eq
  obtain ⟨K_dn, hKd0, hKd1, hKd_av, hKd_rng, hKd_l, hKd_r⟩ := mkSide G₂ u₀₂ u_g2 q₁ q₂ hq₁ hq₂ v₂ ψ₂
    g y₁ y₂ z₁ z₂
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    (lt_of_lt_of_le hug₂ hδpt_1) (lt_of_lt_of_le hb₁ hδpt_r) (lt_of_lt_of_le hb₂ hδpt_r)
    hψ₂0 hG₂_av hgv₂
    (fun y w hy hw => hpush₂ y w hy (lt_of_le_of_lt hw (lt_of_lt_of_le hv₂ ((min_le_left _ _).trans (min_le_right _ _)))))
    (fun s hs => heq₁ _ v₂.1 s
      (lt_of_lt_of_le hb₁ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (lt_of_lt_of_le hv₂ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hs)
    (fun s hs => heq₂ _ v₂.1 s
      (lt_of_lt_of_le hb₂ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (lt_of_lt_of_le hv₂ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hs)
    hg_eq
  -- Synchronize left/right endpoints in `chartAt Euc4 (G₁.core p₁)` and `chartAt Euc4 (G₁.core p₂)`!
  let c₁ : C(Set.Icc (0 : ℝ) 1, M) := ⟨fun s => K_up (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩),
    K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let c₂ : C(Set.Icc (0 : ℝ) 1, M) := ⟨fun s => K_up (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩),
    K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hKu00 : K_up (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = G₁.core p₁ := by
    rw [hKu0]; simp [swarmW10_stereoAt_right_inv u₀₁ hp₁]
  have hKu01 : K_up (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = G₁.core p₂ := by
    rw [hKu0]; simp [swarmW10_stereoAt_right_inv u₀₁ hp₂]
  have hKd00 : K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = G₁.core p₁ := by
    rw [hKd0, h₁]; simp [swarmW10_stereoAt_right_inv u₀₂ hq₁]
  have hKd01 : K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = G₁.core p₂ := by
    rw [hKd0, h₂]; simp [swarmW10_stereoAt_right_inv u₀₂ hq₂]
  have hKu10 : K_up (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x₁ := by
    rw [hKu1]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKu11 : K_up (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f x₂ := by
    rw [hKu1]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKd10 : K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x₁ := by
    rw [hKd1, hf₁]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  have hKd11 : K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f x₂ := by
    rw [hKd1, hf₂]; congr 1; exact Subtype.ext (by simp [closedD2Seg])
  obtain ⟨H_up, hHu0, hHu1, hHu_l, hHu_r, hHu_rng⟩ := swarmW09C_exists_sideHomotopy_movingEndpoints
    K_up c₁ c₂ rfl rfl rfl rfl (chartAt Euc4 (G₁.core p₁)) (chartAt Euc4 (G₁.core p₂))
    _ _ htgt₁ htgt₂ (fun s => hsrc₁ _ (hKu_l s)) (fun s => hsrc₁ _ (hKu_l s))
    (fun s => hsrc₂ _ (hKu_r s)) (fun s => hsrc₂ _ (hKu_r s))
  obtain ⟨H_dn, hHd0, hHd1, hHd_l, hHd_r, hHd_rng⟩ := swarmW09C_exists_sideHomotopy_movingEndpoints
    K_dn c₁ c₂ (hKu00.trans hKd00.symm) (hKu10.trans hKd10.symm)
    (hKu01.trans hKd01.symm) (hKu11.trans hKd11.symm)
    (chartAt Euc4 (G₁.core p₁)) (chartAt Euc4 (G₁.core p₂))
    _ _ htgt₁ htgt₂
    (fun s => hsrc₁ _ (by rw [h₁]; exact hKd_l s)) (fun s => hsrc₁ _ (hKu_l s))
    (fun s => hsrc₂ _ (by rw [h₂]; exact hKd_r s)) (fun s => hsrc₂ _ (hKu_r s))
  let A_hom : C(Set.Icc (0 : ℝ) 1 × BoundaryS1, M) :=
    swarmW09C_loopHomotopy_of_upper_lower H_up H_dn
      (fun s => (hHu_l s).trans (hHd_l s).symm)
      (fun s => (hHu_r s).trans (hHd_r s).symm)
  have hSeam : ∀ z : BoundaryS1, A_hom (⟨0, left_mem_Icc.mpr zero_le_one⟩, z) = D₀ (boundaryS1ToD2 z) := by
    intro z; rw [hD₀_bdy z]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) =
      (if (0 : ℝ) ≤ (z : Euc 2) 1 then _ else _)
    split_ifs
    · rw [hHu0, hKu0]
    · rw [hHd0, hKd0]
  obtain ⟨D₁, hD₁_bdy, hD₁_rng⟩ := swarmW10_paste_freeHomotopy_on_disc D₀ A_hom hSeam
  have hA_rng : Set.range A_hom ⊆
      Set.range G₁.framing ∪ Set.range G₂.framing ∪
      (chartAt Euc4 (G₁.core p₁)).symm '' Metric.ball (chartAt Euc4 (G₁.core p₁) (G₁.core p₁)) ρ₁ ∪
      (chartAt Euc4 (G₁.core p₂)).symm '' Metric.ball (chartAt Euc4 (G₁.core p₂) (G₁.core p₂)) ρ₂ := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) ∈ _
    split_ifs
    · rcases hHu_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (hKu_rng h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hHd_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Or.inl (Or.inl (Or.inr (hKd_rng h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  refine ⟨D₁, ?_, ?_, ?_⟩
  · intro z; rw [hD₁_bdy z]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) = _
    unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
    split_ifs
    · rw [hHu1, hKu1]
    · rw [hHd1, hKd1]
  · refine (hD₀_av.union_left ?_).mono_left hD₁_rng
    rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H_up _ else H_dn _) ∉ Obs
    split_ifs
    · rcases hHu_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Set.disjoint_left.mp hKu_av h
      · exact Set.disjoint_left.mp hav₁ h
      · exact Set.disjoint_left.mp hav₂ h
    · rcases hHd_rng ⟨_, rfl⟩ with (h | h) | h
      · exact Set.disjoint_left.mp hKd_av h
      · exact Set.disjoint_left.mp hav₁ h
      · exact Set.disjoint_left.mp hav₂ h
  · -- 3-link star union anchored at `Set.range D₀`!
    let petals : Fin 4 → Set M := ![
      Set.range G₁.framing, Set.range G₂.framing,
      (chartAt Euc4 (G₁.core p₁)).symm '' Metric.ball (chartAt Euc4 (G₁.core p₁) (G₁.core p₁)) ρ₁,
      (chartAt Euc4 (G₁.core p₂)).symm '' Metric.ball (chartAt Euc4 (G₁.core p₂) (G₁.core p₂)) ρ₂]
    let zP : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    let zM : BoundaryS1 := ⟨WithLp.toLp 2 ![-1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    have hm1_D : G₁.core p₁ ∈ Set.range D₀ := ⟨boundaryS1ToD2 zP, by
      rw [hD₀_bdy zP]; change (if (0 : ℝ) ≤ (0 : ℝ) then _ else _) = _
      simp [zP, swarmW10_stereoAt_right_inv u₀₁ hp₁]⟩
    have hm2_D : G₁.core p₂ ∈ Set.range D₀ := ⟨boundaryS1ToD2 zM, by
      rw [hD₀_bdy zM]; change (if (0 : ℝ) ≤ (0 : ℝ) then _ else _) = _
      simp [zM, swarmW10_stereoAt_right_inv u₀₁ hp₂]⟩
    have hstar : HasControlDiameter r η_fill (Set.range D₀ ∪ ⋃ j : Fin 4, petals j) :=
      hasControlDiameter_star_union hD₀_sm (fun j => by fin_cases j <;> assumption) (fun j => by
        fin_cases j
        · exact ⟨G₁.core p₁, hm1_D, G₁.range_core_subset ⟨p₁, rfl⟩⟩
        · exact ⟨G₁.core p₁, hm1_D, G₂.range_core_subset ⟨q₁, h₁.symm⟩⟩
        · exact ⟨G₁.core p₁, hm1_D, _, Metric.mem_ball_self hρ₁,
            (chartAt Euc4 (G₁.core p₁)).left_inv (mem_chart_source _ _)⟩
        · exact ⟨G₁.core p₂, hm2_D, _, Metric.mem_ball_self hρ₂,
            (chartAt Euc4 (G₁.core p₂)).left_inv (mem_chart_source _ _)⟩)
    refine hstar.mono (hD₁_rng.trans (Set.union_subset_union_right _ (hA_rng.trans ?_)))
    rintro y (((h | h) | h) | h)
    · exact mem_iUnion.mpr ⟨0, h⟩
    · exact mem_iUnion.mpr ⟨1, h⟩
    · exact mem_iUnion.mpr ⟨2, h⟩
    · exact mem_iUnion.mpr ⟨3, h⟩

end FineFillingUpgrade

end Poincare4DModern.Core
