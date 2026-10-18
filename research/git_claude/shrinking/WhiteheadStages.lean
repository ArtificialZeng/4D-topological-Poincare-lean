import WhiteheadTube
import LocalLevelRelUnclasp

/-!
# The standard Whitehead stages: explicit self-similar charts and their shrinking

The level chart `tubeChart` of the Whitehead tube (`WhiteheadTube.lean`) times the affine level map
`y ↦ cz + (y - cz)/256` is a chart `ι₀ : Ambient ⇀ Ambient` of a thin solid torus `ι₀ '' solidTorus 2 ⊆ localTube`
(the standard clasped child of the model torus, `LocalLevelUnclasp.lean`); composed with the shift of the second
strand it is `ιW`, with `ιW '' solidTorus 2 ⊆ relLocalTube` (`LocalLevelRelUnclasp.lean`).  The stage charts are the
iterates `stageChart (k + 1) = ιW ≫ stageChart k`, and the stages `wStage k = stageChart k '' solidTorus 2` form
the defining sequence of a Whitehead continuum in `Ambient = Real.Angle × ℝ × ℂ`.

Main results:
* `shrinksInside_rel_wStage`: the stages shrink inside each other relative to the plane `relPlane`
  (Freedman Lemma 8.1 for the standard Whitehead stages; hypotheses of `shrinksInside_rel_of_localLevelStages`
  all discharged);
* `shrinksInside_wStage₀`: the unshifted stages shrink (Addendum D / Step 1 for the standard stages;
  hypotheses of `shrinksInside_of_localLevelStages` discharged).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real Filter

/-! ### Level charts times level homeomorphisms -/

/-- The affine level map `y ↦ cz + (y - cz)/256`. -/
def levelAff : ℝ ≃ₜ ℝ where
  toFun y := cz + (y - cz) / 256
  invFun y := cz + 256 * (y - cz)
  left_inv y := by dsimp only; ring
  right_inv y := by dsimp only; ring
  continuous_toFun := continuous_const.add ((continuous_id.sub continuous_const).div_const _)
  continuous_invFun := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

theorem levelAff_apply (y : ℝ) : levelAff y = cz + (y - cz) / 256 := rfl

theorem continuous_levelProj' : Continuous fun p : Ambient => ((p.1, p.2.2) : Real.Angle × ℂ) :=
  continuous_fst.prodMk (continuous_snd.comp continuous_snd)

/-- A level chart times a homeomorphism of the level coordinate. -/
def levelProd (e : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ)) (h : ℝ ≃ₜ ℝ) :
    OpenPartialHomeomorph Ambient Ambient where
  toFun p := ((e (p.1, p.2.2)).1, (h p.2.1, (e (p.1, p.2.2)).2))
  invFun q := ((e.symm (q.1, q.2.2)).1, (h.symm q.2.1, (e.symm (q.1, q.2.2)).2))
  source := {p | (p.1, p.2.2) ∈ e.source}
  target := {q | (q.1, q.2.2) ∈ e.target}
  map_source' p hp := e.map_source hp
  map_target' q hq := e.map_target hq
  left_inv' p hp := by
    show ((e.symm (e (p.1, p.2.2))).1, (h.symm (h p.2.1), (e.symm (e (p.1, p.2.2))).2)) = p
    rw [e.left_inv hp, h.symm_apply_apply]
  right_inv' q hq := by
    show ((e (e.symm (q.1, q.2.2))).1, (h (h.symm q.2.1), (e (e.symm (q.1, q.2.2))).2)) = q
    rw [e.right_inv hq, h.apply_symm_apply]
  open_source := e.open_source.preimage continuous_levelProj'
  open_target := e.open_target.preimage continuous_levelProj'
  continuousOn_toFun := by
    have he : ContinuousOn (fun p : Ambient => e (p.1, p.2.2)) {p | (p.1, p.2.2) ∈ e.source} :=
      e.continuousOn.comp continuous_levelProj'.continuousOn (fun p hp => hp)
    exact (continuous_fst.comp_continuousOn he).prodMk
      ((h.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
        (continuous_snd.comp_continuousOn he))
  continuousOn_invFun := by
    have he : ContinuousOn (fun q : Ambient => e.symm (q.1, q.2.2)) {q | (q.1, q.2.2) ∈ e.target} :=
      e.continuousOn_symm.comp continuous_levelProj'.continuousOn (fun q hq => hq)
    exact (continuous_fst.comp_continuousOn he).prodMk
      ((h.symm.continuous.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
        (continuous_snd.comp_continuousOn he))

theorem levelProd_apply (e : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ)) (h : ℝ ≃ₜ ℝ)
    (p : Ambient) : levelProd e h p = ((e (p.1, p.2.2)).1, (h p.2.1, (e (p.1, p.2.2)).2)) := rfl

theorem levelProd_source (e : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ)) (h : ℝ ≃ₜ ℝ) :
    (levelProd e h).source = {p | (p.1, p.2.2) ∈ e.source} := rfl

/-! ### The Whitehead child chart -/

/-- The unshifted child chart. -/
def ι₀ : OpenPartialHomeomorph Ambient Ambient := levelProd tubeChart levelAff

/-- The child chart with the second strand shifted (relative configuration). -/
def ιW : OpenPartialHomeomorph Ambient Ambient := ι₀.trans shiftMap.toOpenPartialHomeomorph

theorem ιW_apply (p : Ambient) : ιW p = shiftMap (ι₀ p) := rfl

theorem norm_snd_snd_le {p : Ambient} : ‖p.2.2‖ ≤ ‖p.2‖ := _root_.norm_snd_le p.2
theorem abs_snd_fst_le {p : Ambient} : |p.2.1| ≤ ‖p.2‖ := by
  have := _root_.norm_fst_le p.2; rwa [Real.norm_eq_abs] at this

theorem solidTorus_subset_ι₀_source : solidTorus 2 ⊆ ι₀.source := by
  intro p hp
  have hp' : ‖p.2‖ ≤ 2 := hp
  show (p.1, p.2.2) ∈ tubeChart.source
  exact mem_tubeChart_source (show ‖p.2.2‖ < wtR by unfold wtR; linarith [norm_snd_snd_le (p := p)])

theorem solidTorus_subset_ιW_source : solidTorus 2 ⊆ ιW.source := by
  intro p hp
  rw [ιW, OpenPartialHomeomorph.trans_source]
  exact ⟨solidTorus_subset_ι₀_source hp, by simp⟩

theorem ι₀_mem_localTube {p : Ambient} (hp : p ∈ solidTorus 2) : ι₀ p ∈ localTube := by
  have hp' : ‖p.2‖ ≤ 2 := hp
  have h1 := abs_le.1 ((abs_snd_fst_le (p := p)).trans hp')
  refine ⟨?_, ?_, ?_⟩
  · show tubeChart (p.1, p.2.2) ∈ levelTube (1 / 64)
    exact tubeChart_mem_levelTube ((norm_snd_snd_le (p := p)).trans hp')
  · show -(1 / 32) ≤ levelAff p.2.1
    rw [levelAff_apply]; unfold cz; linarith [h1.1]
  · show levelAff p.2.1 ≤ 0
    rw [levelAff_apply]; unfold cz; linarith [h1.2]

theorem ιW_mem_relLocalTube {p : Ambient} (hp : p ∈ solidTorus 2) : ιW p ∈ relLocalTube :=
  ⟨ι₀ p, ι₀_mem_localTube hp, rfl⟩

theorem localTube_subset_solidTorus : localTube ⊆ solidTorus 1 := by
  intro p hp
  have hw := norm_snd_le_of_mem_levelTube hp.1
  show ‖p.2‖ ≤ 1
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  refine ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, ?_⟩
  have : ‖(levelProj p).2‖ = ‖p.2.2‖ := rfl
  linarith

theorem relLocalTube_subset_solidTorus : relLocalTube ⊆ solidTorus 2 := by
  rintro q ⟨p, hp, rfl⟩
  rw [shiftMap_apply_of_mem hp]
  have hw := norm_snd_le_of_mem_levelTube hp.1
  have hb0 := shiftB_nonneg (p.1, p.2.2)
  have hb1 := shiftB_le_one (p.1, p.2.2)
  show ‖((p.2.1 + 1 / 16 * shiftB (p.1, p.2.2), p.2.2) : ℝ × ℂ)‖ ≤ 2
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
  refine ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, ?_⟩
  have : ‖(levelProj p).2‖ = ‖p.2.2‖ := rfl
  linarith

theorem ιW_mem_solidTorus {p : Ambient} (hp : p ∈ solidTorus 2) : ιW p ∈ solidTorus 2 :=
  relLocalTube_subset_solidTorus (ιW_mem_relLocalTube hp)

theorem ι₀_mem_solidTorus {p : Ambient} (hp : p ∈ solidTorus 2) : ι₀ p ∈ solidTorus 1 :=
  localTube_subset_solidTorus (ι₀_mem_localTube hp)

/-! ### The plane -/

theorem norm_two_lq_add_le {w : ℂ} (h : ‖w - lq‖ ≤ 1 / 64) : 1 / 16 ≤ ‖w + lq‖ := by
  have h2 : ‖w + lq‖ = ‖(2 * lq) + (w - lq)‖ := by ring_nf
  have hlq : ‖(2 : ℂ) * lq‖ = 1 / 2 := by rw [norm_mul, norm_lq]; norm_num
  have := norm_sub_norm_le ((2 : ℂ) * lq) (-(w - lq))
  rw [sub_neg_eq_add, norm_neg] at this
  rw [h2]
  linarith

theorem ι₀_apply_of_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) :
    ι₀ p = (locθ₀, (cz, lq + (wtr : ℂ) * p.2.2)) := by
  have h1 : p.1 = locθ₀ := hp.1
  have h2 : p.2.1 = cz := hp.2
  show ((tubeChart (p.1, p.2.2)).1, (levelAff p.2.1, (tubeChart (p.1, p.2.2)).2)) = _
  rw [h1, h2, tubeChart_locθ₀, levelAff_apply, sub_self, zero_div, add_zero]

theorem ιW_apply_of_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) (hp2 : p ∈ solidTorus 2) :
    ιW p = (locθ₀, (cz, lq + (wtr : ℂ) * p.2.2)) := by
  have hloc := ι₀_mem_localTube hp2
  rw [ιW_apply, shiftMap_apply_of_mem hloc, ι₀_apply_of_mem_relPlane hp]
  have hw : ‖(wtr : ℂ) * p.2.2‖ ≤ 1 / 64 := by
    have hp' : ‖p.2‖ ≤ 2 := hp2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr])]
    unfold wtr; linarith [norm_snd_snd_le (p := p)]
  have hb : shiftB (locθ₀, lq + (wtr : ℂ) * p.2.2) = 0 :=
    shiftB_eq_zero_of_far (norm_two_lq_add_le (by rw [add_sub_cancel_left]; exact hw))
  simp only [hb, mul_zero, add_zero]

theorem ιW_mem_relPlane {p : Ambient} (hp : p ∈ relPlane) (hp2 : p ∈ solidTorus 2) : ιW p ∈ relPlane := by
  rw [ιW_apply_of_mem_relPlane hp hp2]
  exact ⟨rfl, rfl⟩

theorem mem_relPlane_of_ιW {p : Ambient} (hp2 : p ∈ solidTorus 2) (h : ιW p ∈ relPlane) : p ∈ relPlane := by
  have hloc := ι₀_mem_localTube hp2
  have hlq := norm_sub_lq_le_of_mem_relLocalTube_of_mem_relPlane (ιW_mem_relLocalTube hp2) h
  rw [ιW_apply, shiftMap_apply_of_mem hloc] at h hlq
  obtain ⟨h1, h2⟩ := h
  have hθ : (tubeChart (p.1, p.2.2)).1 = locθ₀ := h1
  have hw : ‖(tubeChart (p.1, p.2.2)).2 - lq‖ ≤ 1 / 64 := hlq
  have hb : shiftB ((ι₀ p).1, (ι₀ p).2.2) = 0 := shiftB_eq_zero_of_far (norm_two_lq_add_le hw)
  have h2' : levelAff p.2.1 + 1 / 16 * shiftB ((ι₀ p).1, (ι₀ p).2.2) = cz := h2
  rw [hb, mul_zero, add_zero, levelAff_apply] at h2'
  refine ⟨fst_eq_locθ₀_of_tubeChart (solidTorus_subset_ι₀_source hp2) hθ hw, ?_⟩
  show p.2.1 = cz
  linarith

/-! ### The stage charts -/

/-- **The stage charts** `stageChart (k + 1) = ιW ≫ stageChart k`. -/
def stageChart : ℕ → OpenPartialHomeomorph Ambient Ambient
  | 0 => OpenPartialHomeomorph.refl Ambient
  | k + 1 => ιW.trans (stageChart k)

theorem stageChart_succ_apply (k : ℕ) (p : Ambient) : stageChart (k + 1) p = stageChart k (ιW p) := rfl

theorem solidTorus_subset_stageChart_source : ∀ k, solidTorus 2 ⊆ (stageChart k).source
  | 0 => fun _ _ => mem_univ _
  | k + 1 => fun p hp => by
      show p ∈ (ιW.trans (stageChart k)).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨solidTorus_subset_ιW_source hp, solidTorus_subset_stageChart_source k (ιW_mem_solidTorus hp)⟩

/-- **The standard Whitehead stages.** -/
def wStage (k : ℕ) : Set Ambient := stageChart k '' solidTorus 2

theorem wStage_succ (k : ℕ) : wStage (k + 1) = stageChart k '' (ιW '' solidTorus 2) := by
  unfold wStage
  rw [← image_comp]
  rfl

theorem wStage_succ_subset (k : ℕ) : wStage (k + 1) ⊆ wStage k := by
  rw [wStage_succ]
  exact image_mono (fun _ ⟨p, hp, hq⟩ => hq ▸ ιW_mem_solidTorus hp)

theorem wStage_succ_subset_relLocalTube (k : ℕ) : wStage (k + 1) ⊆ stageChart k '' relLocalTube := by
  rw [wStage_succ]
  exact image_mono (fun _ ⟨p, hp, hq⟩ => hq ▸ ιW_mem_relLocalTube hp)

theorem relPlane_inter_wStage (k : ℕ) :
    relPlane ∩ stageChart k '' solidTorus 2 ⊆ stageChart k '' (relPlane ∩ solidTorus 2) := by
  induction k with
  | zero =>
    rintro x ⟨hx, p, hp, rfl⟩
    exact ⟨p, ⟨hx, hp⟩, rfl⟩
  | succ k ih =>
    rintro x ⟨hx, p, hp, rfl⟩
    rw [stageChart_succ_apply] at hx ⊢
    obtain ⟨q, ⟨hqP, hq2⟩, hqe⟩ := ih ⟨hx, ιW p, ιW_mem_solidTorus hp, rfl⟩
    have hinj : q = ιW p :=
      (stageChart k).injOn (solidTorus_subset_stageChart_source k hq2)
        (solidTorus_subset_stageChart_source k (ιW_mem_solidTorus hp)) hqe
    exact ⟨p, ⟨mem_relPlane_of_ιW hp (hinj ▸ hqP), hp⟩, rfl⟩

/-! ### The plane disk contracts -/

theorem mem_solidTorus_of_mem_Dz {q : Ambient} (hq : q ∈ Dz) : q ∈ solidTorus 2 := by
  obtain ⟨⟨-, h2⟩, h3⟩ := hq
  show ‖q.2‖ ≤ 2
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, h2]
  refine ⟨by unfold cz; norm_num, ?_⟩
  have := norm_le_norm_add_norm_sub' q.2.2 lq
  rw [norm_lq] at this
  linarith

theorem ιW_mem_Dz {q : Ambient} (hq : q ∈ Dz) : ιW q ∈ Dz := by
  rw [ιW_apply_of_mem_relPlane hq.1 (mem_solidTorus_of_mem_Dz hq)]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  show ‖lq + (wtr : ℂ) * q.2.2 - lq‖ ≤ 1 / 64
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr])]
  have h3 := hq.2
  have := norm_le_norm_add_norm_sub' q.2.2 lq
  rw [norm_lq] at this
  unfold wtr; linarith

theorem dist_eq_of_mem_relPlane {q q' : Ambient} (hq : q ∈ relPlane) (hq' : q' ∈ relPlane) :
    dist q q' = ‖q.2.2 - q'.2.2‖ := by
  rw [Prod.dist_eq, Prod.dist_eq, hq.1, hq'.1, hq.2, hq'.2, dist_self, dist_self, dist_eq_norm,
    max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]

theorem dist_ιW_of_mem_Dz {q q' : Ambient} (hq : q ∈ Dz) (hq' : q' ∈ Dz) :
    dist (ιW q) (ιW q') = wtr * dist q q' := by
  rw [dist_eq_of_mem_relPlane (ιW_mem_Dz hq).1 (ιW_mem_Dz hq').1, dist_eq_of_mem_relPlane hq.1 hq'.1,
    ιW_apply_of_mem_relPlane hq.1 (mem_solidTorus_of_mem_Dz hq),
    ιW_apply_of_mem_relPlane hq'.1 (mem_solidTorus_of_mem_Dz hq')]
  show ‖lq + (wtr : ℂ) * q.2.2 - (lq + (wtr : ℂ) * q'.2.2)‖ = wtr * ‖q.2.2 - q'.2.2‖
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num [wtr])]

theorem stageChart_Dz (k : ℕ) : ∀ q ∈ Dz, ∀ q' ∈ Dz,
    stageChart k q ∈ Dz ∧ dist (stageChart k q) (stageChart k q') ≤ wtr ^ k * dist q q' := by
  induction k with
  | zero =>
    intro q hq q' _
    refine ⟨hq, ?_⟩
    show dist q q' ≤ wtr ^ 0 * dist q q'
    rw [pow_zero, one_mul]
  | succ k ih =>
    intro q hq q' hq'
    rw [stageChart_succ_apply, stageChart_succ_apply]
    obtain ⟨h1, h2⟩ := ih (ιW q) (ιW_mem_Dz hq) (ιW q') (ιW_mem_Dz hq')
    refine ⟨h1, h2.trans ?_⟩
    rw [dist_ιW_of_mem_Dz hq hq', pow_succ, mul_assoc]

theorem dist_le_of_mem_Dz {q q' : Ambient} (hq : q ∈ Dz) (hq' : q' ∈ Dz) : dist q q' ≤ 1 / 32 := by
  rw [dist_eq_of_mem_relPlane hq.1 hq'.1]
  have := norm_sub_le_norm_sub_add_norm_sub q.2.2 lq q'.2.2
  rw [norm_sub_rev lq] at this
  linarith [hq.2, hq'.2]

/-! ### Shrinking of the standard Whitehead stages -/

/-- **Freedman Lemma 8.1 for the standard Whitehead stages.** The stages `wStage k` shrink inside each other
by homeomorphisms fixing the plane `relPlane`. -/
theorem shrinksInside_rel_wStage : ShrinksInside wStage relPlane := by
  refine shrinksInside_rel_of_localLevelStages (T := wStage) (A := relPlane) wStage_succ_subset
    (n := fun _ => 1) (fun k _ => stageChart k) (fun k _ => solidTorus_subset_stageChart_source k)
    (fun k _ => subset_rfl) (fun k m m' hmm' => absurd (Subsingleton.elim m m') hmm')
    (fun k _ => relPlane_inter_wStage k) ?_ ?_
  · intro k x hx
    exact ⟨0, (connectedComponentIn_subset _ _).trans (wStage_succ_subset_relLocalTube k)⟩
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 32 * ε by positivity) (show wtr < 1 by norm_num [wtr])
    refine ⟨K, fun k hk _ q hq q' hq' => ?_⟩
    have h1 := (stageChart_Dz k q hq q' hq').2
    have h2 := dist_le_of_mem_Dz hq hq'
    have hpow : wtr ^ k ≤ wtr ^ K := pow_le_pow_of_le_one (by norm_num [wtr]) (by norm_num [wtr]) hk
    have hw0 : 0 ≤ wtr ^ k := pow_nonneg (by norm_num [wtr]) k
    calc dist (stageChart k q) (stageChart k q') ≤ wtr ^ k * dist q q' := h1
      _ ≤ wtr ^ K * (1 / 32) := mul_le_mul hpow h2 dist_nonneg (pow_nonneg (by norm_num [wtr]) K)
      _ < 32 * ε * (1 / 32) := by gcongr
      _ = ε := by ring

/-- The unshifted stage charts `stageChart₀ (k + 1) = ι₀ ≫ stageChart₀ k`. -/
def stageChart₀ : ℕ → OpenPartialHomeomorph Ambient Ambient
  | 0 => OpenPartialHomeomorph.refl Ambient
  | k + 1 => ι₀.trans (stageChart₀ k)

theorem solidTorus_one_subset_two : solidTorus 1 ⊆ solidTorus 2 := fun p hp => by
  have hp' : ‖p.2‖ ≤ 1 := hp
  show ‖p.2‖ ≤ 2
  linarith

theorem solidTorus_subset_stageChart₀_source : ∀ k, solidTorus 1 ⊆ (stageChart₀ k).source
  | 0 => fun _ _ => mem_univ _
  | k + 1 => fun p hp => by
      show p ∈ (ι₀.trans (stageChart₀ k)).source
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨solidTorus_subset_ι₀_source (solidTorus_one_subset_two hp),
        solidTorus_subset_stageChart₀_source k (ι₀_mem_solidTorus (solidTorus_one_subset_two hp))⟩

/-- **The unshifted standard Whitehead stages.** -/
def wStage₀ (k : ℕ) : Set Ambient := stageChart₀ k '' solidTorus 1

theorem wStage₀_succ_subset_localTube (k : ℕ) : wStage₀ (k + 1) ⊆ stageChart₀ k '' localTube := by
  unfold wStage₀
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨ι₀ p, ι₀_mem_localTube (solidTorus_one_subset_two hp), rfl⟩

theorem wStage₀_succ_subset (k : ℕ) : wStage₀ (k + 1) ⊆ wStage₀ k := by
  unfold wStage₀
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨ι₀ p, ι₀_mem_solidTorus (solidTorus_one_subset_two hp), rfl⟩

/-- **Addendum D (Step 1) for the standard Whitehead stages.** -/
theorem shrinksInside_wStage₀ : ShrinksInside wStage₀ ∅ :=
  shrinksInside_of_localLevelStages fun i =>
    ⟨1, fun _ => stageChart₀ i, fun _ => solidTorus_subset_stageChart₀_source i, fun _ => subset_rfl,
      fun m m' hmm' => absurd (Subsingleton.elim m m') hmm',
      fun _ _ => ⟨0, (connectedComponentIn_subset _ _).trans (wStage₀_succ_subset_localTube i)⟩⟩

end Poincare4D.BingShrinking.Whitehead
