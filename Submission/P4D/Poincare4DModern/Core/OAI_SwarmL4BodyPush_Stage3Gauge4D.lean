import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedActualChart4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_PushDownAndKinks4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Single-Index Body-Push Engine — Module 1: Stage-3 Parent Normal-Gauge Twisting (`OAI_SwarmL4BodyPush_Stage3Gauge4D`)

Constructs genuine open-neighborhood Stage-3 parent normal-gauge diffeomorphisms `Ψ : W_tw ≃ W_tw`
on any re-rooted 3-level chart `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`, wrapping
`l4Disk_parentGauge_twist_stage3_chart` (`swarm_level4_secondGauge_cancels_all_frames` +
`swarmNormalGauge`) to produce a twisted `T_tw : SwarmActualRerootedThreeLevel_ST N₀ N_sep k` with:
- IDENTICAL model tower `T_tw.tower = T.tower` (preserving `Admissible`, `HasLevels`, all `.second`
  `HasNullFrameLoop`s in `ℂ²`, and any model outlet disks `D_o`!),
- IDENTICAL root collar guard `T_tw.L = T.L`, IDENTICAL fixed collar `T_tw.collar = T.collar`,
- IDENTICAL Stage-1, Stage-2, and Stage-3 `.first`-cap manifold germs,
- POINTWISE IDENTICAL image `T_tw.Φ z = T.Φ z` on ALL of `T.tower.support ∪ T.L`,
- Shifted open domain `T_tw.W ⊆ T.W` with `T_tw.Φ '' T_tw.W ⊆ T.Φ '' T.W ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ`,
- Arbitrary prescribed Stage-3 `.second` normal-gauge twists (both odd and even winding numbers —
  requiring ZERO spin hypothesis on `M`!).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Localized Smooth Circle Powers & Stage-3 Handle Gauges -/

section LocalizedCircleGauge

/-- Explicit smooth localized circle map of exact integer degree `m : ℤ` supported strictly
inside `quarterTurnArc = circleParam '' Ioo (1/8) (3/8)`. -/
def l4BodyPush_localizedCirclePow (m : ℤ) (u : unitCircle) : unitCircle :=
  circleParam ((m : ℝ) * Real.smoothTransition ((argumentLift 0 u - (3 / 16 : ℝ)) / (1 / 8 : ℝ)))

lemma l4BodyPush_localizedCirclePow_eq_one_of_le {m : ℤ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 3 / 16) :
    l4BodyPush_localizedCirclePow m (circleParam s) = 1 := by
  unfold l4BodyPush_localizedCirclePow
  rw [argumentLift_circleParam ⟨hs0, by linarith⟩]
  have hle : (s - (3 / 16 : ℝ)) / (1 / 8 : ℝ) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, circleParam_zero]

lemma l4BodyPush_localizedCirclePow_eq_one_of_ge {m : ℤ} {s : ℝ}
    (hs : 5 / 16 ≤ s) (hs1 : s < 1) :
    l4BodyPush_localizedCirclePow m (circleParam s) = 1 := by
  unfold l4BodyPush_localizedCirclePow
  rw [argumentLift_circleParam ⟨by linarith, by linarith⟩]
  have hge : 1 ≤ (s - (3 / 16 : ℝ)) / (1 / 8 : ℝ) := by linarith
  rw [Real.smoothTransition.one_of_one_le hge, mul_one, circleParam_int]

lemma l4BodyPush_localizedCirclePow_neg (m : ℤ) (u : unitCircle) :
    l4BodyPush_localizedCirclePow (-m) u = (l4BodyPush_localizedCirclePow m u)⁻¹ := by
  unfold l4BodyPush_localizedCirclePow
  push_cast
  rw [neg_mul, circleParam_neg]

/-- `l4BodyPush_localizedCirclePow m` equals `1` on an open neighborhood of `quarterTurnArcᶜ`. -/
lemma l4BodyPush_localizedCirclePow_eq_one_near_compl (m : ℤ) :
    l4BodyPush_localizedCirclePow m =ᶠ[𝓝ˢ quarterTurnArcᶜ] (fun _ => (1 : unitCircle)) := by
  let U : Set unitCircle := (circleParam '' Icc (3 / 16 : ℝ) (5 / 16 : ℝ))ᶜ
  have hK_cpt : IsCompact (circleParam '' Icc (3 / 16 : ℝ) (5 / 16 : ℝ)) :=
    isCompact_Icc.image (continuous_iff_continuousAt.mpr fun t => (smoothAt_circleParam t).continuousAt)
  have hU_open : IsOpen U := hK_cpt.isClosed.isOpen_compl
  have hcompl_sub : quarterTurnArcᶜ ⊆ U := by
    intro u hu hmem
    apply hu
    rcases hmem with ⟨s, hs, rfl⟩
    exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  refine Filter.eventually_of_mem (hU_open.mem_nhdsSet.mpr hcompl_sub) fun u hu => ?_
  obtain ⟨s, hs, rfl⟩ := circleParam_Ico (0 : ℝ) u
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s < 1 := by linarith [hs.2]
  by_cases h1 : s ≤ 3 / 16
  · exact l4BodyPush_localizedCirclePow_eq_one_of_le hs0 h1
  · by_cases h2 : 5 / 16 ≤ s
    · exact l4BodyPush_localizedCirclePow_eq_one_of_ge h2 hs1
    · exfalso; exact hu ⟨s, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩

/-- `l4BodyPush_localizedCirclePow m` is smooth at every point of `unitCircle`. -/
lemma l4BodyPush_localizedCirclePow_smoothAt (m : ℤ) (u : unitCircle) :
    SmoothAt (l4BodyPush_localizedCirclePow m) u := by
  by_cases hu : u = circleParam 0
  · subst hu
    have hnot : circleParam 0 ∈ quarterTurnArcᶜ := by
      rw [circleParam_zero]; exact one_not_mem_quarterTurnArc
    have hev : l4BodyPush_localizedCirclePow m =ᶠ[𝓝 (circleParam 0)] (fun _ => (1 : unitCircle)) :=
      (l4BodyPush_localizedCirclePow_eq_one_near_compl m).filter_mono (nhds_le_nhdsSet hnot)
    exact (SmoothAt.const _ (1 : unitCircle)).congrOfEqOnNhd hev
  · have harg : SmoothAt (argumentLift 0) u := smoothAt_argumentLift hu
    have hlin : SmoothAt (fun x : ℝ => (x - (3 / 16 : ℝ)) / (1 / 8 : ℝ)) (argumentLift 0 u) :=
      SmoothAt.of_contDiff ((contDiff_id.sub contDiff_const).div_const _)
    have hst : SmoothAt Real.smoothTransition ((argumentLift 0 u - (3 / 16 : ℝ)) / (1 / 8 : ℝ)) :=
      SmoothAt.of_contDiff Real.smoothTransition.contDiff
    have hmul : SmoothAt (fun y : ℝ => (m : ℝ) * y)
        (Real.smoothTransition ((argumentLift 0 u - (3 / 16 : ℝ)) / (1 / 8 : ℝ))) :=
      SmoothAt.of_contDiff (contDiff_const.mul contDiff_id)
    exact (((harg.thenComp hlin).thenComp hst).thenComp hmul).thenComp (smoothAt_circleParam _)

/-- `l4BodyPush_localizedCirclePow m` is homotopic to `OAIBridge.circlePow m` on `unitCircle`. -/
lemma l4BodyPush_localizedCirclePow_homotopic (m : ℤ) :
    HomotopicOn (l4BodyPush_localizedCirclePow m) (OAIBridge.circlePow m) univ univ := by
  let β : ℝ → ℝ := fun s => Real.smoothTransition ((s - (3 / 16 : ℝ)) / (1 / 8 : ℝ))
  let H : ℝ × unitCircle → unitCircle := fun p =>
    circleParam ((m : ℝ) * ((1 - p.1) * β (argumentLift 0 p.2) + p.1 * argumentLift 0 p.2))
  have hβ_cont : Continuous β :=
    Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
  have hH_val (t s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
      H (t, circleParam s) = circleParam ((m : ℝ) * ((1 - t) * β s + t * s)) := by
    dsimp only [H]
    rw [argumentLift_circleParam ⟨hs0, by linarith⟩]
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, u₀⟩
    by_cases hu : u₀ = circleParam 0
    · subst hu
      -- Use a neighborhood `circleParam '' Ioo (-1/16) (1/16)` where `β` is constant `0`/`1`:
      let V : Set unitCircle := circleParam '' Ioo (-(1 / 16 : ℝ)) (1 / 16 : ℝ)
      have hV_open : IsOpen V := by
        refine isOpen_iff_mem_nhds.mpr ?_
        rintro _ ⟨s, hs, rfl⟩
        exact (localDiffeoAt_circleParam s).image_mem_nhds (isOpen_Ioo.mem_nhds hs)
      have h0_V : circleParam 0 ∈ V := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hH_loc : ∀ p : ℝ × unitCircle, p.2 ∈ V →
          H p = circleParam ((m : ℝ) * (p.1 * argumentLift (-(1 / 2 : ℝ)) p.2)) := by
        rintro ⟨t, u⟩ ⟨s, ⟨hs_lo, hs_hi⟩, rfl⟩
        have ha_half : argumentLift (-(1 / 2 : ℝ)) (circleParam s) = s :=
          argumentLift_circleParam ⟨by linarith, by linarith⟩
        rw [ha_half]
        by_cases hs0 : 0 ≤ s
        · rw [hH_val t s hs0 (by linarith)]
          have hβ0 : β s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [hβ0, mul_zero, zero_add]
        · push Not at hs0
          have hs1_eq : circleParam s = circleParam (1 + s) := by
            rw [circleParam_add, circleParam_one, one_mul]
          rw [hs1_eq, hH_val t (1 + s) (by linarith) (by linarith)]
          have hβ1 : β (1 + s) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
          rw [hβ1, mul_one]
          have hshift : (m : ℝ) * ((1 - t) + t * (1 + s)) = (m : ℝ) + (m : ℝ) * (t * s) := by ring
          rw [hshift, circleParam_add, circleParam_int, one_mul]
      have hne_half : circleParam 0 ≠ circleParam (-(1 / 2 : ℝ)) := by
        intro h
        have h0 := (circleParam_eq_of_close (show |(0 : ℝ) - (-(1 / 2 : ℝ))| < 1 by norm_num)).mp h
        norm_num at h0
      have harg_half : ContinuousAt (argumentLift (-(1 / 2 : ℝ))) (circleParam 0) :=
        (smoothAt_argumentLift hne_half).continuousAt
      have harg_snd : ContinuousAt (fun p : ℝ × unitCircle => argumentLift (-(1 / 2 : ℝ)) p.2)
          (t₀, circleParam 0) :=
        ContinuousAt.comp
          (show ContinuousAt (argumentLift (-(1 / 2 : ℝ))) (Prod.snd (t₀, circleParam 0)) from harg_half)
          continuousAt_snd
      have hloc_cont : ContinuousAt
          (fun p : ℝ × unitCircle => circleParam ((m : ℝ) * (p.1 * argumentLift (-(1 / 2 : ℝ)) p.2)))
          (t₀, circleParam 0) :=
        (smoothAt_circleParam _).continuousAt.comp
          (continuousAt_const.mul (continuousAt_fst.mul harg_snd))
      exact hloc_cont.congr
        (Filter.eventually_of_mem ((isOpen_univ.prod hV_open).mem_nhds ⟨trivial, h0_V⟩)
          fun p hp => (hH_loc p hp.2).symm)
    · have harg : ContinuousAt (argumentLift 0) u₀ := (smoothAt_argumentLift hu).continuousAt
      have harg_p : ContinuousAt (fun p : ℝ × unitCircle => argumentLift 0 p.2) (t₀, u₀) :=
        show ContinuousAt (argumentLift 0 ∘ Prod.snd) (t₀, u₀) from harg.comp continuousAt_snd
      have hβ_p : ContinuousAt (fun p : ℝ × unitCircle => β (argumentLift 0 p.2)) (t₀, u₀) :=
        hβ_cont.continuousAt.comp harg_p
      have hlin_p : ContinuousAt
          (fun p : ℝ × unitCircle => (m : ℝ) * ((1 - p.1) * β (argumentLift 0 p.2) + p.1 * argumentLift 0 p.2))
          (t₀, u₀) :=
        continuousAt_const.mul
          (((continuousAt_const.sub continuousAt_fst).mul hβ_p).add (continuousAt_fst.mul harg_p))
      exact (smoothAt_circleParam _).continuousAt.comp hlin_p
  refine ⟨H, ⟨hH_cont.continuousOn, fun _ _ => mem_univ _, ?_, ?_, fun _ _ _ _ h => h.elim⟩⟩
  · intro u _
    change circleParam ((m : ℝ) * ((1 - 0) * β (argumentLift 0 u) + 0 * argumentLift 0 u)) =
      l4BodyPush_localizedCirclePow m u
    simp [β, l4BodyPush_localizedCirclePow]
  · intro u _
    change circleParam ((m : ℝ) * ((1 - 1) * β (argumentLift 0 u) + 1 * argumentLift 0 u)) =
      OAIBridge.circlePow m u
    simp only [sub_self, zero_mul, one_mul, zero_add]
    obtain ⟨s, hs, rfl⟩ := circleParam_Ico (0 : ℝ) u
    rw [argumentLift_circleParam hs]
    apply Subtype.ext
    rw [OAIBridge.circlePow_val]
    change ((Real.fourierChar ((m : ℝ) * s) : Circle) : ℂ) = ((Real.fourierChar s : Circle) : ℂ) ^ m
    rw [← zsmul_eq_mul, Real.fourierChar.map_zsmul_eq_zpow]
    simp

/-- Simultaneous localized smooth Stage-3 handle gauge `h : C.ambientSurface → unitCircle`
realizing ANY integer twist vector `m : ScaledDisk → ℤ` on all `.second` generators of `C`
simultaneously, while agreeing with `1` near `C.sphereChartSource` and every `.first` generator! -/
theorem l4BodyPush_stage3_handleGauge
    (C : HandleSites) (m : ScaledDisk → ℤ) :
    ∃ h : C.ambientSurface → unitCircle,
      (∀ v, SmoothAt h v) ∧
      (∀ p ∈ C.sites, h ∘ C.generatingCircle p .second = l4BodyPush_localizedCirclePow (m p)) ∧
      (∀ v ∈ C.sphereChartSource, h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _ => 1)) ∧
      (∀ p ∈ C.sites, ∀ x, h =ᶠ[𝓝 (C.generatingCircle p .first x)] (fun _ => 1)) := by
  classical
  have aux (s : Finset ScaledDisk) (hs : ∀ p ∈ s, p ∈ C.sites) :
      ∃ h : C.ambientSurface → unitCircle,
        (∀ v, SmoothAt h v) ∧
        (∀ p ∈ s, h ∘ C.generatingCircle p .second = l4BodyPush_localizedCirclePow (m p)) ∧
        (∀ v ∈ C.sphereChartSource, h =ᶠ[𝓝 (C.sphereInclusion v)] (fun _ => 1)) ∧
        (∀ p ∈ C.sites, ∀ a : TorusFactor, (p ∉ s ∨ a ≠ .second) →
          ∀ x, h =ᶠ[𝓝 (C.generatingCircle p a x)] (fun _ => 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1, fun v => SmoothAt.const _ _, by simp,
        fun _ _ => Filter.EventuallyEq.rfl, fun _ _ _ _ _ => Filter.EventuallyEq.rfl⟩
    | insert p s hps ih =>
      have hp := hs p (Finset.mem_insert_self _ _)
      obtain ⟨g, hg, hgen, hbase, hother⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      obtain ⟨f, hf, hfeq, hfb, hfo⟩ :=
        C.extend_circle_map_from_generator hp TorusFactor.second
          (l4BodyPush_localizedCirclePow_smoothAt (m p))
          (l4BodyPush_localizedCirclePow_eq_one_near_compl (m p))
      refine ⟨fun v => f v * g v, fun v => (hf v).circle_mul (hg v), ?_, ?_, ?_⟩
      · intro q hq
        funext x
        rcases Finset.mem_insert.mp hq with hqp | hqs
        · rw [hqp]
          have hgx : g (C.generatingCircle p .second x) = 1 :=
            (hother p hp .second (Or.inl hps) x).eq_of_nhds
          change f (C.generatingCircle p .second x) * g (C.generatingCircle p .second x) = _
          rw [hgx, mul_one]
          exact congrFun hfeq x
        · have hqC := hs q (Finset.mem_insert_of_mem hqs)
          have hpq : p ≠ q := fun he => hps (he ▸ hqs)
          have hfx : f (C.generatingCircle q .second x) = 1 :=
            (hfo q hqC .second (Or.inl hpq) x).eq_of_nhds
          change f (C.generatingCircle q .second x) * g (C.generatingCircle q .second x) = _
          rw [hfx, one_mul]
          exact congrFun (hgen q hqs) x
      · intro v hv
        filter_upwards [hfb v hv, hbase v hv] with z hz1 hz2
        change f z = 1 at hz1
        change g z = 1 at hz2
        rw [hz1, hz2, one_mul]
      · intro q hq a hqa x
        have hfq : p ≠ q ∨ TorusFactor.second ≠ a := by
          rcases hqa with hqnot | ha
          · exact Or.inl (fun he => hqnot (he ▸ Finset.mem_insert_self _ _))
          · exact Or.inr ha.symm
        have hgq : q ∉ s ∨ a ≠ .second := by
          rcases hqa with hqnot | ha
          · exact Or.inl (fun he => hqnot (Finset.mem_insert_of_mem he))
          · exact Or.inr ha
        filter_upwards [hfo q hq a hfq x, hother q hq a hgq x] with z hz1 hz2
        change f z = 1 at hz1
        change g z = 1 at hz2
        rw [hz1, hz2, one_mul]
  obtain ⟨h, hsm, hgen, hbase, hother⟩ :=
    aux C.finite.toFinset (fun p hp => C.finite.mem_toFinset.mp hp)
  exact ⟨h, hsm, fun p hp => hgen p (C.finite.mem_toFinset.mpr hp), hbase,
    fun p hp => hother p hp .first (Or.inr (by decide))⟩

end LocalizedCircleGauge

/-! ## Section 2 — Open-Neighborhood Normal-Gauge Diffeomorphism on a Single Stage-3 Surface -/

section Stage3OpenGaugeDiffeo

private lemma handleSites_boundary_sub_sphereChartSource (C : HandleSites) :
    C.boundary ⊆ C.sphereInclusion '' C.sphereChartSource := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨splitSphere.stereographic z, ?_, rfl⟩
  exact C.sphereChartSource_stereographic.mpr
    (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk hz))

/-- Given any Stage-3 `st : TowerStage .partiallyCapped`, any smooth normal gauge
`h : st.surface.sites.ambientSurface → unitCircle` equal to `1` near `sphereChartSource` and near
every `.first` circle, an open set `W ⊆ ℂ²` containing `st.support`, and any compact set
`K_rest ⊆ W` disjoint from `st.surface.interiorImage \ ⋃ p ∈ sites, (st.cap p).image`,
constructs an open shrunken neighborhood `W_tw ⊆ W` of `st.support ∪ K_rest` together with a
global pair of maps `(Ψ, Ψ_inv)` forming a `C^∞` diffeomorphism `W_tw ≃ W_tw` that:
- fixes EVERY point of `st.support ∪ K_rest` pointwise,
- equals `id` on an open neighborhood of `K_rest ∪ st.surface.attachingBoundary.support ∪ ⋃ p, (st.cap p).image`,
- acts as `st.surface.chart ∘ swarmNormalGauge h hh ∘ (st.surface.chart)⁻¹` on a full tubular
  neighborhood of every `.second` circle of `st`! -/
theorem l4BodyPush_surfaceGauge_openDiffeo
    (st : TowerStage .partiallyCapped)
    (h : st.surface.sites.ambientSurface → unitCircle)
    (hsm : ∀ v, SmoothAt h v)
    (hbase : ∀ v ∈ st.surface.sites.sphereChartSource, h =ᶠ[𝓝 (st.surface.sites.sphereInclusion v)] (fun _ => 1))
    (hfirst : ∀ p ∈ st.surface.sites.sites, ∀ x, h =ᶠ[𝓝 (st.surface.sites.generatingCircle p .first x)] (fun _ => 1))
    {W K_rest : Set complexTwoSpace}
    (hWo : IsOpen W) (hKrest_cpt : IsCompact K_rest)
    (hSuppW : st.support ⊆ W) (hKrestW : K_rest ⊆ W)
    (hDisj_rest : Disjoint K_rest (st.surface.interiorImage \
      ⋃ p ∈ st.surface.sites.sites, (st.cap p).image)) :
    ∃ (W_tw : Set complexTwoSpace) (Ψ Ψ_inv : complexTwoSpace → complexTwoSpace),
      IsOpen W_tw ∧
      W_tw ⊆ W ∧
      st.support ∪ K_rest ⊆ W_tw ∧
      MapsTo Ψ W_tw W_tw ∧
      MapsTo Ψ_inv W_tw W_tw ∧
      LeftInvOn Ψ_inv Ψ W_tw ∧
      RightInvOn Ψ_inv Ψ W_tw ∧
      ContDiffOn ℝ ∞ Ψ W_tw ∧
      ContDiffOn ℝ ∞ Ψ_inv W_tw ∧
      (∀ z ∈ W_tw, Function.Bijective (fderiv ℝ Ψ z)) ∧
      (∀ z ∈ st.support ∪ K_rest, Ψ z = z) ∧
      Ψ =ᶠ[𝓝ˢ K_rest] id ∧
      Ψ =ᶠ[𝓝ˢ st.surface.attachingBoundary.support] id ∧
      (∀ p ∈ st.surface.sites.sites, Ψ =ᶠ[𝓝ˢ (st.cap p).image] id) ∧
      ∀ (hh : Continuous h) (p : st.surface.sites.sites),
        (Ψ ∘ (st.surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (st.surface.chart ∘ swarmNormalGauge h hh ∘ st.surface.sites.outletChart p.1 .second 1) := by
  classical
  let C := st.surface.sites
  let j₀ : C.ambientSurface × ℂ → complexTwoSpace := st.surface.chart
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun v => (hsm v).continuousAt
  have hinv_sm : ∀ v, SmoothAt (fun x => (h x)⁻¹) v :=
    fun v => (hsm v).thenComp (SmoothAt.unitCircle_inv (h v))
  have hinv_cont : Continuous (fun x => (h x)⁻¹) :=
    continuous_iff_continuousAt.mpr fun v => (hinv_sm v).continuousAt
  -- Step 1: Compact support `K_tw ⊆ C.interior` where `h ≠ 1`, avoiding `C.boundary` and all `.first` circles.
  let K_tw : Set C.ambientSurface := closure {x ∈ C.surface | h x ≠ 1}
  have hKtw_sub_surf : K_tw ⊆ C.surface :=
    closure_minimal (fun _ hx => hx.1) C.isCompact_surface.isClosed
  have hKtw_cpt : IsCompact K_tw := C.isCompact_surface.of_isClosed_subset isClosed_closure hKtw_sub_surf
  have hKtw_disj_bdy : Disjoint K_tw C.boundary := by
    rw [Set.disjoint_left]
    intro x hx hxb
    obtain ⟨v, hv, rfl⟩ := handleSites_boundary_sub_sphereChartSource C hxb
    obtain ⟨U, hU1, hU_open, hvU⟩ := eventually_nhds_iff.mp (hbase v hv)
    have hne_inter := mem_closure_iff.mp hx U hU_open hvU
    obtain ⟨y, hyU, _, hyne⟩ := hne_inter
    exact hyne (hU1 y hyU)
  have hKtw_sub_int : K_tw ⊆ C.interior := fun x hx =>
    ⟨hKtw_sub_surf hx, fun hxb => disjoint_left.mp hKtw_disj_bdy hx hxb⟩
  have hKtw_disj_first : ∀ p ∈ C.sites, Disjoint K_tw (range (C.generatingCircle p .first)) := by
    intro p hp
    rw [Set.disjoint_left]
    rintro x hx ⟨u, rfl⟩
    obtain ⟨U, hU1, hU_open, huU⟩ := eventually_nhds_iff.mp (hfirst p hp u)
    obtain ⟨y, hyU, _, hyne⟩ := mem_closure_iff.mp hx U hU_open huU
    exact hyne (hU1 y hyU)
  -- Step 2: Protected compact set `K_prot := K_rest ∪ attachingBoundary ∪ ⋃ p, (cap p).image` avoids `j₀ '' (K_tw × {0})`.
  let K_caps : Set complexTwoSpace := ⋃ p ∈ C.sites, (st.cap p).image
  have hKcaps_cpt : IsCompact K_caps := C.finite.isCompact_biUnion fun p _ => (st.cap p).isCompact_image
  let K_prot : Set complexTwoSpace := K_rest ∪ st.surface.attachingBoundary.support ∪ K_caps
  have hKprot_cpt : IsCompact K_prot :=
    (hKrest_cpt.union (FramedCircle.isCompact_image _)).union hKcaps_cpt
  have hKtw_img_disj_prot : Disjoint (j₀ '' (K_tw ×ˢ {(0 : ℂ)})) K_prot := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x, w⟩, ⟨hxK, hw0⟩, rfl⟩ hprot
    have hw : w = 0 := hw0; subst hw
    have hx_int : x ∈ C.interior := hKtw_sub_int hxK
    have hj_int : j₀ (x, 0) ∈ st.surface.interiorImage := by
      rw [st.surface.interiorImage_eq_image]
      exact ⟨x, hx_int, rfl⟩
    have hj_not_cap : j₀ (x, 0) ∉ K_caps := by
      intro hmem
      obtain ⟨p, hp, hcap⟩ := mem_iUnion₂.mp hmem
      have hbdy : j₀ (x, 0) ∈ (st.cap p).attachingBoundary.support := by
        by_contra hn
        exact disjoint_left.mp (st.disjointFromSurface rfl p hp)
          (st.surface.image_eq ▸ ⟨(x, 0), ⟨hx_int.1, rfl⟩, rfl⟩) ⟨hcap, hn⟩
      rw [(st.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
        FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hbdy
      obtain ⟨u, hu⟩ := hbdy
      have hxu : C.generatingCircle p .first u = x :=
        st.surface.embeddingOn_parametrization.injOn
          (C.axisCircles_subset_interior (C.generatingCircle_axisCircles hp .first u)).1
          hx_int.1 hu
      exact disjoint_left.mp (hKtw_disj_first p hp) hxK ⟨u, hxu⟩
    rcases hprot with (hkr | hkb) | hkc
    · exact disjoint_left.mp hDisj_rest hkr ⟨hj_int, hj_not_cap⟩
    · exact hj_int.2 hkb
    · exact hj_not_cap hkc
  -- Step 3: Extend `j₀` to an open neighborhood `O` of `C.zeroSection`, shrink into `W` avoiding `K_prot` on `K_tw`.
  obtain ⟨O, hOo, hZero_O, hO_diffeo⟩ := st.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  let O' : Set (C.ambientSurface × ℂ) := O ∩ j₀ ⁻¹' W
  have hO'_open : IsOpen O' := hO_diffeo.cont.isOpen_inter_preimage hOo hWo
  have hSurf_sub_supp : st.surface.image ⊆ st.support := by
    rw [st.support_eq_caps_union rfl]; exact subset_union_left
  have hZero_O' : C.zeroSection ⊆ O' := fun z hz =>
    ⟨hZero_O hz, hSuppW (hSurf_sub_supp (st.surface.image_eq ▸ mem_image_of_mem j₀ hz))⟩
  -- Find an open neighborhood `U_base ⊆ C.interior` of `K_tw` and `ρ > 0` with `closure U_base ×ˢ closedBall 0 ρ ⊆ O'`
  -- and `j₀ '' (K_tw ×ˢ closedBall 0 ρ)` disjoint from `K_prot`.
  have htube_Ktw : ∀ x ∈ K_tw, ∃ (Ux : Set C.ambientSurface) (rx : ℝ),
      IsOpen Ux ∧ x ∈ Ux ∧ Ux ⊆ C.interior ∧ 0 < rx ∧
      Ux ×ˢ Metric.ball (0 : ℂ) rx ⊆ O' ∧
      Disjoint (j₀ '' (Ux ×ˢ Metric.ball (0 : ℂ) rx)) K_prot := by
    intro x hxK
    have hxO' : (x, (0 : ℂ)) ∈ O' := hZero_O' ⟨hKtw_sub_surf hxK, rfl⟩
    have hnotP : j₀ (x, 0) ∉ K_prot := fun hp =>
      disjoint_left.mp hKtw_img_disj_prot ⟨(x, 0), ⟨hxK, rfl⟩, rfl⟩ hp
    let O_x : Set (C.ambientSurface × ℂ) := O' ∩ j₀ ⁻¹' K_protᶜ
    have hOx_open : IsOpen O_x :=
      (hO_diffeo.cont.mono inter_subset_left).isOpen_inter_preimage hO'_open hKprot_cpt.isClosed.isOpen_compl
    have hx_Ox : (x, (0 : ℂ)) ∈ O_x := ⟨hxO', hnotP⟩
    rw [isOpen_prod_iff] at hOx_open
    obtain ⟨U₁, V₁, hU₁, hV₁, hxU₁, h0V₁, hUV_sub⟩ := hOx_open x 0 hx_Ox
    obtain ⟨rx, hrx, hball_V₁⟩ := Metric.isOpen_iff.mp hV₁ 0 h0V₁
    refine ⟨U₁ ∩ C.interior, rx, hU₁.inter C.isOpen_interior, ⟨hxU₁, hKtw_sub_int hxK⟩,
      inter_subset_right, hrx, ?_, ?_⟩
    · intro p hp
      exact (hUV_sub ⟨hp.1.1, hball_V₁ hp.2⟩).1
    · rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hkp
      exact (hUV_sub ⟨hp.1.1, hball_V₁ hp.2⟩).2 hkp
  choose Ux rx hUx_o hxUx hUx_int hrx_pos hUx_O' hUx_disj using htube_Ktw
  -- Also cover ALL of `C.surface` (specifically every `.second` circle!) inside `O'` so we can take a uniform normal radius `ρ`:
  have htube_surf : ∀ x ∈ C.surface, ∃ (Vx : Set C.ambientSurface) (sx : ℝ),
      IsOpen Vx ∧ x ∈ Vx ∧ 0 < sx ∧ Vx ×ˢ Metric.ball (0 : ℂ) sx ⊆ O' := by
    intro x hx
    have hxO' : (x, (0 : ℂ)) ∈ O' := hZero_O' ⟨hx, rfl⟩
    obtain ⟨V₁, W₁, hV₁, hW₁, hxV₁, h0W₁, hVW⟩ := isOpen_prod_iff.mp hO'_open x 0 hxO'
    obtain ⟨sx, hsx, hball_W₁⟩ := Metric.isOpen_iff.mp hW₁ 0 h0W₁
    exact ⟨V₁, sx, hV₁, hxV₁, hsx, fun p hp => hVW ⟨hp.1, hball_W₁ hp.2⟩⟩
  choose Vx sx hVx_o hxVx hsx_pos hVx_O' using htube_surf
  obtain ⟨F_tw, hFtw_cov⟩ := hKtw_cpt.elim_finite_subcover
    (fun x : K_tw => Ux x.1 x.2) (fun x => hUx_o x.1 x.2)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxUx x hx⟩)
  obtain ⟨F_sf, hFsf_cov⟩ := C.isCompact_surface.elim_finite_subcover
    (fun x : C.surface => Vx x.1 x.2) (fun x => hVx_o x.1 x.2)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxVx x hx⟩)
  let U_base : Set C.ambientSurface := ⋃ x ∈ F_tw, Ux x.1 x.2
  have hUbase_open : IsOpen U_base := isOpen_biUnion fun x _ => hUx_o x.1 x.2
  have hKtw_sub_Ubase : K_tw ⊆ U_base := hFtw_cov
  have hUbase_int : U_base ⊆ C.interior := iUnion₂_subset fun x _ => hUx_int x.1 x.2
  -- Pick uniform radius `ρ > 0` smaller than half of every `rx` in `F_tw` and every `sx` in `F_sf`:
  let rads : Finset ℝ := insert 1 ((F_tw.image fun x => rx x.1 x.2 / 2) ∪ (F_sf.image fun x => sx x.1 x.2 / 2))
  have hrads_ne : rads.Nonempty := Finset.insert_nonempty _ _
  let ρ : ℝ := rads.min' hrads_ne
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hr' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; exact half_pos (hrx_pos x.1 x.2)
      · rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩; exact half_pos (hsx_pos x.1 x.2)
  have hρ_lt_rx : ∀ x ∈ F_tw, ρ < rx x.1 x.2 := fun x hx => by
    have hle : ρ ≤ rx x.1 x.2 / 2 :=
      Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    linarith [hrx_pos x.1 x.2]
  have hρ_lt_sx : ∀ x ∈ F_sf, ρ < sx x.1 x.2 := fun x hx => by
    have hle : ρ ≤ sx x.1 x.2 / 2 :=
      Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    linarith [hsx_pos x.1 x.2]
  -- `U_base ×ˢ closedBall 0 ρ ⊆ O'` AND `C.surface ×ˢ closedBall 0 ρ ⊆ O'` AND `j₀ '' (U_base ×ˢ closedBall 0 ρ)` avoids `K_prot`!
  have hUbase_prod_O' : U_base ×ˢ Metric.closedBall (0 : ℂ) ρ ⊆ O' := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    obtain ⟨x, hxF, hux⟩ := mem_iUnion₂.mp hu
    exact hUx_O' x.1 x.2 ⟨hux, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (hρ_lt_rx x hxF))⟩
  have hUbase_disj_prot : Disjoint (j₀ '' (U_base ×ˢ Metric.closedBall (0 : ℂ) ρ)) K_prot := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ hkp
    obtain ⟨x, hxF, hux⟩ := mem_iUnion₂.mp hu
    exact disjoint_left.mp (hUx_disj x.1 x.2)
      ⟨(u, w), ⟨hux, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (hρ_lt_rx x hxF))⟩, rfl⟩ hkp
  have hSurf_prod_O' : C.surface ×ˢ Metric.closedBall (0 : ℂ) ρ ⊆ O' := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    obtain ⟨x, hxF, hux⟩ := mem_iUnion₂.mp (hFsf_cov hu)
    exact hVx_O' x.1 x.2 ⟨hux, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (hρ_lt_sx x hxF))⟩
  -- Step 4: Smooth left-inverse `g_inv` of `j₀` on compact `C.surface ×ˢ closedBall 0 ρ`:
  have hKsf_cpt : IsCompact (C.surface ×ˢ Metric.closedBall (0 : ℂ) ρ) :=
    C.isCompact_surface.prod (isCompact_closedBall 0 ρ)
  have hNonempty_dom : Nonempty (C.ambientSurface × ℂ) :=
    ⟨(C.boundaryCircle 1, 0)⟩
  obtain ⟨g_inv, hg_inv_sm, hg_inv_left⟩ :=
    (hO_diffeo.embeddingOn.mono (hSurf_prod_O'.trans inter_subset_left)).exists_leftInvOn hKsf_cpt
  -- Step 5: Define open sets `B_tw`, `W_out`, and `W_tw := W_out ∪ B_tw ⊆ W`, plus `Ψ` and `Ψ_inv`!
  let B_dom : Set (C.ambientSurface × ℂ) := U_base ×ˢ Metric.ball (0 : ℂ) ρ
  have hBdom_open : IsOpen B_dom := hUbase_open.prod isOpen_ball
  have hBdom_sub_Ksf : B_dom ⊆ C.surface ×ˢ Metric.closedBall (0 : ℂ) ρ :=
    prod_mono (hUbase_int.trans (fun _ hx => hx.1)) ball_subset_closedBall
  have hBdom_sub_O' : B_dom ⊆ O' := hBdom_sub_Ksf.trans hSurf_prod_O'
  let B_tw : Set complexTwoSpace := j₀ '' B_dom
  have hBtw_open : IsOpen B_tw := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨p, hp, rfl⟩
    exact (hO_diffeo.localDiffeoAt p (hBdom_sub_O' hp).1).image_mem_nhds (hBdom_open.mem_nhds hp))
  have hBtw_sub_W : B_tw ⊆ W := by
    rintro _ ⟨p, hp, rfl⟩; exact (hBdom_sub_O' hp).2
  let K_cut : Set complexTwoSpace := j₀ '' (K_tw ×ˢ Metric.closedBall (0 : ℂ) ρ)
  have hKcut_cpt : IsCompact K_cut :=
    (hKtw_cpt.prod (isCompact_closedBall 0 ρ)).image_of_continuousOn
      (hO_diffeo.cont.mono ((prod_mono hKtw_sub_surf Subset.rfl).trans (hSurf_prod_O'.trans inter_subset_left)))
  let W_out : Set complexTwoSpace := W \ K_cut
  have hWout_open : IsOpen W_out := hWo.sdiff hKcut_cpt.isClosed
  let W_tw : Set complexTwoSpace := W_out ∪ B_tw
  have hWtw_open : IsOpen W_tw := hWout_open.union hBtw_open
  have hWtw_sub_W : W_tw ⊆ W := union_subset sdiff_subset hBtw_sub_W
  -- Verify `st.support ∪ K_rest ⊆ W_tw`:
  have hKprot_sub_Wout : K_prot ⊆ W_out := by
    intro z hz
    have hzW : z ∈ W := by
      rcases hz with (hkr | hkb) | hkc
      · exact hKrestW hkr
      · exact hSuppW (st.inlet_subset hkb)
      · obtain ⟨p, hp, hcap⟩ := mem_iUnion₂.mp hkc
        have hsub : (st.cap p).image ⊆ st.support := by
          rw [st.support_eq_caps_union rfl]
          intro y hy
          exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, hy⟩)
        exact hSuppW (hsub hcap)
    refine ⟨hzW, fun hcut => ?_⟩
    exact disjoint_left.mp hUbase_disj_prot
      (image_mono (prod_mono hKtw_sub_Ubase Subset.rfl) hcut) hz
  have hSupp_sub_Wtw : st.support ∪ K_rest ⊆ W_tw := by
    intro z hz
    by_cases hcut : z ∈ K_cut
    · -- Any point of `st.support ∪ K_rest` lying in `K_cut` cannot lie in `K_prot`, hence lies in `st.surface.interiorImage`!
      have hnotP : z ∉ K_prot := fun hp => (hKprot_sub_Wout hp).2 hcut
      have hz_surf : z ∈ st.surface.image := by
        rcases hz with hs | hkr
        · rw [st.support_eq_caps_union rfl] at hs
          rcases hs with h1 | h2
          · exact h1
          · exact (hnotP (Or.inr h2)).elim
        · exact (hnotP (Or.inl (Or.inl hkr))).elim
      rw [st.surface.image_eq] at hz_surf
      rcases hz_surf with ⟨⟨x₁, w₁⟩, ⟨hx₁, hw₁⟩, rfl⟩
      rcases hcut with ⟨⟨x₂, w₂⟩, ⟨hx₂, hw₂⟩, heq⟩
      have hpair := hO_diffeo.injOn
        (hSurf_prod_O' ⟨hKtw_sub_surf hx₂, hw₂⟩).1
        (hZero_O ⟨hx₁, hw₁⟩) heq
      have hx_eq : x₂ = x₁ := congrArg Prod.fst hpair
      have hw_eq : w₂ = w₁ := congrArg Prod.snd hpair
      have hw₁0 : w₁ = 0 := hw₁
      right
      refine ⟨(x₁, 0), ⟨hx_eq ▸ hKtw_sub_Ubase hx₂, mem_ball_self hρ_pos⟩, ?_⟩
      rw [hw₁0]
    · left
      refine ⟨?_, hcut⟩
      rcases hz with hs | hkr
      · exact hSuppW hs
      · exact hKrestW hkr
  -- Define `Ψ` and `Ψ_inv` piecewise on `B_tw` vs `B_twᶜ`:
  let Ψ : complexTwoSpace → complexTwoSpace := fun z =>
    if z ∈ B_tw then j₀ (swarmNormalGauge h hh (g_inv z)) else z
  let Ψ_inv : complexTwoSpace → complexTwoSpace := fun z =>
    if z ∈ B_tw then j₀ (swarmNormalGauge (fun x => (h x)⁻¹) hinv_cont (g_inv z)) else z
  -- Helper: on `B_tw`, `Ψ (j₀ p) = j₀ (swarmNormalGauge h hh p)` and stays in `B_tw`!
  have hΨ_on_B : ∀ p ∈ B_dom, Ψ (j₀ p) = j₀ (swarmNormalGauge h hh p) := fun p hp => by
    dsimp only [Ψ]
    rw [ite_eq_left_iff.mpr (fun hn => (hn ⟨p, hp, rfl⟩).elim), hg_inv_left (hBdom_sub_Ksf hp)]
  have hΨinv_on_B : ∀ p ∈ B_dom, Ψ_inv (j₀ p) = j₀ (swarmNormalGauge (fun x => (h x)⁻¹) hinv_cont p) := fun p hp => by
    dsimp only [Ψ_inv]
    rw [ite_eq_left_iff.mpr (fun hn => (hn ⟨p, hp, rfl⟩).elim), hg_inv_left (hBdom_sub_Ksf hp)]
  have hGauge_Bdom : ∀ p ∈ B_dom, swarmNormalGauge h hh p ∈ B_dom := fun p hp =>
    ⟨hp.1, mem_ball_zero_iff.mpr (by rw [swarmNormalGauge_norm]; exact mem_ball_zero_iff.mp hp.2)⟩
  have hGaugeInv_Bdom : ∀ p ∈ B_dom, swarmNormalGauge (fun x => (h x)⁻¹) hinv_cont p ∈ B_dom := fun p hp =>
    ⟨hp.1, mem_ball_zero_iff.mpr (by rw [swarmNormalGauge_norm]; exact mem_ball_zero_iff.mp hp.2)⟩
  -- Key agreement on `W_out`: `Ψ z = z` and `Ψ_inv z = z` for EVERY `z ∈ W_out`!
  have hΨ_on_Wout : ∀ z ∈ W_out, Ψ z = z := by
    intro z hz
    dsimp only [Ψ]
    split_ifs with hB
    · rcases hB with ⟨⟨x, w⟩, ⟨hxU, hw⟩, rfl⟩
      rw [hg_inv_left (hBdom_sub_Ksf ⟨hxU, hw⟩)]
      have hx_not_Ktw : x ∉ K_tw := fun hxk =>
        hz.2 ⟨(x, w), ⟨hxk, ball_subset_closedBall hw⟩, rfl⟩
      have hx1 : h x = 1 := by
        by_contra hne
        exact hx_not_Ktw (subset_closure ⟨(hUbase_int hxU).1, hne⟩)
      change j₀ (x, (h x).1 * w) = j₀ (x, w)
      rw [hx1]; simp
    · rfl
  have hΨinv_on_Wout : ∀ z ∈ W_out, Ψ_inv z = z := by
    intro z hz
    dsimp only [Ψ_inv]
    split_ifs with hB
    · rcases hB with ⟨⟨x, w⟩, ⟨hxU, hw⟩, rfl⟩
      rw [hg_inv_left (hBdom_sub_Ksf ⟨hxU, hw⟩)]
      have hx_not_Ktw : x ∉ K_tw := fun hxk =>
        hz.2 ⟨(x, w), ⟨hxk, ball_subset_closedBall hw⟩, rfl⟩
      have hx1 : h x = 1 := by
        by_contra hne
        exact hx_not_Ktw (subset_closure ⟨(hUbase_int hxU).1, hne⟩)
      change j₀ (x, ((h x)⁻¹).1 * w) = j₀ (x, w)
      rw [hx1]; simp
    · rfl
  -- MapsTo, LeftInvOn, RightInvOn on `W_tw`:
  have hΨ_maps : MapsTo Ψ W_tw W_tw := by
    intro z hz
    rcases hz with hzO | ⟨p, hp, rfl⟩
    · rw [hΨ_on_Wout z hzO]; exact Or.inl hzO
    · rw [hΨ_on_B p hp]; exact Or.inr ⟨_, hGauge_Bdom p hp, rfl⟩
  have hΨinv_maps : MapsTo Ψ_inv W_tw W_tw := by
    intro z hz
    rcases hz with hzO | ⟨p, hp, rfl⟩
    · rw [hΨinv_on_Wout z hzO]; exact Or.inl hzO
    · rw [hΨinv_on_B p hp]; exact Or.inr ⟨_, hGaugeInv_Bdom p hp, rfl⟩
  have hLeft : LeftInvOn Ψ_inv Ψ W_tw := by
    intro z hz
    rcases hz with hzO | ⟨p, hp, rfl⟩
    · rw [hΨ_on_Wout z hzO, hΨinv_on_Wout z hzO]
    · rw [hΨ_on_B p hp, hΨinv_on_B _ (hGauge_Bdom p hp)]
      congr 1; apply Prod.ext
      · rfl
      · change ((h p.1)⁻¹).1 * ((h p.1).1 * p.2) = p.2
        have : ((h p.1)⁻¹).1 = (h p.1).1⁻¹ := rfl
        rw [this, ← mul_assoc, inv_mul_cancel₀ (unitSphere.ne _), one_mul]
  have hRight : RightInvOn Ψ_inv Ψ W_tw := by
    intro z hz
    rcases hz with hzO | ⟨p, hp, rfl⟩
    · rw [hΨinv_on_Wout z hzO, hΨ_on_Wout z hzO]
    · rw [hΨinv_on_B p hp, hΨ_on_B _ (hGaugeInv_Bdom p hp)]
      congr 1; apply Prod.ext
      · rfl
      · change (h p.1).1 * (((h p.1)⁻¹).1 * p.2) = p.2
        have : ((h p.1)⁻¹).1 = (h p.1).1⁻¹ := rfl
        rw [this, ← mul_assoc, mul_inv_cancel₀ (unitSphere.ne _), one_mul]
  -- Smoothness (`ContDiffOn ℝ ∞`) of `Ψ` and `Ψ_inv` on `W_tw = W_out ∪ B_tw`:
  have hSmoothGauge : ∀ (k : C.ambientSurface → unitCircle) (hk : Continuous k)
      (_hk_sm : ∀ v, SmoothAt k v) (p : C.ambientSurface × ℂ),
      SmoothAt (swarmNormalGauge k hk) p := fun k hk hk_sm p => by
    have h1 : SmoothAt (fun q : C.ambientSurface × ℂ => q.1) p := SmoothAt.fst p
    have h2 : SmoothAt (fun q : C.ambientSurface × ℂ => (k q.1).1) p :=
      (h1.thenComp (hk_sm p.1)).thenComp (SmoothAt.sphere_inclusion _)
    have h3 : SmoothAt (fun q : C.ambientSurface × ℂ => (k q.1).1 * q.2) p :=
      h2.mul (SmoothAt.snd p)
    exact h1.mk h3
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ W_tw := by
    intro z hz
    rcases hz with hzO | hzB
    · have hev : Ψ =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hWout_open.mem_nhds hzO) hΨ_on_Wout
      exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
    · rcases hzB with ⟨p, hp, rfl⟩
      have hev : Ψ =ᶠ[𝓝 (j₀ p)] (fun y => j₀ (swarmNormalGauge h hh (g_inv y))) :=
        Filter.eventually_of_mem (hBtw_open.mem_nhds ⟨p, hp, rfl⟩) fun y hy => by
          dsimp only [Ψ]; rw [ite_eq_left_iff.mpr (fun hn => (hn hy).elim)]
      have hsm1 : SmoothAt g_inv (j₀ p) := hg_inv_sm p (hBdom_sub_Ksf hp)
      have hsm2 : SmoothAt (swarmNormalGauge h hh) (g_inv (j₀ p)) := hSmoothGauge h hh hsm _
      have hsm3 : SmoothAt j₀ (swarmNormalGauge h hh (g_inv (j₀ p))) := by
        rw [hg_inv_left (hBdom_sub_Ksf hp)]
        exact (hO_diffeo.localDiffeoAt _ (hBdom_sub_O' (hGauge_Bdom p hp)).1).smoothAt
      exact (((hsm1.thenComp hsm2).thenComp hsm3).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hΨinv_cd : ContDiffOn ℝ ∞ Ψ_inv W_tw := by
    intro z hz
    rcases hz with hzO | hzB
    · have hev : Ψ_inv =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hWout_open.mem_nhds hzO) hΨinv_on_Wout
      exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt
    · rcases hzB with ⟨p, hp, rfl⟩
      have hev : Ψ_inv =ᶠ[𝓝 (j₀ p)] (fun y => j₀ (swarmNormalGauge (fun x => (h x)⁻¹) hinv_cont (g_inv y))) :=
        Filter.eventually_of_mem (hBtw_open.mem_nhds ⟨p, hp, rfl⟩) fun y hy => by
          dsimp only [Ψ_inv]; rw [ite_eq_left_iff.mpr (fun hn => (hn hy).elim)]
      have hsm1 : SmoothAt g_inv (j₀ p) := hg_inv_sm p (hBdom_sub_Ksf hp)
      have hsm2 : SmoothAt (swarmNormalGauge (fun x => (h x)⁻¹) hinv_cont) (g_inv (j₀ p)) :=
        hSmoothGauge _ hinv_cont hinv_sm _
      have hsm3 : SmoothAt j₀ (swarmNormalGauge (fun x => (h x)⁻¹) hinv_cont (g_inv (j₀ p))) := by
        rw [hg_inv_left (hBdom_sub_Ksf hp)]
        exact (hO_diffeo.localDiffeoAt _ (hBdom_sub_O' (hGaugeInv_Bdom p hp)).1).smoothAt
      exact (((hsm1.thenComp hsm2).thenComp hsm3).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Bijective derivative everywhere on `W_tw`:
  have hΨ_bij : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ Ψ z) := by
    intro z hz
    have hd1 : DifferentiableAt ℝ Ψ z := (hΨ_cd.contDiffAt (hWtw_open.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ Ψ_inv (Ψ z) :=
      (hΨinv_cd.contDiffAt (hWtw_open.mem_nhds (hΨ_maps hz))).differentiableAt (by simp)
    have hcomp_l : (Ψ_inv ∘ Ψ) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hWtw_open.mem_nhds hz) fun y hy => hLeft hy
    have hcomp_r : (Ψ ∘ Ψ_inv) =ᶠ[𝓝 (Ψ z)] id :=
      Filter.eventually_of_mem (hWtw_open.mem_nhds (hΨ_maps hz)) fun y hy => hRight hy
    have hfl : (fderiv ℝ Ψ_inv (Ψ z)).comp (fderiv ℝ Ψ z) = ContinuousLinearMap.id ℝ complexTwoSpace := by
      rw [← fderiv_comp z hd2 hd1, hcomp_l.fderiv_eq, fderiv_id]
    have hfr : (fderiv ℝ Ψ z).comp (fderiv ℝ Ψ_inv (Ψ z)) = ContinuousLinearMap.id ℝ complexTwoSpace := by
      have hd1' : DifferentiableAt ℝ Ψ (Ψ_inv (Ψ z)) := by rwa [hLeft hz]
      have hc := fderiv_comp (Ψ z) hd1' hd2
      rw [hLeft hz] at hc
      rw [← hc, hcomp_r.fderiv_eq, fderiv_id]
    exact ⟨Function.LeftInverse.injective (fun v => by
        simpa using congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L v) hfl),
      Function.RightInverse.surjective (fun v => by
        simpa using congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L v) hfr)⟩
  -- Pointwise identity on `st.support ∪ K_rest`:
  have hΨ_fix : ∀ z ∈ st.support ∪ K_rest, Ψ z = z := by
    intro z hz
    by_cases hcut : z ∈ K_cut
    · have hnotP : z ∉ K_prot := fun hp => (hKprot_sub_Wout hp).2 hcut
      have hz_surf : z ∈ st.surface.image := by
        rcases hz with hs | hkr
        · rw [st.support_eq_caps_union rfl] at hs
          rcases hs with h1 | h2
          · exact h1
          · exact (hnotP (Or.inr h2)).elim
        · exact (hnotP (Or.inl (Or.inl hkr))).elim
      rw [st.surface.image_eq] at hz_surf
      rcases hz_surf with ⟨⟨x₁, w₁⟩, ⟨hx₁, hw₁⟩, rfl⟩
      rcases hcut with ⟨⟨x₂, w₂⟩, ⟨hx₂, hw₂⟩, heq⟩
      have hpair := hO_diffeo.injOn (hSurf_prod_O' ⟨hKtw_sub_surf hx₂, hw₂⟩).1 (hZero_O ⟨hx₁, hw₁⟩) heq
      have hx_eq : x₂ = x₁ := congrArg Prod.fst hpair
      have hw₁0 : w₁ = 0 := hw₁
      have hpB : (x₁, w₁) ∈ B_dom := ⟨hx_eq ▸ hKtw_sub_Ubase hx₂, by rw [hw₁0]; exact mem_ball_self hρ_pos⟩
      rw [hΨ_on_B (x₁, w₁) hpB, hw₁0, swarmNormalGauge_zero]
    · exact hΨ_on_Wout z ⟨hz.elim (fun h => hSuppW h) (fun h => hKrestW h), hcut⟩
  -- Local `id` germ on `K_prot` (hence on `K_rest`, attachingBoundary, and every `.first` cap!):
  have hΨ_id_prot : Ψ =ᶠ[𝓝ˢ K_prot] id :=
    Filter.eventually_of_mem (hWout_open.mem_nhdsSet.mpr hKprot_sub_Wout) hΨ_on_Wout
  -- Exact `.second` outlet germ:
  refine ⟨W_tw, Ψ, Ψ_inv, hWtw_open, hWtw_sub_W, hSupp_sub_Wtw, hΨ_maps, hΨinv_maps,
    hLeft, hRight, hΨ_cd, hΨinv_cd, hΨ_bij, hΨ_fix,
    hΨ_id_prot.filter_mono (nhdsSet_mono (subset_union_left.trans subset_union_left)),
    hΨ_id_prot.filter_mono (nhdsSet_mono (subset_union_right.trans subset_union_left)),
    fun p hp => hΨ_id_prot.filter_mono (nhdsSet_mono
      ((show (st.cap p).image ⊆ K_caps from
          subset_biUnion_of_mem (u := fun q => (st.cap q).image) hp).trans subset_union_right)),
    ?_⟩
  intro hh' p
  have hgauge_eq : swarmNormalGauge h hh' = swarmNormalGauge h hh := rfl
  rw [hgauge_eq]
  -- Check `st.surface.outgoingBoundary (p, .second)` has `outletRotation = 1`:
  have hrot1 : st.surface.outletRotation (p, .second) = 1 :=
    st.freeFactorUntwisted (p, .second) (Or.inr rfl)
  rw [st.surface.outgoingBoundary_eq, hrot1]
  rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
  rintro _ ⟨u, rfl⟩
  let oc := C.outletChart p.1 .second 1
  have hoc_sm : SmoothAt oc (circleInPlane u) :=
    ((C.outletChart_diffeoOn .second p.2 (fun _ => SmoothAt.const _ _)).localDiffeoAt _
      (circleInPlane_attachingCircle u)).smoothAt
  have hoc_val : oc (circleInPlane u) = (C.generatingCircle p.1 .second u, 0) :=
    C.outletChart_on_circle .second p.1 1 u
  by_cases huK : C.generatingCircle p.1 .second u ∈ K_tw
  · -- Near `u`, `oc z` lands in `B_dom`, where `Ψ (j₀ q) = j₀ (swarmNormalGauge h hh q)`!
    have hmem_Bdom : oc (circleInPlane u) ∈ B_dom := by
      rw [hoc_val]; exact ⟨hKtw_sub_Ubase huK, mem_ball_self hρ_pos⟩
    filter_upwards [hoc_sm.continuousAt.eventually (hBdom_open.mem_nhds hmem_Bdom)] with z hz
    change Ψ (j₀ (oc z)) = j₀ (swarmNormalGauge h hh (oc z))
    exact hΨ_on_B (oc z) hz
  · -- Outside `K_tw`, `h = 1` on a whole open neighborhood of `C.generatingCircle p .second u`,
    -- AND `j₀ (oc z)` lies in `W_out`, so BOTH sides equal `j₀ (oc z)`!
    let U_free : Set C.ambientSurface := C.interior ∩ K_twᶜ
    have hUfree_open : IsOpen U_free := C.isOpen_interior.inter isClosed_closure.isOpen_compl
    have hu_free : C.generatingCircle p.1 .second u ∈ U_free :=
      ⟨C.axisCircles_subset_interior (C.generatingCircle_axisCircles p.2 .second u), huK⟩
    have hmem_Wout : j₀ (oc (circleInPlane u)) ∈ W_out := by
      rw [hoc_val]
      have hzero_u : (C.generatingCircle p.1 .second u, (0 : ℂ)) ∈ C.zeroSection :=
        ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩
      refine ⟨(hZero_O' hzero_u).2, ?_⟩
      rintro ⟨⟨x', w'⟩, ⟨hx'K, hw'⟩, heq⟩
      have hpair := hO_diffeo.injOn (hSurf_prod_O' ⟨hKtw_sub_surf hx'K, hw'⟩).1
        (hZero_O hzero_u) heq
      have hfst : x' = C.generatingCircle p.1 .second u := congrArg Prod.fst hpair
      exact huK (hfst ▸ hx'K)
    have hj_oc_cont : ContinuousAt (j₀ ∘ oc) (circleInPlane u) :=
      ((hO_diffeo.localDiffeoAt _ (hZero_O (C.outletChart_maps .second p.2
        (circleInPlane_attachingCircle u)))).smoothAt.continuousAt).comp hoc_sm.continuousAt
    filter_upwards [hj_oc_cont.eventually (hWout_open.mem_nhds hmem_Wout),
      (continuousAt_fst.comp hoc_sm.continuousAt).eventually
        (hUfree_open.mem_nhds (by rw [comp_apply, hoc_val]; exact hu_free))] with z hzW hzU
    change Ψ (j₀ (oc z)) = j₀ (swarmNormalGauge h hh (oc z))
    rw [hΨ_on_Wout (j₀ (oc z)) hzW]
    have h1 : h (oc z).1 = 1 := by
      by_contra hne
      exact hzU.2 (subset_closure ⟨hzU.1.1, hne⟩)
    congr 1; apply Prod.ext
    · rfl
    · change (oc z).2 = (h (oc z).1).1 * (oc z).2
      rw [h1]; simp

end Stage3OpenGaugeDiffeo

/-! ## Section 3 — Stage-3 Parent Normal-Gauge Twisting of `SwarmActualRerootedThreeLevel_ST` -/

section ThreeLevelParentGauge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- Decompose a 3-level tower `T` (`HasLevels [.uncapped, .uncapped, .partiallyCapped]`) into its
exact Stage-1, Stage-2, and Stage-3 stages together with leaf equalities. -/
theorem l4BodyPush_decompose_threeLevel_tower
    (T : Tower) (hl : T.HasLevels [.uncapped, .uncapped, .partiallyCapped]) :
    ∃ (r₁ : TowerStage .uncapped)
      (r₂ : r₁.Outlet → TowerStage .uncapped)
      (r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped)
      (g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle),
      T = Tower.attach r₁ (fun o₁ =>
        Tower.attach (r₂ o₁) (fun o₂ =>
          Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))) := by
  obtain ⟨r₁, kid₁, rfl, h1⟩ := Tower.exists_attachment_of_depth_cons hl
  choose r₂ kid₂ h2eq h2 using fun o₁ => Tower.exists_attachment_of_depth_cons (h1 o₁)
  have hk1 : kid₁ = fun o₁ => Tower.attach (r₂ o₁) (kid₂ o₁) := funext h2eq
  subst hk1
  choose r₃ kid₃ h3eq h3 using fun o₁ o₂ => Tower.exists_attachment_of_depth_cons (h2 o₁ o₂)
  have hk2 : kid₂ = fun o₁ o₂ => Tower.attach (r₃ o₁ o₂) (kid₃ o₁ o₂) := funext fun o₁ => funext (h3eq o₁)
  subst hk2
  refine ⟨r₁, r₂, r₃, fun o₁ o₂ o₃ => (kid₃ o₁ o₂ o₃).attachingBoundary, ?_⟩
  congr 1; funext o₁; congr 1; funext o₂; dsimp only; congr 1; funext o₃
  exact Tower.eq_leaf_of_depth_nil (h3 o₁ o₂ o₃)

/-- Transport a `SwarmActualRerootedThreeLevel_ST` by an open-neighborhood diffeomorphism
`Ψ : W_tw ≃ W_tw` (`W_tw ⊆ T.W`) that fixes `T.tower.support ∪ T.L` pointwise! -/
def l4BodyPush_precomp_rerootedThreeLevel
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    {W_tw : Set complexTwoSpace} {Ψ Ψ_inv : complexTwoSpace → complexTwoSpace}
    (hWtw_o : IsOpen W_tw) (hWtw_sub : W_tw ⊆ T.W) (hBase_sub : T.tower.support ∪ T.L ⊆ W_tw)
    (hΨ_maps : MapsTo Ψ W_tw W_tw) (hΨinv_maps : MapsTo Ψ_inv W_tw W_tw)
    (hLeft : LeftInvOn Ψ_inv Ψ W_tw) (hRight : RightInvOn Ψ_inv Ψ W_tw)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ W_tw) (hΨinv_cd : ContDiffOn ℝ ∞ Ψ_inv W_tw)
    (hΨ_bij : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ Ψ z))
    (hΨ_fix : ∀ z ∈ T.tower.support ∪ T.L, Ψ z = z) :
    SwarmActualRerootedThreeLevel_ST N₀ N_sep k := by
  classical
  have hΨ_img : Ψ '' W_tw = W_tw := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hΨ_maps hx
    · intro hy; exact ⟨Ψ_inv y, hΨinv_maps hy, hRight hy⟩
  have hV_eq : (T.Φ ∘ Ψ) '' W_tw = T.Φ '' W_tw := by rw [image_comp, hΨ_img]
  have hV_open : IsOpen ((T.Φ ∘ Ψ) '' W_tw) := by
    rw [hV_eq]
    -- `T.chart : (T.Φ '' T.W) ≃ₜ T.W` carries open `W_tw ⊆ T.W` to open `T.Φ '' W_tw`!
    let V_sub : Set (T.Φ '' T.W) := T.chart ⁻¹' ((Subtype.val : T.W → complexTwoSpace) ⁻¹' W_tw)
    have hVsub_open : IsOpen V_sub :=
      (hWtw_o.preimage continuous_subtype_val).preimage T.chart.continuous
    have hEq_sub : Subtype.val '' V_sub = T.Φ '' W_tw := by
      ext y; constructor
      · rintro ⟨⟨y, hyV⟩, hyS, rfl⟩
        refine ⟨(T.chart ⟨y, hyV⟩).1, hyS, ?_⟩
        rw [T.chart_eq (T.chart ⟨y, hyV⟩), Homeomorph.symm_apply_apply]
      · rintro ⟨z, hzW, rfl⟩
        have hzTW : z ∈ T.W := hWtw_sub hzW
        refine ⟨⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩, ?_, rfl⟩
        change (T.chart ⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩).1 ∈ W_tw
        have heq : (⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩ : T.Φ '' T.W) = T.chart.symm ⟨z, hzTW⟩ :=
          Subtype.ext (T.chart_eq ⟨z, hzTW⟩)
        rw [heq, Homeomorph.apply_symm_apply]
        exact hzW
    rw [← hEq_sub]
    exact T.openV.isOpenMap_subtype_val V_sub hVsub_open
  have hInj : InjOn (T.Φ ∘ Ψ) W_tw := by
    intro x hx y hy hxy
    have hΨxy : Ψ x = Ψ y := T.injective (hWtw_sub (hΨ_maps hx)) (hWtw_sub (hΨ_maps hy)) hxy
    have := congrArg Ψ_inv hΨxy
    rwa [hLeft hx, hLeft hy] at this
  have hSmooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (T.Φ ∘ Ψ) W_tw :=
    (T.smooth.mono hWtw_sub).comp (contMDiffOn_iff_contDiffOn.mpr hΨ_cd) hΨ_maps
  have hReg : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ Ψ) z) ∘ (T.Φ ∘ Ψ)) z) := by
    intro z hz
    have hΨz : Ψ z ∈ T.W := hWtw_sub (hΨ_maps hz)
    have h1 : ContDiffAt ℝ ∞ (chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) (Ψ z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt
          ((chartAt Euc4 (T.Φ (Ψ z))).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ z)
          (T.smooth.contMDiffAt (T.openW.mem_nhds hΨz)))
    have h2 : ContDiffAt ℝ ∞ Ψ z := hΨ_cd.contDiffAt (hWtw_o.mem_nhds hz)
    have hchain := (h1.differentiableAt (by simp)).hasFDerivAt.comp z (h2.differentiableAt (by simp)).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) ∘ Ψ) z)
    rw [hchain.fderiv]
    exact (T.regular (Ψ z) hΨz).comp (hΨ_bij z hz)
  let Ξ₀ := T.invSmooth.choose
  have hΞ₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ₀ (T.Φ '' T.W) :=
    T.invSmooth.choose_spec.1
  have hΞ₀_eq : ∀ y : T.Φ '' T.W, Ξ₀ y.1 = (T.chart y).1 := T.invSmooth.choose_spec.2
  have hΞ₀_apply (z : complexTwoSpace) (hzTW : z ∈ T.W) : Ξ₀ (T.Φ z) = z := by
    have h1 := hΞ₀_eq ⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩
    have h2 : (⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩ : T.Φ '' T.W) = T.chart.symm ⟨z, hzTW⟩ :=
      Subtype.ext (T.chart_eq ⟨z, hzTW⟩)
    rw [h2, Homeomorph.apply_symm_apply] at h1
    rw [← T.chart_eq ⟨z, hzTW⟩] at h1
    exact h1
  have hΞ₀_maps : MapsTo Ξ₀ ((T.Φ ∘ Ψ) '' W_tw) W_tw := by
    rw [hV_eq]
    rintro _ ⟨z, hzW, rfl⟩
    rw [hΞ₀_apply z (hWtw_sub hzW)]
    exact hzW
  let φ_tw : ((T.Φ ∘ Ψ) '' W_tw) ≃ₜ W_tw :=
    { toFun := fun y => ⟨Ψ_inv (Ξ₀ y.1), hΨinv_maps (hΞ₀_maps y.2)⟩
      invFun := fun z => ⟨(T.Φ ∘ Ψ) z.1, ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun ⟨y, hy⟩ => by
        rcases hy with ⟨z, hzW, rfl⟩
        apply Subtype.ext
        have hΨz : Ψ z ∈ W_tw := hΨ_maps hzW
        change T.Φ (Ψ (Ψ_inv (Ξ₀ (T.Φ (Ψ z))))) = T.Φ (Ψ z)
        rw [hΞ₀_apply (Ψ z) (hWtw_sub hΨz), hRight hΨz]
      right_inv := fun ⟨z, hzW⟩ => by
        apply Subtype.ext
        have hΨz : Ψ z ∈ W_tw := hΨ_maps hzW
        change Ψ_inv (Ξ₀ (T.Φ (Ψ z))) = z
        rw [hΞ₀_apply (Ψ z) (hWtw_sub hΨz), hLeft hzW]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hsub : (T.Φ ∘ Ψ) '' W_tw ⊆ T.Φ '' T.W := by rw [hV_eq]; exact image_mono hWtw_sub
        exact (hΨinv_cd.continuousOn.comp (hΞ₀_cd.continuousOn.mono hsub) hΞ₀_maps).comp_continuous
          continuous_subtype_val (fun y => y.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact hSmooth.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2) }
  have hInvSmooth : ∃ Ξ : M → complexTwoSpace,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ ((T.Φ ∘ Ψ) '' W_tw) ∧
      ∀ y : (T.Φ ∘ Ψ) '' W_tw, Ξ y.1 = (φ_tw y).1 := by
    have hsub : (T.Φ ∘ Ψ) '' W_tw ⊆ T.Φ '' T.W := by rw [hV_eq]; exact image_mono hWtw_sub
    exact ⟨Ψ_inv ∘ Ξ₀, (contMDiffOn_iff_contDiffOn.mpr hΨinv_cd).comp (hΞ₀_cd.mono hsub) hΞ₀_maps,
      fun _ => rfl⟩
  exact {
    tower := T.tower
    admissible := T.admissible
    levels := T.levels
    W := W_tw
    Φ := T.Φ ∘ Ψ
    chart := φ_tw
    openW := hWtw_o
    openV := hV_open
    chart_eq := fun _ => rfl
    smooth := hSmooth
    regular := hReg
    injective := hInj
    invSmooth := hInvSmooth
    L := T.L
    compactL := T.compactL
    base_sub := hBase_sub
    image_sub := by rw [hV_eq]; exact (image_mono hWtw_sub).trans T.image_sub
    innerBoundary := T.innerBoundary
    collar := T.collar
    collar_sub := T.collar_sub
    R := T.R
    R_pos := T.R_pos
    t₀ := T.t₀
    t₀_lt := T.t₀_lt
    product_eq := fun p hlo hhi => by
      obtain ⟨hzL, hEq⟩ := T.product_eq p hlo hhi
      exact ⟨hzL, by change T.Φ (Ψ _) = _; rw [hΨ_fix _ (Or.inr hzL), hEq]⟩
    old_inner_far := T.old_inner_far
    base_clear := by
      have hEq : (T.Φ ∘ Ψ) '' T.tower.interiorSupport = T.Φ '' T.tower.interiorSupport := by
        refine image_congr fun z hz => ?_
        change T.Φ (Ψ z) = T.Φ z
        rw [hΨ_fix z (Or.inl (T.tower.nostrict hz))]
      rw [hEq]; exact T.base_clear
    terminal_sub := fun j => by
      have hEq : (T.Φ ∘ Ψ) '' (T.tower.terminalBoundary j).support =
          T.Φ '' (T.tower.terminalBoundary j).support := by
        refine image_congr fun z hz => ?_
        change T.Φ (Ψ z) = T.Φ z
        rw [hΨ_fix z (Or.inl (T.tower.outlet_subset j hz))]
      rw [hEq]; exact T.terminal_sub j
  }

/-- **Stage-3 Parent Normal-Gauge Twist Theorem (`l4BodyPush_twist_rerootedThreeLevel_stage3`)**:
Given ANY re-rooted 3-level chart `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k` whose compact
root guard `T.L` avoids all Stage-3 interiors, and ANY Stage-3 normal-gauge family `h` (fixing
base spheres and all `.first` generating circles — such as from `l4Disk_parentGauge_twist_stage3_chart`
or `l4BodyPush_stage3_handleGauge`!), constructs a twisted `T_tw : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`
with:
- IDENTICAL `T_tw.tower = T.tower`, IDENTICAL `T_tw.L = T.L`, IDENTICAL `T_tw.collar = T.collar`,
- `T_tw.W ⊆ T.W` and `T_tw.Φ '' T_tw.W ⊆ T.Φ '' T.W`,
- POINTWISE EQUALITY `EqOn T_tw.Φ T.Φ (T.tower.support ∪ T.L)` and `T_tw.Φ =ᶠ[𝓝ˢ T.L] T.Φ`,
- Exact twisted `.second` outlet germ on EVERY Stage-3 `.second` terminal outlet! -/
theorem l4BodyPush_twist_rerootedThreeLevel_stage3
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (r₁ : TowerStage .uncapped)
    (r₂ : r₁.Outlet → TowerStage .uncapped)
    (r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped)
    (g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle)
    (hT_eq : T.tower = Tower.attach r₁ (fun o₁ =>
      Tower.attach (r₂ o₁) (fun o₂ =>
        Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))))
    (hL_disj : ∀ o₁ o₂, Disjoint T.L (r₃ o₁ o₂).interiorSupport)
    (h : ∀ o₁ o₂, (r₃ o₁ o₂).surface.sites.ambientSurface → unitCircle)
    (hsm : ∀ o₁ o₂ v, SmoothAt (h o₁ o₂) v)
    (hbase : ∀ o₁ o₂, ∀ v ∈ (r₃ o₁ o₂).surface.sites.sphereChartSource,
      h o₁ o₂ =ᶠ[𝓝 ((r₃ o₁ o₂).surface.sites.sphereInclusion v)] (fun _ => 1))
    (hfirst : ∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites, ∀ x,
      h o₁ o₂ =ᶠ[𝓝 ((r₃ o₁ o₂).surface.sites.generatingCircle p .first x)] (fun _ => 1)) :
    ∃ T_tw : SwarmActualRerootedThreeLevel_ST N₀ N_sep k,
      T_tw.tower = T.tower ∧
      T_tw.L = T.L ∧
      T_tw.innerBoundary = T.innerBoundary ∧
      T_tw.collar.collarMap = T.collar.collarMap ∧
      T_tw.W ⊆ T.W ∧
      T_tw.Φ '' T_tw.W ⊆ T.Φ '' T.W ∧
      EqOn T_tw.Φ T.Φ (T.tower.support ∪ T.L) ∧
      T_tw.Φ =ᶠ[𝓝ˢ T.L] T.Φ ∧
      ∀ (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet)
        (hh : Continuous (h o₁ o₂)) (p : (r₃ o₁ o₂).surface.sites.sites),
        (T_tw.Φ ∘ ((r₃ o₁ o₂).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (T.Φ ∘ (r₃ o₁ o₂).surface.chart ∘ swarmNormalGauge (h o₁ o₂) hh ∘
            (r₃ o₁ o₂).surface.sites.outletChart p.1 .second 1) := by
  classical
  let Idx := Σ o₁ : r₁.Outlet, (r₂ o₁).Outlet
  let _ : Fintype Idx := Fintype.ofFinite Idx
  let t₃ (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) : Tower :=
    Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃))
  let t₂ (o₁ : r₁.Outlet) : Tower := Tower.attach (r₂ o₁) (t₃ o₁)
  have hT_eq' : T.tower = Tower.attach r₁ t₂ := hT_eq
  -- Helper: support of `T.tower` expressed explicitly in terms of `r₁, r₂, r₃`:
  have hAdm : (Tower.attach r₁ t₂).Admissible := by rw [← hT_eq']; exact T.admissible
  rcases hAdm with ⟨hAdm1, hBdy1, hDisj1, hPw1⟩
  have hst3_supp_eq (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) :
      (t₃ o₁ o₂).support = (r₃ o₁ o₂).support := by
    change (r₃ o₁ o₂).support ∪ ⋃ o₃, (g o₁ o₂ o₃).support = (r₃ o₁ o₂).support
    rw [union_eq_left]
    refine iUnion_subset fun o₃ => ?_
    have hg3 : SameBoundaryGerm (g o₁ o₂ o₃).chart ((r₃ o₁ o₂).outletCircle o₃).chart :=
      ((hAdm1 o₁).1 o₂).2.1 o₃
    rw [hg3.framedCircle_image_eq]
    exact ((r₃ o₁ o₂).tips o₃).trans (r₃ o₁ o₂).nostrict
  have hst3_int_eq (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) :
      (t₃ o₁ o₂).interiorSupport = (r₃ o₁ o₂).interiorSupport := by
    rw [Tower.interiorSupport, hst3_supp_eq o₁ o₂, (r₃ o₁ o₂).interiorSupport_eq]; rfl
  have hst3_sub_T (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) :
      (r₃ o₁ o₂).support ⊆ T.tower.support := by
    rw [hT_eq', ← hst3_supp_eq o₁ o₂]
    exact (Tower.child_subset (t₃ o₁) o₂).trans (Tower.child_subset t₂ o₁)
  -- For any `idx = ⟨o₁, o₂⟩`, define the compact rest `K_rest idx` containing `T.L`, `r₁.support`,
  -- all `(r₂ o₁').support`, and all OTHER `(r₃ o₁' o₂').support` (`⟨o₁', o₂'⟩ ≠ idx`):
  let K_rest (idx : Idx) : Set complexTwoSpace :=
    T.L ∪ r₁.support ∪ (⋃ o₁' : r₁.Outlet, (r₂ o₁').support) ∪
      (⋃ idx' : {j : Idx // j ≠ idx}, (r₃ idx'.1.1 idx'.1.2).support)
  have hKrest_cpt (idx : Idx) : IsCompact (K_rest idx) :=
    ((T.compactL.union r₁.compact_support).union
      (isCompact_iUnion fun o₁' => (r₂ o₁').compact_support)).union
      (isCompact_iUnion fun idx' => (r₃ idx'.1.1 idx'.1.2).compact_support)
  have hKrest_sub_T (idx : Idx) : K_rest idx ⊆ T.tower.support ∪ T.L := by
    refine union_subset (union_subset (union_subset subset_union_right ?_) ?_) ?_
    · rw [hT_eq']; exact (Tower.stage t₂).trans subset_union_left
    · refine iUnion_subset fun o₁' => ?_
      rw [hT_eq']
      exact ((Tower.stage (t₃ o₁')).trans (Tower.child_subset t₂ o₁')).trans subset_union_left
    · exact iUnion_subset fun idx' => (hst3_sub_T idx'.1.1 idx'.1.2).trans subset_union_left
  -- Prove `K_rest idx` is disjoint from `(r₃ idx.1 idx.2).interiorSupport` (hence from `surface.interiorImage \ caps`)!
  have hKrest_disj_int (idx : Idx) : Disjoint (K_rest idx) (r₃ idx.1 idx.2).interiorSupport := by
    rcases idx with ⟨o₁, o₂⟩
    have hInt3_in_kid1 : (r₃ o₁ o₂).interiorSupport ⊆ (t₂ o₁).interiorSupport := by
      have h1 : (r₃ o₁ o₂).interiorSupport ⊆ (t₂ o₁).support := by
        intro x hx
        have hxs : x ∈ (t₃ o₁ o₂).support := (hst3_supp_eq o₁ o₂).symm ▸ (r₃ o₁ o₂).nostrict hx
        exact Tower.child_subset (t₃ o₁) o₂ hxs
      intro x hx
      refine ⟨h1 hx, fun hxb => ?_⟩
      exact disjoint_left.mp ((hAdm1 o₁).2.2.1 o₂) ((hst3_int_eq o₁ o₂).symm ▸ hx) ((r₂ o₁).inlet_subset hxb)
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (hL_disj o₁ o₂) ?_) ?_) ?_
    · exact (hDisj1 o₁).symm.mono_right hInt3_in_kid1
    · refine disjoint_iUnion_left.mpr fun o₁' => ?_
      by_cases he : o₁' = o₁
      · subst he
        exact ((hAdm1 o₁').2.2.1 o₂).symm.mono_right ((hst3_int_eq o₁' o₂).symm ▸ Subset.rfl)
      · rw [Set.disjoint_left]
        intro x hx2 hx3
        by_cases hxb : x ∈ (r₂ o₁').surface.attachingBoundary.support
        · have hr1 : x ∈ r₁.support := by
            have hgb : SameBoundaryGerm (r₂ o₁').surface.attachingBoundary.chart (r₁.outletCircle o₁').chart :=
              hBdy1 o₁'
            rw [hgb.framedCircle_image_eq] at hxb
            exact ((r₁.tips o₁').trans r₁.nostrict) hxb
          exact disjoint_left.mp (hDisj1 o₁) (hInt3_in_kid1 hx3) hr1
        · have hx_int2 : x ∈ (t₂ o₁').interiorSupport :=
            Tower.stageInterior_subset (t₃ o₁') ((r₂ o₁').interiorSupport_eq.symm ▸ ⟨hx2, hxb⟩)
          exact disjoint_left.mp (hPw1 he) hx_int2 (hInt3_in_kid1 hx3)
    · refine disjoint_iUnion_left.mpr fun ⟨⟨o₁', o₂'⟩, hne⟩ => ?_
      rw [Set.disjoint_left]
      intro x hx3' hx3
      by_cases hxb : x ∈ (r₃ o₁' o₂').surface.attachingBoundary.support
      · have hr2 : x ∈ (r₂ o₁').support := by
          have hgb : SameBoundaryGerm (r₃ o₁' o₂').surface.attachingBoundary.chart ((r₂ o₁').outletCircle o₂').chart :=
            (hAdm1 o₁').2.1 o₂'
          rw [hgb.framedCircle_image_eq] at hxb
          exact (((r₂ o₁').tips o₂').trans (r₂ o₁').nostrict) hxb
        by_cases he : o₁' = o₁
        · subst he
          exact disjoint_left.mp ((hAdm1 o₁').2.2.1 o₂) ((hst3_int_eq o₁' o₂).symm ▸ hx3) hr2
        · by_cases hxb2 : x ∈ (r₂ o₁').surface.attachingBoundary.support
          · have hr1 : x ∈ r₁.support := by
              have hgb : SameBoundaryGerm (r₂ o₁').surface.attachingBoundary.chart (r₁.outletCircle o₁').chart :=
                hBdy1 o₁'
              rw [hgb.framedCircle_image_eq] at hxb2
              exact ((r₁.tips o₁').trans r₁.nostrict) hxb2
            exact disjoint_left.mp (hDisj1 o₁) (hInt3_in_kid1 hx3) hr1
          · exact disjoint_left.mp (hPw1 he)
              (Tower.stageInterior_subset (t₃ o₁') ((r₂ o₁').interiorSupport_eq.symm ▸ ⟨hr2, hxb2⟩))
              (hInt3_in_kid1 hx3)
      · have hx_int3' : x ∈ (r₃ o₁' o₂').interiorSupport :=
          (r₃ o₁' o₂').interiorSupport_eq.symm ▸ ⟨hx3', hxb⟩
        by_cases he : o₁' = o₁
        · subst he
          have ho₂ : o₂' ≠ o₂ := fun h2 => hne (by rw [h2])
          exact disjoint_left.mp ((hAdm1 o₁').2.2.2 ho₂)
            ((hst3_int_eq o₁' o₂').symm ▸ hx_int3') ((hst3_int_eq o₁' o₂).symm ▸ hx3)
        · have hx_in_kid1' : x ∈ (t₂ o₁').interiorSupport := by
            have hxs : x ∈ (t₃ o₁' o₂').support := (hst3_supp_eq o₁' o₂').symm ▸ (r₃ o₁' o₂').nostrict hx_int3'
            refine ⟨Tower.child_subset (t₃ o₁') o₂' hxs, fun hxb2 =>
              disjoint_left.mp ((hAdm1 o₁').2.2.1 o₂') ((hst3_int_eq o₁' o₂').symm ▸ hx_int3')
                ((r₂ o₁').inlet_subset hxb2)⟩
          exact disjoint_left.mp (hPw1 he) hx_in_kid1' (hInt3_in_kid1 hx3)
  -- Induct over `s : Finset Idx`, twisting one Stage-3 stage at a time while fixing all others on open neighborhoods!
  have hind (s : Finset Idx) :
      ∃ T_s : SwarmActualRerootedThreeLevel_ST N₀ N_sep k,
        T_s.tower = T.tower ∧
        T_s.L = T.L ∧
        T_s.innerBoundary = T.innerBoundary ∧
        T_s.collar.collarMap = T.collar.collarMap ∧
        T_s.W ⊆ T.W ∧
        T_s.Φ '' T_s.W ⊆ T.Φ '' T.W ∧
        EqOn T_s.Φ T.Φ (T.tower.support ∪ T.L) ∧
        T_s.Φ =ᶠ[𝓝ˢ T.L] T.Φ ∧
        (∀ idx : Idx, idx ∈ s →
          ∀ (hh : Continuous (h idx.1 idx.2)) (p : (r₃ idx.1 idx.2).surface.sites.sites),
            (T_s.Φ ∘ ((r₃ idx.1 idx.2).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
              (T.Φ ∘ (r₃ idx.1 idx.2).surface.chart ∘ swarmNormalGauge (h idx.1 idx.2) hh ∘
                (r₃ idx.1 idx.2).surface.sites.outletChart p.1 .second 1)) ∧
        (∀ idx : Idx, idx ∉ s → T_s.Φ =ᶠ[𝓝ˢ (r₃ idx.1 idx.2).support] T.Φ) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨T, rfl, rfl, rfl, rfl, Subset.rfl, Subset.rfl, eqOn_refl _ _, Filter.EventuallyEq.rfl,
        by simp, fun _ _ => Filter.EventuallyEq.rfl⟩
    | @insert idx s hidx ih =>
      obtain ⟨T_s, hTs_tw, hTs_L, hTs_ib, hTs_col, hTs_W, hTs_img, hTs_eq, hTs_L_germ, hTs_done, hTs_rem⟩ := ih
      have hSupp_sub_Ws : (r₃ idx.1 idx.2).support ⊆ T_s.W :=
        (hst3_sub_T idx.1 idx.2).trans (subset_union_left.trans (hTs_tw ▸ hTs_L ▸ T_s.base_sub))
      have hKrest_sub_Ws : K_rest idx ⊆ T_s.W :=
        (hKrest_sub_T idx).trans (hTs_tw ▸ hTs_L ▸ T_s.base_sub)
      have hDisj_s : Disjoint (K_rest idx)
          ((r₃ idx.1 idx.2).surface.interiorImage \
            ⋃ p ∈ (r₃ idx.1 idx.2).surface.sites.sites, ((r₃ idx.1 idx.2).cap p).image) :=
        (hKrest_disj_int idx).mono_right (sdiff_subset.trans subset_union_left)
      obtain ⟨W_tw, Ψ, Ψ_inv, hWtw_o, hWtw_sub, hSK_sub, hΨ_m, hΨi_m, hL, hR, hΨ_cd, hΨi_cd,
          hΨ_bij, hΨ_fix, hΨ_id_rest, _, _, hΨ_sec⟩ :=
        l4BodyPush_surfaceGauge_openDiffeo (r₃ idx.1 idx.2) (h idx.1 idx.2) (hsm idx.1 idx.2)
          (hbase idx.1 idx.2) (hfirst idx.1 idx.2) T_s.openW (hKrest_cpt idx)
          hSupp_sub_Ws hKrest_sub_Ws hDisj_s
      -- Notice `T.tower.support ∪ T.L ⊆ (r₃ idx.1 idx.2).support ∪ K_rest idx`!
      have hAll_sub : T.tower.support ∪ T.L ⊆ (r₃ idx.1 idx.2).support ∪ K_rest idx := by
        intro z hz
        rcases hz with hT | hL
        · rw [hT_eq', Tower.support] at hT
          rcases hT with h1 | h2
          · exact Or.inr (Or.inl (Or.inl (Or.inr h1)))
          · obtain ⟨o₁', ho₁'⟩ := mem_iUnion.mp h2
            change z ∈ (r₂ o₁').support ∪ ⋃ o₂', (t₃ o₁' o₂').support at ho₁'
            rcases ho₁' with h2' | h3'
            · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨o₁', h2'⟩)))
            · obtain ⟨o₂', ho₂'⟩ := mem_iUnion.mp h3'
              rw [hst3_supp_eq o₁' o₂'] at ho₂'
              by_cases he : (⟨o₁', o₂'⟩ : Idx) = idx
              · subst he; exact Or.inl ho₂'
              · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨⟨o₁', o₂'⟩, he⟩, ho₂'⟩))
        · exact Or.inr (Or.inl (Or.inl (Or.inl hL)))
      have hBase_sub_tw : T_s.tower.support ∪ T_s.L ⊆ W_tw := by
        rw [hTs_tw, hTs_L]; exact hAll_sub.trans hSK_sub
      have hFix_base : ∀ z ∈ T_s.tower.support ∪ T_s.L, Ψ z = z := fun z hz =>
        hΨ_fix z (hAll_sub (hTs_tw ▸ hTs_L ▸ hz))
      let T_next := l4BodyPush_precomp_rerootedThreeLevel T_s hWtw_o hWtw_sub hBase_sub_tw
        hΨ_m hΨi_m hL hR hΨ_cd hΨi_cd hΨ_bij hFix_base
      have hTnext_Φ : T_next.Φ = T_s.Φ ∘ Ψ := rfl
      have hL_sub_rest : T.L ⊆ K_rest idx :=
        subset_union_left.trans (subset_union_left.trans subset_union_left)
      have hOther_sub_rest : ∀ idx' : Idx, idx' ≠ idx → (r₃ idx'.1 idx'.2).support ⊆ K_rest idx :=
        fun idx' hne => (subset_iUnion (fun j : {j : Idx // j ≠ idx} => (r₃ j.1.1 j.1.2).support)
          ⟨idx', hne⟩).trans subset_union_right
      have hTnext_eq_Ts_on_rest : T_next.Φ =ᶠ[𝓝ˢ (K_rest idx)] T_s.Φ := by
        rw [hTnext_Φ]
        exact hΨ_id_rest.fun_comp T_s.Φ
      refine ⟨T_next, hTs_tw, hTs_L, hTs_ib, hTs_col, hWtw_sub.trans hTs_W,
        (by
          change (T_s.Φ ∘ Ψ) '' W_tw ⊆ T.Φ '' T.W
          have hΨimg : Ψ '' W_tw = W_tw := by
            ext y; constructor
            · rintro ⟨x, hx, rfl⟩; exact hΨ_m hx
            · intro hy; exact ⟨Ψ_inv y, hΨi_m hy, hR hy⟩
          rw [image_comp, hΨimg]
          exact (image_mono hWtw_sub).trans hTs_img),
        fun z hz => by
          rw [hTnext_Φ, comp_apply, hΨ_fix z (hAll_sub hz)]
          exact hTs_eq hz,
        (hTnext_eq_Ts_on_rest.filter_mono (nhdsSet_mono hL_sub_rest)).trans hTs_L_germ,
        ?_, ?_⟩
      · intro j hj hh' p
        have hSurf_sub_r3 (j' : Idx) : (r₃ j'.1 j'.2).surface.image ⊆ (r₃ j'.1 j'.2).support := by
          rw [(r₃ j'.1 j'.2).support_eq_caps_union rfl]; exact subset_union_left
        rcases Finset.mem_insert.mp hj with hj_eq | hjs
        · -- `j = idx`: `T_s.Φ =ᶠ T.Φ` near `(r₃ idx.1 idx.2).support`!
          subst j
          have hgerm_s := hTs_rem idx hidx
          have hsec := hΨ_sec hh' p
          have hT_comp : (T_s.Φ ∘ ((r₃ idx.1 idx.2).surface.chart ∘ swarmNormalGauge (h idx.1 idx.2) hh' ∘
              (r₃ idx.1 idx.2).surface.sites.outletChart p.1 .second 1)) =ᶠ[𝓝ˢ attachingCircle]
              (T.Φ ∘ ((r₃ idx.1 idx.2).surface.chart ∘ swarmNormalGauge (h idx.1 idx.2) hh' ∘
                (r₃ idx.1 idx.2).surface.sites.outletChart p.1 .second 1)) := by
            rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
            rintro _ ⟨u, rfl⟩
            have hpt_supp : ((r₃ idx.1 idx.2).surface.chart ∘ swarmNormalGauge (h idx.1 idx.2) hh' ∘
                (r₃ idx.1 idx.2).surface.sites.outletChart p.1 .second 1) (circleInPlane u) ∈
                (r₃ idx.1 idx.2).support := by
              simp only [comp_apply, HandleSites.outletChart_on_circle, swarmNormalGauge_zero]
              exact hSurf_sub_r3 idx
                ((r₃ idx.1 idx.2).surface.image_eq ▸
                  ⟨(_, 0), ⟨((r₃ idx.1 idx.2).surface.sites.axisCircles_subset_interior
                    ((r₃ idx.1 idx.2).surface.sites.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩, rfl⟩)
            have hcont_at : ContinuousAt
                ((r₃ idx.1 idx.2).surface.chart ∘ swarmNormalGauge (h idx.1 idx.2) hh' ∘
                  (r₃ idx.1 idx.2).surface.sites.outletChart p.1 .second 1) (circleInPlane u) := by
              have h1 := (((r₃ idx.1 idx.2).surface.sites.outletChart_diffeoOn .second p.2
                (fun x => SmoothAt.const x (1 : unitCircle))).localDiffeoAt _ (circleInPlane_attachingCircle u)).smoothAt.continuousAt
              have h2 : ContinuousAt (swarmNormalGauge (h idx.1 idx.2) hh')
                  ((r₃ idx.1 idx.2).surface.sites.outletChart p.1 .second 1 (circleInPlane u)) :=
                (swarmNormalGauge (h idx.1 idx.2) hh').continuous.continuousAt
              have h3 : ContinuousAt (r₃ idx.1 idx.2).surface.chart
                  (swarmNormalGauge (h idx.1 idx.2) hh'
                    ((r₃ idx.1 idx.2).surface.sites.outletChart p.1 .second 1 (circleInPlane u))) :=
                ((r₃ idx.1 idx.2).surface.diffeoOn.localDiffeoAt _ (by
                  rw [HandleSites.outletChart_on_circle, swarmNormalGauge_zero]
                  exact ⟨((r₃ idx.1 idx.2).surface.sites.axisCircles_subset_interior
                    ((r₃ idx.1 idx.2).surface.sites.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩)).smoothAt.continuousAt
              exact (h3.comp h2).comp h1
            exact (hgerm_s.filter_mono (nhds_le_nhdsSet hpt_supp)).comp_tendsto hcont_at
          exact (hsec.fun_comp T_s.Φ).trans hT_comp
        · -- `j ∈ s`, so `j ≠ idx`: `T_next.Φ =ᶠ T_s.Φ` near `(r₃ j.1 j.2).support`!
          have hjne : j ≠ idx := fun he => hidx (he ▸ hjs)
          have hgerm_j : T_next.Φ =ᶠ[𝓝ˢ (r₃ j.1 j.2).support] T_s.Φ :=
            hTnext_eq_Ts_on_rest.filter_mono (nhdsSet_mono (hOther_sub_rest j hjne))
          have hcomp_j : (T_next.Φ ∘ ((r₃ j.1 j.2).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
              (T_s.Φ ∘ ((r₃ j.1 j.2).surface.outgoingBoundary (p, .second)).chart) := by
            rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
            rintro _ ⟨u, rfl⟩
            have hpt : ((r₃ j.1 j.2).surface.outgoingBoundary (p, .second)).chart (circleInPlane u) ∈
                (r₃ j.1 j.2).support :=
              hSurf_sub_r3 j
                (((r₃ j.1 j.2).surface.outgoingBoundary_subset_interior (p, .second)
                  (mem_image_of_mem _ (circleInPlane_attachingCircle u))).1)
            have hcont_at : ContinuousAt
                ((r₃ j.1 j.2).surface.outgoingBoundary (p, .second)).chart (circleInPlane u) :=
              (((r₃ j.1 j.2).surface.outgoingBoundary (p, .second)).diffeoOn.localDiffeoAt _
                (circleInPlane_attachingCircle u)).smoothAt.continuousAt
            exact (hgerm_j.filter_mono (nhds_le_nhdsSet hpt)).comp_tendsto hcont_at
          exact hcomp_j.trans (hTs_done j hjs hh' p)
      · intro j hj
        have hjne : j ≠ idx := fun he => hj (Finset.mem_insert.mpr (Or.inl he))
        have hjns : j ∉ s := fun hs => hj (Finset.mem_insert.mpr (Or.inr hs))
        exact (hTnext_eq_Ts_on_rest.filter_mono (nhdsSet_mono (hOther_sub_rest j hjne))).trans
          (hTs_rem j hjns)
  obtain ⟨T_tw, h1, h2, h3a, h3b, h4, h5, h6, h7, h8, _⟩ := hind Finset.univ
  exact ⟨T_tw, h1, h2, h3a, h3b, h4, h5, h6, h7, fun o₁ o₂ hh p => h8 ⟨o₁, o₂⟩ (Finset.mem_univ _) hh p⟩

/-- Direct specialization combining `l4Disk_parentGauge_twist_stage3_chart` with
`l4BodyPush_twist_rerootedThreeLevel_stage3`: cancels arbitrary oriented invertible normal-plane
transition loops `A` on EVERY Stage-3 `.second` outlet of `T` simultaneously! -/
theorem l4BodyPush_twist_rerootedThreeLevel_cancelFrames
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (r₁ : TowerStage .uncapped)
    (r₂ : r₁.Outlet → TowerStage .uncapped)
    (r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped)
    (g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle)
    (hT_eq : T.tower = Tower.attach r₁ (fun o₁ =>
      Tower.attach (r₂ o₁) (fun o₂ =>
        Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))))
    (hL_disj : ∀ o₁ o₂, Disjoint T.L (r₃ o₁ o₂).interiorSupport)
    (A : ∀ o₁, (r₂ o₁).Outlet → ScaledDisk → unitCircle → ℂ →L[ℝ] ℂ)
    (hA : ∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites, Continuous (A o₁ o₂ p))
    (hi : ∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites, ∀ x, (A o₁ o₂ p x).IsInvertible)
    (hpos : ∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites, ∀ x, detSign (A o₁ o₂ p x) = 1) :
    ∃ (T_tw : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (h : ∀ o₁ o₂, (r₃ o₁ o₂).surface.sites.ambientSurface → unitCircle)
      (hh : ∀ o₁ o₂, Continuous (h o₁ o₂)),
      T_tw.tower = T.tower ∧
      T_tw.L = T.L ∧
      T_tw.innerBoundary = T.innerBoundary ∧
      T_tw.collar.collarMap = T.collar.collarMap ∧
      T_tw.W ⊆ T.W ∧
      T_tw.Φ '' T_tw.W ⊆ T.Φ '' T.W ∧
      EqOn T_tw.Φ T.Φ (T.tower.support ∪ T.L) ∧
      T_tw.Φ =ᶠ[𝓝ˢ T.L] T.Φ ∧
      (∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites,
        HomotopicOn (fun x => A o₁ o₂ p x ∘L planeRotation
          (h o₁ o₂ ((r₃ o₁ o₂).surface.sites.generatingCircle p .second x)))
          (fun _ => 1) univ (isomorphismLocus ℂ ℂ)) ∧
      (∀ o₁ o₂ (p : (r₃ o₁ o₂).surface.sites.sites),
        (T_tw.Φ ∘ ((r₃ o₁ o₂).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (T.Φ ∘ (r₃ o₁ o₂).surface.chart ∘ swarmNormalGauge (h o₁ o₂) (hh o₁ o₂) ∘
            (r₃ o₁ o₂).surface.sites.outletChart p.1 .second 1)) := by
  classical
  have hcancel_stage (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet) :=
    l4Disk_parentGauge_twist_stage3_chart (M := ℂ) (r₃ o₁ o₂).surface.sites (A o₁ o₂)
      (hA o₁ o₂) (hi o₁ o₂) (hpos o₁ o₂)
  choose h hh hsm hcancel _ _ hbase_g hfirst_g using hcancel_stage
  have hbase (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet)
      (v : _) (hv : v ∈ (r₃ o₁ o₂).surface.sites.sphereChartSource) :
      h o₁ o₂ =ᶠ[𝓝 ((r₃ o₁ o₂).surface.sites.sphereInclusion v)] (fun _ => 1) := by
    have hev := (hbase_g o₁ o₂ Prod.snd v hv (1 : ℂ)).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hev] with x hx
    change (h o₁ o₂ x).1 * (1 : ℂ) = 1 at hx
    rw [mul_one] at hx
    exact Subtype.ext hx
  have hfirst (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet)
      (p : ScaledDisk) (hp : p ∈ (r₃ o₁ o₂).surface.sites.sites) (x : unitCircle) :
      h o₁ o₂ =ᶠ[𝓝 ((r₃ o₁ o₂).surface.sites.generatingCircle p .first x)] (fun _ => 1) := by
    have hev := (hfirst_g o₁ o₂ Prod.snd p hp x (1 : ℂ)).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hev] with y hy
    change (h o₁ o₂ y).1 * (1 : ℂ) = 1 at hy
    rw [mul_one] at hy
    exact Subtype.ext hy
  obtain ⟨T_tw, h1, h2, h3a, h3b, h4, h5, h6, h7, h8⟩ :=
    l4BodyPush_twist_rerootedThreeLevel_stage3 T r₁ r₂ r₃ g hT_eq hL_disj h hsm hbase hfirst
  exact ⟨T_tw, h, hh, h1, h2, h3a, h3b, h4, h5, h6, h7, hcancel, fun o₁ o₂ p => h8 o₁ o₂ (hh o₁ o₂) p⟩

end ThreeLevelParentGauge

#print axioms l4BodyPush_localizedCirclePow_homotopic
#print axioms l4BodyPush_stage3_handleGauge
#print axioms l4BodyPush_surfaceGauge_openDiffeo
#print axioms l4BodyPush_twist_rerootedThreeLevel_stage3
#print axioms l4BodyPush_twist_rerootedThreeLevel_cancelFrames

end Poincare4DModern.Core
