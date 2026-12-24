/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_06A_BPartnerDockWithSeamAndFormula4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame — Group A1: B-Partner Docks, Wedge Clearances, Self-Hit Boundary Guard & Rooms
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA1_BPartnerDockAndWedgeRooms4D`)

Compact (`≤ 30 KB`), zero-overlap Group A1 helper module directly feeding `SwFinal_GroupA`,
`SwFinal_GroupA0`, `SwFinal_GroupA2`, and `SwFinal_01` on any `SwV3BSub32Canonical04AGood` instance:

1. **`swFinalGroupA1_parB_index_and_bdry_eq`**:
   Proves `hpar_of`, `hFinTor`, and the exact attaching-boundary identification
   `(s2bParBdry (Sel.partner p.1.1 p.1.2).1).map q = (S1.t (tor_B p).1).torusMap (tor_B p).2 (torusBasisBMap q)`
   linking `SwMultiGlue_06A`'s `U_entry` directly to `Sub24Seal_10`'s `hW_mem`.
2. **`swFinalGroupA1_parB_wedge_clear_canonical04A_obs`**:
   Proves closedness of static obstacles, `swFinalTopAll`, `ThinDonorAll`, and non-partner cap cores,
   and proves every compact B-partner wedge `swV3BGlue07TorusWedgeB` clears all of them plus every
   A-partner wedge `swAlphaBody08TorusWedgeA` (even on the exact same torus `(k, j)`!).
3. **`swFinalGroupA1_parB_preEntry_open_hit`**:
   Automatic `SwMultiGlue_05.hPre_entry` (branch 3) open-ball witness by continuity at `u₀` + open
   image of `Φ_sub`.
4. **`swFinalGroupA1_parB_dock_selfHit_basisB_wallClear`**:
   Fixes the B-partner side of `#468` Catch #1 for self-crossings `y p = x.1`: on `U_sub`, every
   point satisfying `(3/8 ≤ |z 1| ≤ 5/8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1/2)` strictly avoids
   `(S1.t k).torusMap j '' Set.range torusBasisBMap`.
5. **`swFinalGroupA1_canonical04A_simultaneous_parB_docks_in_rooms`**:
   1-stop master call wiring `hFull`, `h04A`, `Sub24Seal_10`'s monotone `(t_p, lam)`, and arbitrary
   open rooms `W_room p ⊇ swV3BGlue07TorusWedgeB` through `SwMultiGlue_06A` directly into `SwFinal_01`
   with full obstacle clearance, top-cap avoidance, self-hit boundary wall-clearance, and exact
   `s2bParBdry` membership in `U_entry p`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

private lemma swFinalGroupA1_isOpen_image
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {U V : Set Euc4} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro m ⟨z₀, hz₀V, rfl⟩
  have hz₀U : z₀ ∈ U := hVU hz₀V
  let c := chartAt Euc4 (f z₀)
  have hcd : ContDiffAt ℝ ∞ (c ∘ f) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀
        (hf_cd.contMDiffAt (hU.mem_nhds hz₀U)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (c ∘ f) z₀).toLinearMap (hf_bij z₀ hz₀U)).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (c ∘ f) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (c ∘ f) z₀ := by ext v; rfl
    rw [hL]; exact hcd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hstrict.toOpenPartialHomeomorph (c ∘ f)
  let W₀ : Set Euc4 := (U ∩ f ⁻¹' c.source) ∩ (V ∩ ph.source)
  have hW₀_open : IsOpen W₀ :=
    (hf_cd.continuousOn.isOpen_inter_preimage hU c.open_source).inter (hV.inter ph.open_source)
  have hz₀W : z₀ ∈ W₀ := ⟨⟨hz₀U, mem_chart_source Euc4 _⟩, ⟨hz₀V, hstrict.mem_toOpenPartialHomeomorph_source⟩⟩
  let T : Set Euc4 := ph.target ∩ ph.symm ⁻¹' W₀
  have hT_open : IsOpen T := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW₀_open
  have hT_mem : c (f z₀) ∈ T :=
    ⟨ph.map_source hstrict.mem_toOpenPartialHomeomorph_source, by
      show ph.symm (ph z₀) ∈ W₀; rw [ph.left_inv hstrict.mem_toOpenPartialHomeomorph_source]; exact hz₀W⟩
  let N : Set M := c.source ∩ c ⁻¹' T
  have hN_open : IsOpen N := c.continuousOn.isOpen_inter_preimage c.open_source hT_open
  refine Filter.mem_of_superset (hN_open.mem_nhds ⟨mem_chart_source Euc4 _, hT_mem⟩) fun x hx => ?_
  have hwW : ph.symm (c x) ∈ W₀ := hx.2.2
  have hcx : c (f (ph.symm (c x))) = c x := ph.right_inv hx.2.1
  exact ⟨ph.symm (c x), hwW.2.1, c.injOn hwW.1.2 hx.1 hcx⟩

private lemma swFinalGroupA1_rot_inj_lt_two_pi {u₀ : Euc 2} (hu : ‖u₀‖ = 1) {a b : ℝ}
    (hab : |a - b| < 2 * Real.pi) (hEq : rotAngle2D a u₀ = rotAngle2D b u₀) : a = b := by
  have hadd : ∀ s t : ℝ, rotAngle2D s (rotAngle2D t u₀) = rotAngle2D (s + t) u₀ := fun s t => by
    ext i; fin_cases i
    · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
    · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
  have hsub : rotAngle2D (a - b) u₀ = u₀ := by
    have h := congrArg (rotAngle2D (-b)) hEq
    rw [hadd, hadd, neg_add_cancel] at h
    have h0 : rotAngle2D 0 u₀ = u₀ := by ext i; fin_cases i <;> simp [rotAngle2D]
    rwa [h0, neg_add_eq_sub] at h
  have hcos : Real.cos (a - b) = 1 := by
    have h1 := congrArg (fun v : Euc 2 => ⟪u₀, v⟫) hsub
    have h2 : ⟪u₀, rotAngle2D (a - b) u₀⟫ = Real.cos (a - b) * ‖u₀‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fin.sum_univ_two, rotAngle2D, Real.norm_eq_abs, sq_abs]; ring
    rw [h2, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1; exact h1
  have hzero : ∀ x : ℝ, 0 ≤ x → x < 2 * Real.pi → Real.cos x = 1 → x = 0 := by
    intro x hx0 hx2pi hcx
    by_contra hxne
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxne)
    by_cases hpi : x ≤ Real.pi
    · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0, hpi⟩ hxpos
      rw [Real.cos_zero, hcx] at hlt; linarith
    · push Not at hpi
      have hu0 : 0 < 2 * Real.pi - x := by linarith
      have hupi : 2 * Real.pi - x ≤ Real.pi := by linarith
      have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0.le, hupi⟩ hu0
      have hcos2 : Real.cos (2 * Real.pi - x) = Real.cos x := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [Real.cos_zero, hcos2, hcx] at hlt; linarith
  have hab0 : a - b = 0 := by
    by_cases h0 : 0 ≤ a - b
    · exact hzero (a - b) h0 (by rwa [abs_of_nonneg h0] at hab) hcos
    · push Not at h0
      have hneg := hzero (-(a - b)) (by linarith) (by rwa [abs_of_neg h0] at hab) (by rwa [Real.cos_neg])
      linarith
  linarith

section GroupA1BPartnerRooms

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: B-Partner Crossing Index, Torus Projection & Obstacle Definitions -/

/-- Index type of all crossings `p : S2BPuncIdx Sel` whose partner lies on a Stage-1 B-basis handle. -/
def swFinalGroupA1ParBIdx
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) : Type :=
  {p : S2BPuncIdx Sel // (Sel.partner p.1 p.2).1.2.1.isLeft = false}

/-- Stage-1 torus `(k, j)` associated to a B-partner crossing `p : swFinalGroupA1ParBIdx Sel`. -/
def swFinalGroupA1ParBTorus
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (p : swFinalGroupA1ParBIdx Sel) :
    Σ k : Qv.Q.S.κ, Fin (S1.C k).g :=
  ⟨(Sel.partner p.1.1 p.1.2).1.1,
    (Sum.elim id id (Sel.partner p.1.1 p.1.2).1.2.1).cast (sep.hG_eq (Sel.partner p.1.1 p.1.2).1.1)⟩

/-- Static Stage-1 obstacle around base `k` disjoint from every torus handle `(S1.t k).torusMap j`. -/
def swFinalGroupA1ParBStaticObs
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (S1.T m.1).stage.toThickened.thickening) ∪
    ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, Set.range (Qv.Q.S.outerCollar m.1).collarMap)

/-- Union of all thinned `d = 1/2` two-bank donor tori across `Bool × S2BPuncIdx Sel`. -/
abbrev swFinalGroupA1ThinDonorAll
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) : Set M :=
  ⋃ i : Bool × S2BPuncIdx Sel, swFinalThinDonor R i

/-! ## Section 2: Private Geometric Helpers -/

private lemma swFinalGroupA1_wedgeB_sub_model {t_p lam : ℝ}
    (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ)) (hlam1 : lam ≤ 1) :
    swV3BGlue06TorusDockBModel t_p ''
        {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆
      modelPuncturedTorus4D := by
  rintro _ ⟨z, hz, rfl⟩
  let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let φ : BoundaryS1 := ⟨rotAngle2D (t_p + z 0) torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
  let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(z 2), z 3], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2), norm_nonneg (euc4SndCLM z), hz.2.2]⟩
  refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
  have ht_lo : -(3 / 2 : ℝ) ≤ t_p + z 0 := by linarith [(abs_le.mp hz.1).1]
  have ht_hi : t_p + z 0 ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hz.1).2]
  have hsin_le : Real.sin (t_p + z 0) ≤ -Real.sin (1 / 2) := by
    rw [← Real.sin_neg]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ ht_hi
  have hsin_lb : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num)
  have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
  rw [Fin.sum_univ_two] at hsq
  have h1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t_p + z 0) := by simp [φ, rotAngle2D, torusBaseE0]
  rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
  nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖, sq_nonneg (((φ : Euc 2) - torusBaseE0) 0)]

private lemma swFinalGroupA1_parBdry_eq
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : attachingRegion) :
    let j : Fin (S1.C x.1).g := (Sum.elim id id x.2.1).cast (sep.hG_eq x.1)
    (s2bParBdry x).map q =
      (S1.t x.1).torusMap j (if x.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) := by
  rcases x with ⟨k, ⟨s, hp⟩⟩
  obtain ⟨hG, _, hA, hB⟩ := S1.stage1_basis_props k
  cases s with
  | inl j₀ =>
    have hcast : (j₀.cast (sep.hG_eq k)).cast hG.symm = j₀ := Fin.ext rfl
    simpa [s2bParBdry, hcast] using hA (j₀.cast (sep.hG_eq k)) q
  | inr j₀ =>
    have hcast : (j₀.cast (sep.hG_eq k)).cast hG.symm = j₀ := Fin.ext rfl
    simpa [s2bParBdry, hcast] using hB (j₀.cast (sep.hG_eq k)) q

private lemma swFinalGroupA1_basisMap_mem_model (isA : Bool) (q : attachingRegion) :
    (if isA then torusBasisAMap q else torusBasisBMap q) ∈ modelPuncturedTorus4D := by
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hcos : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)
    have h2 : ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      nlinarith [abs_nonneg ((q.1.2 : Euc 2) 0), hq0]
    linarith
  cases isA
  · let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    let φ : BoundaryS1 := ⟨q.1.1.1, q.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩
    refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
    have h0 : ((θ : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) - 1 := by
      simp [θ, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖(φ : Euc 2) - torusBaseE0‖, sq_nonneg (((θ : Euc 2) - torusBaseE0) 1)]
  · let θ : BoundaryS1 := ⟨q.1.1.1, q.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩
    refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
    have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) - 1 := by
      simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖, sq_nonneg (((φ : Euc 2) - torusBaseE0) 1)]

/-! ## Section 3: Main Group A1 Theorems -/

/-- **Theorem 1 (`swFinalGroupA1_parB_index_and_bdry_eq`)**:
Discharges `hpar_of`, `hFinTor`, and exact `(s2bParBdry (Sel.partner p.1.1 p.1.2).1).map q =
(S1.t (tor_B p).1).torusMap (tor_B p).2 (torusBasisBMap q)` for ALL `p : swFinalGroupA1ParBIdx Sel`. -/
theorem swFinalGroupA1_parB_index_and_bdry_eq
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) :
    (∀ p : swFinalGroupA1ParBIdx Sel,
      S1.isParTorus (swFinalGroupA1ParBTorus Sel p).1 (swFinalGroupA1ParBTorus Sel p).2) ∧
    (∀ t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g, {p : swFinalGroupA1ParBIdx Sel | swFinalGroupA1ParBTorus Sel p = t}.Finite) ∧
    (∀ (p : swFinalGroupA1ParBIdx Sel) (q : attachingRegion),
      (s2bParBdry (Sel.partner p.1.1 p.1.2).1).map q =
        (S1.t (swFinalGroupA1ParBTorus Sel p).1).torusMap (swFinalGroupA1ParBTorus Sel p).2 (torusBasisBMap q)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hgen : ∀ (y_p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), y_p.2.1.isLeft = false →
        S1.isParTorus y_p.1 ((Sum.elim id id y_p.2.1).cast (sep.hG_eq y_p.1)) := by
      rintro ⟨k_p, ⟨s_p, hp_p⟩⟩ hR
      cases s_p with
      | inl _ => cases hR
      | inr _ => exact hp_p
    exact hgen (Sel.partner p.1.1 p.1.2).1 p.2
  · intro t
    by_cases hpar : S1.isParTorus t.1 t.2
    · let j_t : Fin (S1.T t.1).stage.toThickened.genus := t.2.cast (sep.hG_eq t.1).symm
      let y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
        ⟨t.1, ⟨Sum.inr j_t, by simpa [j_t] using hpar⟩⟩
      let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      let _ : CompactSpace StandardHandle := instCompactSpaceProd
      have hMeet_fin : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
          (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty}.Finite := by
        have hK_cpt : IsCompact (Set.range (G.C y₀).disc.framing) :=
          isCompact_range (G.C y₀).disc.framing.continuous
        choose U hUx hUfin using G.lf
        obtain ⟨s_cov, _, hs_sub⟩ := hK_cpt.elim_nhds_subcover U (fun m _ => hUx m)
        have hSub : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
            (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty} ⊆
            ⋃ m ∈ s_cov, {x | (Set.range (G.C x).disc.framing ∩ U m).Nonempty} := by
          rintro x ⟨z, hzx, hzy⟩
          rcases Set.mem_iUnion₂.mp (hs_sub hzy) with ⟨m, hm, hzm⟩
          exact Set.mem_iUnion₂.mpr ⟨m, hm, z, hzx, hzm⟩
        exact (s_cov.finite_toSet.biUnion fun m _ => hUfin m).subset hSub
      let S_all : Set (S2BPuncIdx Sel) :=
        ⋃ x ∈ {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
            (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty},
          (fun u : Sel.P x => (⟨x, u⟩ : S2BPuncIdx Sel)) '' Set.univ
      have hSall_fin : S_all.Finite := hMeet_fin.biUnion fun x _ => Set.finite_univ.image _
      refine (hSall_fin.preimage (Subtype.val_injective.injOn)).subset fun p hp => ?_
      have hy_eq : (Sel.partner p.1.1 p.1.2).1 = y₀ := by
        have hgen : ∀ (y_p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
            (⟨y_p.1, (Sum.elim id id y_p.2.1).cast (sep.hG_eq y_p.1)⟩ : Σ k, Fin (S1.C k).g) = t →
            y_p.2.1.isLeft = false → y_p = y₀ := by
          rintro ⟨k_p, ⟨s_p, hp_p⟩⟩ ht_eq hR
          cases s_p with
          | inl _ => cases hR
          | inr j_p =>
            rcases t with ⟨k_t, j_t'⟩
            dsimp only [Sum.elim_inr, id_eq] at ht_eq
            cases ht_eq
            exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [y₀, j_t])))
        exact hgen (Sel.partner p.1.1 p.1.2).1 hp p.2
      refine Set.mem_biUnion ?_ ⟨p.1.2, Set.mem_univ _, rfl⟩
      refine ⟨(G.C p.1.1).disc.core p.1.2.1, (G.C p.1.1).disc.range_core_subset ⟨p.1.2, rfl⟩, ?_⟩
      rw [Sel.partner_hit p.1.1 p.1.2, hy_eq]
      exact (G.C y₀).disc.range_core_subset ⟨(Sel.partner p.1.1 p.1.2).2, rfl⟩
    · have hEmp : {p : swFinalGroupA1ParBIdx Sel | swFinalGroupA1ParBTorus Sel p = t} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hp
        have hgen : ∀ (y_p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
            (⟨y_p.1, (Sum.elim id id y_p.2.1).cast (sep.hG_eq y_p.1)⟩ : Σ k, Fin (S1.C k).g) = t →
            y_p.2.1.isLeft = false → False := by
          rintro ⟨k_p, ⟨s_p, hp_p⟩⟩ ht_eq hR
          cases s_p with
          | inl _ => cases hR
          | inr _ => dsimp only [Sum.elim_inr, id_eq] at ht_eq; rw [← ht_eq] at hpar; exact hpar hp_p
        exact hgen (Sel.partner p.1.1 p.1.2).1 hp p.2
      rw [hEmp]; exact Set.finite_empty
  · intro p q
    have h := swFinalGroupA1_parBdry_eq (oc := oc) (sep := sep) (Sel.partner p.1.1 p.1.2).1 q
    rw [p.2] at h; exact h

/-- **Theorem 2 (`swFinalGroupA1_parB_wedge_clear_canonical04A_obs`)**:
On any `SwV3BSub32Canonical04AGood` instance, every B-partner compact wedge `swV3BGlue07TorusWedgeB`
clears static Stage-1 obstacles, `swFinalTopAll`, `swFinalGroupA1ThinDonorAll`, every non-partner
cap core `Set.range (G.C z).disc.core` (`z ≠ y p`), every non-partner boundary `s2bParBdry x`
(`x ≠ y p`), and every A-partner wedge `swAlphaBody08TorusWedgeA`! -/
theorem swFinalGroupA1_parB_wedge_clear_canonical04A_obs
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    (∀ k : Qv.Q.S.κ, IsClosed (swFinalGroupA1ParBStaticObs Qv hLift S1 k)) ∧
    IsClosed (swFinalTopAll CA_ext CB_ext) ∧
    IsClosed (swFinalGroupA1ThinDonorAll R) ∧
    (∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      IsClosed (⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ y},
        Set.range (G.C z.1).disc.core)) ∧
    (∀ (p : swFinalGroupA1ParBIdx Sel) {t_p lam : ℝ},
      -(5 / 4 : ℝ) ≤ t_p → t_p ≤ -(3 / 4 : ℝ) → lam ≤ 1 →
      let k := (swFinalGroupA1ParBTorus Sel p).1
      let j := (swFinalGroupA1ParBTorus Sel p).2
      let K_B := swV3BGlue07TorusWedgeB Qv hLift S1 k j t_p lam
      Disjoint K_B (swFinalGroupA1ParBStaticObs Qv hLift S1 k) ∧
      Disjoint K_B (swFinalTopAll CA_ext CB_ext) ∧
      Disjoint K_B (swFinalGroupA1ThinDonorAll R) ∧
      (∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        z ≠ (Sel.partner p.1.1 p.1.2).1 → Disjoint K_B (Set.range (G.C z).disc.core)) ∧
      (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        x ≠ (Sel.partner p.1.1 p.1.2).1 → Disjoint K_B (Set.range (s2bParBdry x).map)) ∧
      (∀ t_A lam_A : ℝ, Disjoint K_B (swAlphaBody08TorusWedgeA Qv hLift S1 k j t_A lam_A))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnn_cpt : IsCompact outerCollarAnnulus :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cpt
  have hStat_cl (k : Qv.Q.S.κ) : IsClosed (swFinalGroupA1ParBStaticObs Qv hLift S1 k) :=
    (((Qv.Q.S.isClosed_obstacleW.union
      (((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
        fun m => (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed)).union
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed).union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun m => (isCompact_range (Qv.Q.S.outerCollar m.1).isEmbedding.continuous).isClosed))
  obtain ⟨hTop_cl, hTop_clear⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  have hD_sub_full (i : Bool × S2BPuncIdx Sel) :
      swFinalThinDonor R i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨torusNormalScale (1 / 2) w,
      modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hw), rfl⟩
  have hDall_cl : IsClosed (swFinalGroupA1ThinDonorAll R) :=
    (h04A.hR_lf.subset hD_sub_full).isClosed_iUnion fun i =>
      (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((R i.1).torus i.2).htor_cd.continuousOn.comp
          ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
          fun _ hz => ((R i.1).torus i.2).htor_dom_full
            (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed
  have hOther_cl (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      IsClosed (⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ y},
        Set.range (G.C z.1).disc.core) :=
    ((G.lf.comp_injective Subtype.val_injective).subset fun z => (G.C z.1).disc.range_core_subset).isClosed_iUnion
      fun z => (isCompact_range (G.C z.1).disc.core.continuous).isClosed
  refine ⟨hStat_cl, hTop_cl, hDall_cl, hOther_cl, ?_⟩
  intro p t_p lam htp_lo htp_hi hlam1 k j K_B
  have hKB_sub_tor : K_B ⊆ (S1.t k).torusMap j '' modelPuncturedTorus4D :=
    Set.image_mono (swFinalGroupA1_wedgeB_sub_model htp_lo htp_hi hlam1)
  have hTor_sub_T : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq k]
    exact (Set.subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right
  have hKB_sub_T : K_B ⊆ (S1.T k).stage.toThickened.thickening := hKB_sub_tor.trans hTor_sub_T
  have hKB_stat : Disjoint K_B (swFinalGroupA1ParBStaticObs Qv hLift S1 k) := by
    apply Disjoint.mono_left hKB_sub_tor
    unfold swFinalGroupA1ParBStaticObs
    refine ((((S1.t k).htor_K j).union_right
      (Set.disjoint_iUnion_right.mpr fun (m : {m : Qv.Q.S.κ // m ≠ k}) =>
        (S1.stage1_pw m.2.symm).mono_left hTor_sub_T)).union_right
      (S1.torus_own_collar k j)).union_right
      (Set.disjoint_iUnion_right.mpr fun (m : {m : Qv.Q.S.κ // m ≠ k}) =>
        S1.torus_foreign_collar k m.1 m.2.symm j)
  have hKB_top : Disjoint K_B (swFinalTopAll CA_ext CB_ext) :=
    ((swV3BSub32_04B_staticObs_unpack S1 (hTop_clear.mono_right subset_union_left)).1 k).symm.mono_left hKB_sub_T
  have hKB_D : Disjoint K_B (swFinalGroupA1ThinDonorAll R) :=
    Set.disjoint_iUnion_right.mpr fun i =>
      ((swV3BSub32_04B_staticObs_unpack S1 (h04A.hDon i).2.2.2.2.2.1).1 k).symm.mono_left hKB_sub_T
  have hKB_bdry (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (hne : x ≠ (Sel.partner p.1.1 p.1.2).1) : Disjoint K_B (Set.range (s2bParBdry x).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨zB, hzB, rfl⟩, rfl⟩ ⟨q, hqEq⟩
    rw [swFinalGroupA1_parBdry_eq (oc := oc) (sep := sep) x q] at hqEq
    let j_x : Fin (S1.C x.1).g := (Sum.elim id id x.2.1).cast (sep.hG_eq x.1)
    by_cases hkx : x.1 = k
    · rcases x with ⟨k_x, ⟨s_x, hp_x⟩⟩
      dsimp only at hkx; subst hkx
      by_cases hjx : (Sum.elim id id s_x).cast (sep.hG_eq k) = j
      · cases s_x with
        | inr j₀ =>
          apply hne
          have hgen : ∀ (y_p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
              y_p.1 = k → (Sum.elim id id y_p.2.1).val = j.val →
              y_p.2.1.isLeft = false → (⟨k, ⟨Sum.inr j₀, hp_x⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) = y_p := by
            rintro ⟨k_y, ⟨s_y, hp_y⟩⟩ rfl hj_y hR
            cases s_y with
            | inl _ => cases hR
            | inr j₁ =>
              have hj01 : j₀ = j₁ := by
                have h0 : j₀.val = j.val := by simpa using congrArg Fin.val hjx
                exact Fin.ext (h0.trans hj_y.symm)
              subst hj01; rfl
          exact hgen (Sel.partner p.1.1 p.1.2).1 rfl (by simp [j, swFinalGroupA1ParBTorus]) p.2
        | inl j₀ =>
          simp only [Sum.isLeft_inl, ite_true] at hqEq
          have hqEq' : (S1.t k).torusMap j (swV3BGlue06TorusDockBModel t_p zB) =
              (S1.t k).torusMap j (torusBasisAMap q) := by rw [← hqEq, hjx]
          have hmod := (S1.t k).htor_inj j
            (swFinalGroupA1_wedgeB_sub_model htp_lo htp_hi hlam1 ⟨zB, hzB, rfl⟩)
            (by simpa using swFinalGroupA1_basisMap_mem_model true q) hqEq'
          let vB : Euc 2 := WithLp.toLp 2 ![-(zB 2), zB 3]
          have hvB0 : |vB 0| < 2 := by
            change |-(zB 2)| < 2; rw [abs_neg]
            exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM zB) (0 : Fin 2)).trans hzB.2.2).trans_lt (by norm_num)
          have hvB1 : |vB 1| < 2 :=
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM zB) (1 : Fin 2)).trans hzB.2.2).trans_lt (by norm_num)
          let vA : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0
          have hvA_n : ‖vA‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          have hvA0 : |vA 0| < 2 :=
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vA (0 : Fin 2)).trans_eq hvA_n).trans_lt (by norm_num)
          have hvA1 : |vA 1| < 2 :=
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vA (1 : Fin 2)).trans_eq hvA_n).trans_lt (by norm_num)
          have hθBn : ‖rotAngle2D (swV3BGlue06ThetaAng (zB 1)) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          have hφBn : ‖rotAngle2D (t_p + zB 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          have hθAn : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          have hφAn : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
            rw [norm_rotAngle2D, norm_torusAntiE0]
          obtain ⟨_, hφB, _, _⟩ := torusThickInv_leftInverse_open hθBn hφBn hvB0 hvB1
          obtain ⟨_, hφA, _, _⟩ := torusThickInv_leftInverse_open hθAn hφAn hvA0 hvA1
          have hφEq : rotAngle2D (t_p + zB 0) torusBaseE0 =
              rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 := by
            have h := congrArg torusThickInvPhi hmod
            dsimp only [swV3BGlue06TorusDockBModel, torusBasisAMap] at h
            rwa [hφB, hφA] at h
          have h0Eq : Real.cos (t_p + zB 0) = -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
            have h := congrArg (fun u : Euc 2 => u 0) hφEq
            simpa [rotAngle2D, torusBaseE0, torusAntiE0] using h
          have hcosB : 0 < Real.cos (t_p + zB 0) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, (abs_le.mp hzB.1).1],
              by linarith [Real.pi_gt_three, (abs_le.mp hzB.1).2]⟩
          have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
          have hcosA : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)
            have h2 : ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
              rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
              nlinarith [abs_nonneg ((q.1.2 : Euc 2) 0), hq0]
            linarith
          linarith
      · exact Set.disjoint_left.mp ((S1.t k).htor_pw (Ne.symm hjx))
          ⟨swV3BGlue06TorusDockBModel t_p zB, swFinalGroupA1_wedgeB_sub_model htp_lo htp_hi hlam1 ⟨zB, hzB, rfl⟩, rfl⟩
          ⟨_, swFinalGroupA1_basisMap_mem_model s_x.isLeft q, hqEq⟩
    · have hmem_Tx : (S1.t x.1).torusMap j_x (if x.2.1.isLeft then torusBasisAMap q else torusBasisBMap q) ∈
          (S1.T x.1).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq x.1]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j_x, _, swFinalGroupA1_basisMap_mem_model x.2.1.isLeft q, rfl⟩)
      exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hkx))
        (hKB_sub_T ⟨_, ⟨zB, hzB, rfl⟩, rfl⟩) (hqEq ▸ hmem_Tx)
  have hKB_core (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (hne : z ≠ (Sel.partner p.1.1 p.1.2).1) : Disjoint K_B (Set.range (G.C z).disc.core) := by
    rw [Set.disjoint_left]
    rintro m hmK ⟨u, rfl⟩
    by_cases hu1 : ‖(u : Euc 2)‖ < 1
    · have hmZ : (G.C z).disc.core u ∈ s2bZopen Qv S1 :=
        Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hKB_sub_T hmK⟩))
      exact G.open_disj z u (mem_ball_zero_iff.mpr hu1) hmZ
    · have hu_eq : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
      let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq⟩
      have hcore_eq : (G.C z).disc.core u = (s2bParBdry z).map qa := (G.C z).disc.agrees_boundary qa
      exact Set.disjoint_left.mp (hKB_bdry z hne) hmK ⟨qa, hcore_eq.symm⟩
  exact ⟨hKB_stat, hKB_top, hKB_D, hKB_core, hKB_bdry,
    fun t_A lam_A => swV3BGlue07_torusWedgeB_disjoint_wedgeA Qv hLift S1 k j htp_lo htp_hi hlam1 t_A lam_A⟩

omit [SecondCountableTopology M] in
/-- **Theorem 3 (`swFinalGroupA1_parB_preEntry_open_hit`)**:
For ANY regular B-partner docking chart `Φ_sub : U_sub → M` and ANY `Φ_pre : SmoothDiffeo4D M`,
`C₀ : SmoothCap4D b`, `u₀ : ClosedD2` with `Φ_pre (C₀.disc.core u₀) = Φ_sub !₂[0, 0, 9/8, 0]`,
produces `a_hit > 0` automatically discharging `SwMultiGlue_05.hPre_entry` (branch 3) on `ball u₀ a_hit`! -/
theorem swFinalGroupA1_parB_preEntry_open_hit
    {L : Set M} {b : FramedDiskBoundary M L} (C₀ : SmoothCap4D b) (u₀ : ClosedD2)
    (Φ_pre : SmoothDiffeo4D M) (Φ_sub : Euc4 → M)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hHit : Φ_pre (C₀.disc.core u₀) = Φ_sub (WithLp.toLp 2 ![0, 0, 9 / 8, 0])) :
    ∃ a_hit : ℝ, 0 < a_hit ∧
      ∀ u : ClosedD2, ‖u.1 - u₀.1‖ < a_hit →
        ∃ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
          Φ_pre (C₀.disc.core u) = Φ_sub z ∧ |z 0| ≤ 1 / 16 ∧ |z 2 - 9 / 8| ≤ 1 / 8192 ∧ |z 3| < 1 / 8 := by
  let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
  let V_hit : Set Euc4 := {z : Euc4 | |z 0| < 1 / 16 ∧ |z 1| < 11 / 16 ∧ |z 2 - 9 / 8| < 1 / 8192 ∧ |z 3| < 1 / 8}
  have hU_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hV_open : IsOpen V_hit :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hVU : V_hit ⊆ U_sub := fun z hz => by
    refine ⟨hz.1.trans (by norm_num), hz.2.1, ?_⟩
    have hsq : ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have h2 : |z 2| ≤ 9 / 8 + 1 / 8192 := by
      have := abs_lt.mp hz.2.2.1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2s : (z 2) ^ 2 ≤ (9 / 8 + 1 / 8192 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
    have h3s : (z 3) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  have hImg_open : IsOpen (Φ_sub '' V_hit) := swFinalGroupA1_isOpen_image hU_open hV_open hVU hΦ_cd hΦ_bij
  have hPre_open : IsOpen ((Φ_pre ∘ C₀.disc.core) ⁻¹' (Φ_sub '' V_hit)) :=
    hImg_open.preimage (Φ_pre.continuous.comp C₀.disc.core.continuous)
  have hu₀_mem : u₀ ∈ (Φ_pre ∘ C₀.disc.core) ⁻¹' (Φ_sub '' V_hit) := by
    change Φ_pre (C₀.disc.core u₀) ∈ Φ_sub '' V_hit
    rw [hHit]
    exact ⟨WithLp.toLp 2 ![0, 0, 9 / 8, 0], ⟨by simp, by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨a_hit, ha0, hball⟩ := Metric.isOpen_iff.mp hPre_open u₀ hu₀_mem
  refine ⟨a_hit, ha0, fun u hu => ?_⟩
  have hmem : u ∈ Metric.ball u₀ a_hit := by
    rwa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  obtain ⟨z, hzV, hzEq⟩ := hball hmem
  exact ⟨z, hVU hzV, hzEq.symm, hzV.1.le, hzV.2.2.1.le, hzV.2.2.2⟩

/-- **Theorem 4 (`swFinalGroupA1_parB_dock_selfHit_basisB_wallClear`)**:
Fixes the B-partner side of `#468` Catch #1 for self-crossings `y p = x.1`:
on any B-partner chart `(c_tot, Φ_sub)` from `SwMultiGlue_06A` on a `.parallelTorus` handle `(k, j)`,
every `z ∈ U_sub` satisfying `(3/8 ≤ |z 1| ≤ 5/8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1/2)` strictly
avoids `(S1.t k).torusMap j '' Set.range torusBasisBMap`! -/
theorem swFinalGroupA1_parB_dock_selfHit_basisB_wallClear
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1) (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    {t_p lam c_tot : ℝ} (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ))
    (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (_hct0 : 0 < c_tot) (_hct16 : c_tot ≤ 1 / 16)
    (Φ_sub : Euc4 → M)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_mod : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u))) :
    ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
      Φ_sub z ∉ (S1.t k).torusMap j '' Set.range torusBasisBMap := by
  let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
  have hU_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ hρ' hA hB =>
    obtain ⟨ε₀, hε₀0, _, hNec⟩ :=
      s31c_stage1_parTorus_hit_bB_necessity Qv hLift hCorner_pw S1 hKind hExt k j l sgn α ρ hα hρ hρ' hA hB hk
    obtain ⟨hTcol_dom, hTcol_inj, _⟩ := hNec ε₀ hε₀0 le_rfl
    intro z hz hcase ⟨_, ⟨q, rfl⟩, hEq⟩
    have hle1 : ‖euc4SndCLM z‖ ≤ 1 :=
      (hΦ_mod z hz).mp ⟨torusBasisBMap q, swFinalGroupA1_basisMap_mem_model false q, hEq⟩
    rcases hcase with ⟨hlo, hhi⟩ | ⟨hgt1, _⟩
    · -- First rule out `‖euc4SndCLM z‖ < 1` since `torusBasisBMap q` lies on `∂(modelPuncturedTorus4D)`.
      have hnorm1 : ‖euc4SndCLM z‖ = 1 := by
        by_contra hne
        have hlt1 : ‖euc4SndCLM z‖ < 1 := lt_of_le_of_ne hle1 hne
        let V_int : Set Euc4 := U_sub ∩ {w : Euc4 | ‖euc4SndCLM w‖ < 1}
        have hVint_open : IsOpen V_int :=
          hU_open.inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
        have hImg_open : IsOpen (Φ_sub '' V_int) :=
          swFinalGroupA1_isOpen_image hU_open hVint_open inter_subset_left hΦ_cd hΦ_bij
        let θ_q : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
        let φ_q : BoundaryS1 := ⟨q.1.1.1, q.2⟩
        let v_q : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
        have hvq_n : ‖v_q‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have htp_q : (θ_q, φ_q) ∈ torusPunctured2D := by
          have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
          have hcos : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)
            have h2 : ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
              rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
              nlinarith [abs_nonneg ((q.1.2 : Euc 2) 0), hq0]
            linarith
          have h0 : ((θ_q : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) - 1 := by
            simp [θ_q, rotAngle2D, torusAntiE0, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((θ_q : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, h0, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ ‖(θ_q : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ_q : Euc 2) - torusBaseE0‖ ^ 2
          nlinarith [sq_nonneg ‖(φ_q : Euc 2) - torusBaseE0‖, sq_nonneg (((θ_q : Euc 2) - torusBaseE0) 1)]
        let ray : ℝ → Euc4 := fun t => torusThickMap θ_q.1 φ_q.1 ((1 + t) • v_q)
        have hray_cont : Continuous ray := by
          unfold ray torusThickMap
          exact euc2ProdToEuc4CLM.continuous.comp
            (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                ((continuous_const.add continuous_id).smul continuous_const)))).smul continuous_const).prodMk
             ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                ((continuous_const.add continuous_id).smul continuous_const)))).smul continuous_const))
        have hray0 : ray 0 = torusBasisBMap q := by simp [ray, torusBasisBMap, θ_q, φ_q, v_q]
        have hcomp_cont : ContinuousAt ((S1.t k).torusMap j ∘ ray) 0 :=
          (((S1.t k).htor_cd j).continuousOn.continuousAt
            (((S1.t k).htor_open j).mem_nhds
              ((S1.t k).htor_dom j (hray0 ▸ swFinalGroupA1_basisMap_mem_model false q)))).comp hray_cont.continuousAt
        have hmem0 : ((S1.t k).torusMap j ∘ ray) 0 ∈ Φ_sub '' V_int := by
          change (S1.t k).torusMap j (ray 0) ∈ _
          rw [hray0, hEq]; exact ⟨z, ⟨hz, hlt1⟩, rfl⟩
        obtain ⟨δ, hδ0, hδball⟩ := Metric.eventually_nhds_iff.mp (hcomp_cont.preimage_mem_nhds (hImg_open.mem_nhds hmem0))
        let t : ℝ := min (δ / 2) (min ε₀ (1 / 4))
        have ht0 : 0 < t := lt_min (half_pos hδ0) (lt_min hε₀0 (by norm_num))
        have ht_mem : (S1.t k).torusMap j (ray t) ∈ Φ_sub '' V_int :=
          hδball (by rw [dist_zero_right, Real.norm_of_nonneg ht0.le]; exact (min_le_left _ _).trans_lt (half_lt_self hδ0))
        obtain ⟨w, hwV, hwEq⟩ := ht_mem
        have hw_tor : (S1.t k).torusMap j (ray t) ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D :=
          hwEq ▸ (hΦ_mod w hwV.1).mpr hwV.2.le
        obtain ⟨w_mod, hw_mod, hw_eqM⟩ := hw_tor
        have hray_col : ray t ∈ (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₀)) := by
          refine ⟨((θ_q, φ_q), (1 + t) • v_q), ⟨htp_q, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hvq_n, mul_one]
          have ht_le_ε : t ≤ ε₀ := (min_le_right (δ / 2) (min ε₀ (1 / 4))).trans (min_le_left ε₀ (1 / 4))
          linarith
        have hwmod_col : w_mod ∈ (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₀)) := by
          rcases hw_mod with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hp', _⟩, rfl⟩
          exact ⟨((θ', φ'), v'.1), ⟨hp', mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp v'.2).trans (by linarith))⟩, rfl⟩
        have hEq4 : ray t = w_mod := hTcol_inj hray_col hwmod_col hw_eqM.symm
        rcases hw_mod with ⟨⟨⟨θ', φ'⟩, v'⟩, _, rfl⟩
        have hvn_t : ‖(1 + t) • v_q‖ = 1 + t := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hvq_n, mul_one]
        have ht_le : t ≤ 1 / 4 := (min_le_right (δ / 2) (min ε₀ (1 / 4))).trans (min_le_right ε₀ (1 / 4))
        have hv0t : |((1 + t) • v_q) 0| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + t) • v_q) (0 : Fin 2)).trans_eq hvn_t).trans_lt (by linarith)
        have hv1t : |((1 + t) • v_q) 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + t) • v_q) (1 : Fin 2)).trans_eq hvn_t).trans_lt (by linarith)
        have hv0' : |v'.1 0| < 2 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (0 : Fin 2)).trans_lt ((mem_closedBall_zero_iff.mp v'.2).trans_lt (by norm_num))
        have hv1' : |v'.1 1| < 2 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (1 : Fin 2)).trans_lt ((mem_closedBall_zero_iff.mp v'.2).trans_lt (by norm_num))
        obtain ⟨_, _, hinv1, _⟩ := torusThickInv_leftInverse_open
          (mem_sphere_zero_iff_norm.mp θ_q.2) (mem_sphere_zero_iff_norm.mp φ_q.2) hv0t hv1t
        obtain ⟨_, _, hinv2, _⟩ := torusThickInv_leftInverse_open
          (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2) hv0' hv1'
        have hvEq := congrArg torusThickInvV hEq4
        dsimp only [ray] at hvEq; rw [hinv1, hinv2] at hvEq
        have hvn_eq := congrArg norm hvEq
        rw [hvn_t] at hvn_eq; linarith [mem_closedBall_zero_iff.mp v'.2]
      -- Now `‖euc4SndCLM z‖ = 1`, so `hΦ_eval` applies and separates `θ` from `torusBasisBMap q`!
      have hz_eq : z = euc2ProdToEuc4 (WithLp.toLp 2 ![z 0, z 1], (1 : ℝ) • euc4SndCLM z) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod]
      have hEv := hΦ_eval (z 0) (z 1) 1 (euc4SndCLM z) (by norm_num) hnorm1
      rw [← hz_eq] at hEv
      have hEqM : (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
          (rotAngle2D (lam * z 0) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (1 - 1)) • tgReflX2D false (euc4SndCLM z))) =
          (S1.t k).torusMap j (torusBasisBMap q) := hEv.symm.trans hEq.symm
      have hv_ev_n : ‖((1 + c_tot * (1 - 1)) • tgReflX2D false (euc4SndCLM z))‖ = 1 := by
        rw [sub_self, mul_zero, add_zero, one_smul, tgReflX2D_norm, hnorm1]
      have hmod1 : torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
          (rotAngle2D (lam * z 0) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (1 - 1)) • tgReflX2D false (euc4SndCLM z)) ∈ modelPuncturedTorus4D := by
        let θ_ev : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
        let φ_ev : BoundaryS1 := ⟨rotAngle2D (lam * z 0) (rotAngle2D t_p torusBaseE0), by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]⟩
        let v_ev : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr hv_ev_n.le⟩
        refine ⟨((θ_ev, φ_ev), v_ev), ⟨?_, Set.mem_univ _⟩, rfl⟩
        have hrot_add : rotAngle2D (lam * z 0) (rotAngle2D t_p torusBaseE0) =
            rotAngle2D (t_p + lam * z 0) torusBaseE0 := by
          ext i; fin_cases i
          · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
          · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
        have hlamz : |lam * z 0| < 1 / 4 := by
          rw [abs_mul, abs_of_pos hlam0]; nlinarith [hz.1]
        have ht_lo : -(3 / 2 : ℝ) < t_p + lam * z 0 := by linarith [(abs_lt.mp hlamz).1]
        have ht_hi : t_p + lam * z 0 < -(1 / 2 : ℝ) := by linarith [(abs_lt.mp hlamz).2]
        have hsin_lt : Real.sin (t_p + lam * z 0) < -Real.sin (1 / 2) := by
          rw [← Real.sin_neg]
          exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ ht_hi
        have hsin_lb : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num)
        have hsq := EuclideanSpace.norm_sq_eq ((φ_ev : Euc 2) - torusBaseE0)
        rw [Fin.sum_univ_two] at hsq
        have h1 : ((φ_ev : Euc 2) - torusBaseE0) 1 = Real.sin (t_p + lam * z 0) := by
          dsimp only [φ_ev]; rw [hrot_add]; simp [rotAngle2D, torusBaseE0]
        rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
        change (1 / 16 : ℝ) ≤ ‖(θ_ev : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ_ev : Euc 2) - torusBaseE0‖ ^ 2
        nlinarith [sq_nonneg ‖(θ_ev : Euc 2) - torusBaseE0‖, sq_nonneg (((φ_ev : Euc 2) - torusBaseE0) 0)]
      have hmod4 := (S1.t k).htor_inj j hmod1 (by simpa using swFinalGroupA1_basisMap_mem_model false q) hEqM
      let vE : Euc 2 := (1 + c_tot * (1 - 1)) • tgReflX2D false (euc4SndCLM z)
      have hv0e : |vE 0| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vE (0 : Fin 2)).trans_eq hv_ev_n).trans_lt (by norm_num)
      have hv1e : |vE 1| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vE (1 : Fin 2)).trans_eq hv_ev_n).trans_lt (by norm_num)
      let vB : Euc 2 := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
      have hvB_n : ‖vB‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have hv0b : |vB 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vB (0 : Fin 2)).trans_eq hvB_n).trans_lt (by norm_num)
      have hv1b : |vB 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vB (1 : Fin 2)).trans_eq hvB_n).trans_lt (by norm_num)
      have hθ1n : ‖rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have hφ1n : ‖rotAngle2D (lam * z 0) (rotAngle2D t_p torusBaseE0)‖ = 1 := by
        rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]
      have hθ2n : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, norm_torusAntiE0]
      have hφ2n : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      obtain ⟨hθ1, _, _, _⟩ := torusThickInv_leftInverse_open hθ1n hφ1n hv0e hv1e
      obtain ⟨hθ2, _, _, _⟩ := torusThickInv_leftInverse_open hθ2n hφ2n hv0b hv1b
      have hθEq : rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0 =
          rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 := by
        have h := congrArg torusThickInvTheta hmod4
        dsimp only [torusBasisBMap] at h; rwa [hθ1, hθ2] at h
      have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      have hpi3 := Real.pi_gt_three
      have hab : |swV3BGlue06ThetaAng (z 1) - (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> (unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hhi).1, (abs_le.mp hhi).2, (abs_le.mp hq0).1, (abs_le.mp hq0).2])
      have hEq_ang := swFinalGroupA1_rot_inj_lt_two_pi norm_torusAntiE0 hab hθEq
      rcases le_or_gt (0 : ℝ) (z 1) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hlo; unfold swV3BGlue06ThetaAng at hEq_ang
        linarith [(abs_le.mp hq0).2]
      · rw [abs_of_neg hneg] at hlo; unfold swV3BGlue06ThetaAng at hEq_ang
        linarith [(abs_le.mp hq0).1]
    · linarith

/-- **Theorem 5 (`swFinalGroupA1_canonical04A_simultaneous_parB_docks_in_rooms`)**:
1-stop master B-partner docking & room-containment theorem on `SwV3BSub32Canonical04AGood`!
Accepts `Sub24Seal_10`'s separated B-partner angles `(t_p, lam)` and arbitrary open room family
`W_room p ⊇ swV3BGlue07TorusWedgeB` (e.g. `SwFinal_01` / `SwFinal_GroupF` rooms), automatically
clears `StaticObs`, `swFinalTopAll`, `ThinDonorAll`, all non-partner cap cores `G.C z` (`z ≠ y p`),
and all non-partner boundaries `s2bParBdry x` (`x ≠ y p`), exports exact self-hit `s2bParBdry`
wall-clearance for ALL `x`, and exact `s2bParBdry (y p)` membership in `U_entry p`! -/
theorem swFinalGroupA1_canonical04A_simultaneous_parB_docks_in_rooms
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (t_p lam : swFinalGroupA1ParBIdx Sel → ℝ)
    (htp_lo : ∀ p, -(5 / 4 : ℝ) ≤ t_p p) (htp_hi : ∀ p, t_p p ≤ -(3 / 4 : ℝ))
    (hlam0 : ∀ p, 0 < lam p) (hlam4 : ∀ p, lam p ≤ 1 / 4)
    (hAngSep : ∀ p q : swFinalGroupA1ParBIdx Sel, p ≠ q →
      swFinalGroupA1ParBTorus Sel p = swFinalGroupA1ParBTorus Sel q →
      lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (W_room : swFinalGroupA1ParBIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_room p))
    (hW_sub : ∀ p, swV3BGlue07TorusWedgeB Qv hLift S1
      (swFinalGroupA1ParBTorus Sel p).1 (swFinalGroupA1ParBTorus Sel p).2 (t_p p) (lam p) ⊆ W_room p) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    ∃ (c_tot : swFinalGroupA1ParBIdx Sel → ℝ) (Φ_sub : swFinalGroupA1ParBIdx Sel → Euc4 → M)
      (U_entry : swFinalGroupA1ParBIdx Sel → Set M),
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U_sub) ∧
      (∀ p, ∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U_sub) ∧
      (∀ p, Φ_sub p '' U_sub ⊆ W_room p) ∧
      Pairwise (Disjoint on fun p : swFinalGroupA1ParBIdx Sel => Φ_sub p '' U_sub) ∧
      LocallyFinite (fun p : swFinalGroupA1ParBIdx Sel => Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (swFinalGroupA1ParBStaticObs Qv hLift S1 (swFinalGroupA1ParBTorus Sel p).1)) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (swFinalTopAll CA_ext CB_ext)) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (swFinalGroupA1ThinDonorAll R)) ∧
      (∀ p (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
        z ≠ (Sel.partner p.1.1 p.1.2).1 → Disjoint (Φ_sub p '' U_sub) (Set.range (G.C z).disc.core)) ∧
      (∀ p, ∀ z ∈ U_sub, Φ_sub p z ∈
        (S1.t (swFinalGroupA1ParBTorus Sel p).1).torusMap (swFinalGroupA1ParBTorus Sel p).2 '' modelPuncturedTorus4D ↔
          ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ U_sub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
        Φ_sub p z ∉ v6StepDKbB Qv ∧
        ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Φ_sub p z ∉ Set.range (s2bParBdry x).map) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (swFinalGroupA1ParBTorus Sel p).1).torusMap (swFinalGroupA1ParBTorus Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' U_sub) ∧
      (∀ p,
        let φ_p : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        (s2bParBdry (Sel.partner p.1.1 p.1.2).1).map
          ⟨(⟨φ_p.1, Metric.sphere_subset_closedBall φ_p.2⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), φ_p.2⟩ ∈ U_entry p) ∧
      (∀ p, ∀ m_arr ∈ U_entry p,
        m_arr ∉ (S1.t (swFinalGroupA1ParBTorus Sel p).1).torusMap (swFinalGroupA1ParBTorus Sel p).2 '' modelPuncturedTorus4D →
        ∃ (S_seam : Set M) (Φ_seam : SmoothDiffeo4D M),
          IsCompact S_seam ∧ S_seam ⊆ Φ_sub p '' U_sub ∧
          Disjoint S_seam ((S1.t (swFinalGroupA1ParBTorus Sel p).1).torusMap (swFinalGroupA1ParBTorus Sel p).2 '' modelPuncturedTorus4D) ∧
          Disjoint S_seam (v6StepDKbB Qv) ∧
          (∀ m : M, m ∉ S_seam → Φ_seam m = m) ∧
          MapsTo Φ_seam S_seam S_seam ∧
          Φ_seam m_arr = Φ_sub p (WithLp.toLp 2 ![0, 0, 9 / 8, 0])) := by
  classical
  intro U_sub
  obtain ⟨hpar_of, hFinTor, hBdry_eq⟩ := swFinalGroupA1_parB_index_and_bdry_eq G Sel
  obtain ⟨hStat_cl, hTop_cl, hDall_cl, hOther_cl, hWedge_obs⟩ :=
    swFinalGroupA1_parB_wedge_clear_canonical04A_obs h04A
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hAtt_cpt : IsCompact (Set.univ : Set attachingRegion) := by
    have hcl : IsClosed {q : StandardHandle | (q.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_univ
  have hBdry_sub_fr (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Set.range (s2bParBdry x).map ⊆ Set.range (G.C x).disc.framing := by
    rintro _ ⟨q, rfl⟩; exact ⟨q.1, (G.C x).disc.agrees_boundary q⟩
  let Z_obs (p : swFinalGroupA1ParBIdx Sel) : Set M :=
    swFinalGroupA1ParBStaticObs Qv hLift S1 (swFinalGroupA1ParBTorus Sel p).1 ∪
      swFinalTopAll CA_ext CB_ext ∪
      swFinalGroupA1ThinDonorAll R ∪
      (⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ (Sel.partner p.1.1 p.1.2).1},
        Set.range (G.C z.1).disc.core) ∪
      (⋃ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // x ≠ (Sel.partner p.1.1 p.1.2).1},
        Set.range (s2bParBdry x.1).map)
  have hZobs_cl (p : swFinalGroupA1ParBIdx Sel) : IsClosed (Z_obs p) :=
    ((((hStat_cl _).union hTop_cl).union hDall_cl).union (hOther_cl _)).union
      (((G.lf.comp_injective Subtype.val_injective).subset fun x => hBdry_sub_fr x.1).isClosed_iUnion
        fun x => (by
          rw [← Set.image_univ]
          exact (hAtt_cpt.image (s2bParBdry x.1).isEmbedding.continuous).isClosed))
  have hWreq_open (p : swFinalGroupA1ParBIdx Sel) : IsOpen (W_room p ∩ (Z_obs p)ᶜ) :=
    (hW_open p).inter (hZobs_cl p).isOpen_compl
  have hWreq_sub (p : swFinalGroupA1ParBIdx Sel) :
      swV3BGlue07TorusWedgeB Qv hLift S1 (swFinalGroupA1ParBTorus Sel p).1 (swFinalGroupA1ParBTorus Sel p).2
        (t_p p) (lam p) ⊆ W_room p ∩ (Z_obs p)ᶜ := by
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hWedge_obs p (htp_lo p) (htp_hi p) ((hlam4 p).trans (by norm_num))
    intro m hm
    refine ⟨hW_sub p hm, ?_⟩
    rintro ((((h | h) | h) | h) | h)
    · exact Set.disjoint_left.mp h1 hm h
    · exact Set.disjoint_left.mp h2 hm h
    · exact Set.disjoint_left.mp h3 hm h
    · rcases Set.mem_iUnion.mp h with ⟨z, hz⟩
      exact Set.disjoint_left.mp (h4 z.1 z.2) hm hz
    · rcases Set.mem_iUnion.mp h with ⟨x, hx⟩
      exact Set.disjoint_left.mp (h5 x.1 x.2) hm hx
  obtain ⟨c_tot, Φ_sub, U_entry, hct, hcd, hbij, hinj, hW, hpw, hlf, hMod, hWall, hEval, hUent, hMem, hSeam⟩ :=
    swMultiGlue06A_simultaneous_parB_regularDocks_entryNhds_and_seams Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint S1 h04A.hClear.1.1.2.2.1 h04A.hClear.1.2.1
      (swFinalGroupA1ParBTorus Sel) hpar_of hFinTor t_p lam htp_lo htp_hi hlam0 hlam4 hAngSep
      (fun p => W_room p ∩ (Z_obs p)ᶜ) hWreq_open hWreq_sub
  refine ⟨c_tot, Φ_sub, U_entry, hct, hcd, hbij, hinj,
    fun p => (hW p).trans inter_subset_left, hpw, hlf,
    fun p => Set.disjoint_left.mpr fun _ hm h => (hW p hm).2 (Or.inl (Or.inl (Or.inl (Or.inl h)))),
    fun p => Set.disjoint_left.mpr fun _ hm h => (hW p hm).2 (Or.inl (Or.inl (Or.inl (Or.inr h)))),
    fun p => Set.disjoint_left.mpr fun _ hm h => (hW p hm).2 (Or.inl (Or.inl (Or.inr h))),
    fun p z hz => Set.disjoint_left.mpr fun _ hm h =>
      (hW p hm).2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, h⟩))),
    hMod, ?_, hEval, hUent, fun p => by
      dsimp only
      exact (hBdry_eq p ⟨(⟨rotAngle2D (t_p p) torusBaseE0,
        Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0]))⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩).symm ▸ hMem p, hSeam⟩
  intro p z hz hcase
  refine ⟨hWall p z hz hcase, fun x => ?_⟩
  by_cases hxy : x = (Sel.partner p.1.1 p.1.2).1
  · subst hxy
    rintro ⟨q, hqEq⟩
    rw [hBdry_eq p q] at hqEq
    exact swFinalGroupA1_parB_dock_selfHit_basisB_wallClear hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
      S1 h04A.hClear.1.1.2.2.1 h04A.hClear.1.2.1
      (swFinalGroupA1ParBTorus Sel p).1 (swFinalGroupA1ParBTorus Sel p).2 (hpar_of p)
      (htp_lo p) (htp_hi p) (hlam0 p) (hlam4 p)
      (hct p).1 (hct p).2 (Φ_sub p) (hcd p) (hbij p) (hMod p) (hEval p) z hz hcase
      ⟨torusBasisBMap q, ⟨q, rfl⟩, hqEq⟩
  · exact fun h => (hW p ⟨z, hz, rfl⟩).2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hxy⟩, h⟩))

end GroupA1BPartnerRooms

#print axioms swFinalGroupA1_parB_index_and_bdry_eq
#print axioms swFinalGroupA1_parB_wedge_clear_canonical04A_obs
#print axioms swFinalGroupA1_parB_preEntry_open_hit
#print axioms swFinalGroupA1_parB_dock_selfHit_basisB_wallClear
#print axioms swFinalGroupA1_canonical04A_simultaneous_parB_docks_in_rooms

end Poincare4DModern.Core
