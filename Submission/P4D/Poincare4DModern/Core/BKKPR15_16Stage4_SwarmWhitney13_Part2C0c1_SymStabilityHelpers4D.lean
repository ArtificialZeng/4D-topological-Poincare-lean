import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0a_ConstOffsetStability4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0b1_CapDecompAndSigns4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0b2_DirectRibbonFill4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 2C0c1) — Sym Stability Output, Helpers & R4 North-Pole Audit

Shared definitions, cap-point helpers, direct ribbon-filling wrapper, thinning transport
`SwarmW13Part2CSymStabilityOutput.ofCoreEq`, and the R4 formal audit theorem
`swarmW13_part2C_northPole_sign_obstruction` proving that the 1-point Householder orientation jump
of `sphereReflectTo northPoleS2 = id` (`det = +1` vs `det = -1` elsewhere) prevents ANY
`swarmV5SphereCoreAt`-sign-reversing involution whenever `(symFam.sph k).sphere.core northPoleS2`
hits `U l b` at a unique preimage `x₀`.

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section SymStabilityHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- 1-point non-degeneracy predicate: the cap-B origin `0 : ClosedD2` (which lifts to `northPoleS2`
where `sphereReflectTo northPoleS2 = id` has `det = +1` instead of Householder `det = -1`) of every
`pre.MB_par k` avoids all intersections with `fb.U`, `pre.MA_par`, and other points of `pre.MB_par`. -/
def SwarmW13Part2CNorthPoleClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) : Prop :=
  let zeroD : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  (∀ k l (b : Bool) (x : ClosedD2), (pre.MB_par k).core zeroD ≠ swarmV5FinalUCore fb l b x) ∧
  (∀ k l (s : Bool) (u : ClosedD2), (k, true, zeroD) ≠ (l, s, u) →
    (pre.MB_par k).core zeroD ≠ (if s then (pre.MB_par l).core else (pre.MA_par l).core) u)

/-- **Combinatorial North-Pole Single-Flip Obstruction**:
If a finite type `α` admits a sign-reversing involution for `P : α → Bool`, and `Q : α → Bool`
equals `!P` everywhere EXCEPT at a single point `x₀` (where `Q x₀ = P x₀`), then `α` admits
**NO** sign-reversing involution for `Q` (`#{Q = true} - #{Q = false} = ±2 ≠ 0`). -/
theorem swarmW13_part2C_no_invol_of_single_flip
    {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : α → Bool) (inv₀ : α → α)
    (hinv₀ : Function.Involutive inv₀) (hP : ∀ x, P (inv₀ x) = !P x)
    (x₀ : α) (hx₀ : Q x₀ = P x₀) (hrest : ∀ x, x ≠ x₀ → Q x = !P x) :
    ¬ ∃ inv : α → α, Function.Involutive inv ∧ ∀ x, Q (inv x) = !Q x := by
  have hbal : ∀ (R : α → Bool) (f : α → α), Function.Involutive f → (∀ x, R (f x) = !R x) →
      (Finset.univ.filter fun x => R x = true).card =
        (Finset.univ.filter fun x => R x = false).card := by
    intro R f hf hR
    refine Finset.card_bij (fun x _ => f x) (fun x hx => ?_) (fun x _ y _ h => hf.injective h)
      (fun y hy => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; simp [hR x, hx]
    · refine ⟨f y, ?_, hf y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; simp [hR y, hy]
  have hPbal := hbal P inv₀ hinv₀ hP
  rintro ⟨inv, hinv, hQ⟩
  have hQbal := hbal Q inv hinv hQ
  have hsum : ∀ (R : α → Bool),
      (Finset.univ.filter fun x => R x = true).card +
      (Finset.univ.filter fun x => R x = false).card = Fintype.card α := fun R => by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun x => R x = true)
    simpa [Bool.not_eq_true] using this
  cases hPx : P x₀
  · have hfilt : (Finset.univ.filter fun x => Q x = true) =
        (Finset.univ.filter fun x => P x = false).erase x₀ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hx : x = x₀
      · subst hx; simp [hx₀, hPx]
      · simp [hx, hrest x hx]
    have hxmem : x₀ ∈ Finset.univ.filter (fun x => P x = false) := by simp [hPx]
    have hcard := Finset.card_erase_of_mem hxmem
    have hpos : 1 ≤ (Finset.univ.filter fun x => P x = false).card := Finset.card_pos.mpr ⟨x₀, hxmem⟩
    rw [hfilt, hcard] at hQbal
    have h1 := hsum P; have h2 := hsum Q; rw [hfilt, hcard] at h2; omega
  · have hfilt : (Finset.univ.filter fun x => Q x = false) =
        (Finset.univ.filter fun x => P x = true).erase x₀ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hx : x = x₀
      · subst hx; simp [hx₀, hPx]
      · simp [hx, hrest x hx]
    have hxmem : x₀ ∈ Finset.univ.filter (fun x => P x = true) := by simp [hPx]
    have hcard := Finset.card_erase_of_mem hxmem
    have hpos : 1 ≤ (Finset.univ.filter fun x => P x = true).card := Finset.card_pos.mpr ⟨x₀, hxmem⟩
    rw [hfilt, hcard] at hQbal
    have h1 := hsum P; have h2 := hsum Q; rw [hfilt, hcard] at h2; omega

lemma swarmW13_part2C_symCapB_inj {u₁ u₂ : ClosedD2} {s₁ s₂ : Bool}
    (h : symCapBPoint u₁ s₁ = symCapBPoint u₂ s₂) : u₁ = u₂ ∧ s₁ = s₂ := by
  have h0 : u₁.1 0 / 8 = u₂.1 0 / 8 := congrArg (fun q : SphereS2 => q.1 0) h
  have h1 : u₁.1 1 / 8 = u₂.1 1 / 8 := congrArg (fun q : SphereS2 => q.1 1) h
  have hu : u₁ = u₂ := Subtype.ext (by ext i; fin_cases i <;> dsimp <;> linarith)
  subst hu
  have h2 := congrArg (fun q : SphereS2 => q.1 2) h
  have hsq : u₁.1 0 ^ 2 + u₁.1 1 ^ 2 ≤ 1 := by
    have hns : ‖u₁.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₁.1, norm_le_one_of_closedD2 u₁]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hns
  have hrt : 0 < Real.sqrt (1 - (u₁.1 0 / 8) ^ 2 - (u₁.1 1 / 8) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  change (if s₁ then (1 : ℝ) else -1) * Real.sqrt _ =
    (if s₂ then (1 : ℝ) else -1) * Real.sqrt _ at h2
  refine ⟨rfl, ?_⟩
  cases s₁ <;> cases s₂ <;> simp at h2 ⊢ <;> linarith

lemma swarmW13_part2C_symCapA_inj {u₁ u₂ : ClosedD2} {s₁ s₂ : Bool}
    (h : symCapAPoint u₁ s₁ = symCapAPoint u₂ s₂) : u₁ = u₂ ∧ s₁ = s₂ := by
  have h0 : u₁.1 0 / 8 = u₂.1 0 / 8 := congrArg (fun q : SphereS2 => q.1 0) h
  have h2 : u₁.1 1 / 8 = u₂.1 1 / 8 := congrArg (fun q : SphereS2 => q.1 2) h
  have hu : u₁ = u₂ := Subtype.ext (by ext i; fin_cases i <;> dsimp <;> linarith)
  subst hu
  have h1 := congrArg (fun q : SphereS2 => q.1 1) h
  have hsq : u₁.1 0 ^ 2 + u₁.1 1 ^ 2 ≤ 1 := by
    have hns : ‖u₁.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₁.1, norm_le_one_of_closedD2 u₁]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hns
  have hrt : 0 < Real.sqrt (1 - (u₁.1 0 / 8) ^ 2 - (u₁.1 1 / 8) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  change (if s₁ then (1 : ℝ) else -1) * Real.sqrt _ =
    (if s₂ then (1 : ℝ) else -1) * Real.sqrt _ at h1
  refine ⟨rfl, ?_⟩
  cases s₁ <;> cases s₂ <;> simp at h1 ⊢ <;> linarith

lemma swarmW13_part2C_symCapB_ne_symCapA (u v : ClosedD2) (s₁ s₂ : Bool) :
    symCapBPoint u s₁ ≠ symCapAPoint v s₂ := fun h => by
  have hB : symRadSqB (symCapBPoint u s₁).1 ≤ 1 / 32 := by
    rw [swarmW13_part2C_symCapB_radSq]; nlinarith [norm_nonneg u.1, norm_le_one_of_closedD2 u]
  have hA : symRadSqA (symCapBPoint u s₁).1 ≤ 1 / 32 := by
    rw [h, swarmW13_part2C_symCapA_radSq]; nlinarith [norm_nonneg v.1, norm_le_one_of_closedD2 v]
  exact symRadSq_disjoint _ hB hA

lemma swarmW13_part2C_symCapB_eq_northPole_iff (u : ClosedD2) (sgn : Bool) :
    (symCapBPoint u sgn).1 = northPoleS2.1 ↔ u.1 = 0 ∧ sgn = true := by
  constructor
  · intro h
    have h0 : u.1 0 / 8 = 0 := congrArg (fun q : Euc 3 => q 0) h
    have h1 : u.1 1 / 8 = 0 := congrArg (fun q : Euc 3 => q 1) h
    have hu0 : u.1 = 0 := by ext i; fin_cases i <;> simp <;> linarith
    have h2 : (if sgn then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) = 1 :=
      congrArg (fun q : Euc 3 => q 2) h
    rw [show u.1 0 = 0 by simp [hu0], show u.1 1 = 0 by simp [hu0]] at h2
    refine ⟨hu0, ?_⟩; cases sgn <;> simp at h2 ⊢; norm_num at h2
  · rintro ⟨hu0, rfl⟩
    ext i; fin_cases i <;> simp [symCapBPoint, northPoleS2, hu0]

lemma swarmW13_part2C_symCapA_ne_northPole (u : ClosedD2) (sgn : Bool) :
    (symCapAPoint u sgn).1 ≠ northPoleS2.1 := fun h => by
  have h1 : (if sgn then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) = 0 :=
    congrArg (fun q : Euc 3 => q 1) h
  have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have hns : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1, norm_le_one_of_closedD2 u]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hns
  have hrt : 0 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  cases sgn <;> simp at h1 <;> linarith

/-- Unified cap-point selector on `SphereS2` (`false` = cap A, `true` = cap B). -/
def swarmW13_part2C_capPt (s : Bool) (u : ClosedD2) (sgn : Bool) : SphereS2 :=
  if s then symCapBPoint u sgn else symCapAPoint u sgn

lemma swarmW13_part2C_capPt_inj {s₁ s₂ : Bool} {u₁ u₂ : ClosedD2} {σ₁ σ₂ : Bool}
    (h : swarmW13_part2C_capPt s₁ u₁ σ₁ = swarmW13_part2C_capPt s₂ u₂ σ₂) :
    s₁ = s₂ ∧ u₁ = u₂ ∧ σ₁ = σ₂ := by
  cases s₁ <;> cases s₂ <;> simp only [swarmW13_part2C_capPt, ↓reduceIte, Bool.false_eq_true] at h
  · obtain ⟨rfl, rfl⟩ := swarmW13_part2C_symCapA_inj h; exact ⟨rfl, rfl, rfl⟩
  · exact absurd h.symm (swarmW13_part2C_symCapB_ne_symCapA _ _ _ _)
  · exact absurd h (swarmW13_part2C_symCapB_ne_symCapA _ _ _ _)
  · obtain ⟨rfl, rfl⟩ := swarmW13_part2C_symCapB_inj h; exact ⟨rfl, rfl, rfl⟩

lemma swarmW13_part2C_capPt_decomp128 {q : SphereS2}
    (hq : ¬ (1 / 128 < symRadSqB q.1 ∧ 1 / 128 < symRadSqA q.1)) :
    ∃ (s : Bool) (u : ClosedD2) (σ : Bool),
      ‖(u : Euc 2)‖ ≤ Real.sqrt (1 / 2) ∧ q = swarmW13_part2C_capPt s u σ := by
  have hsq_r : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  by_cases hB : symRadSqB q.1 ≤ 1 / 128
  · obtain ⟨u, σ, hsq, rfl⟩ := swarmW13_part2C_symCapB_decomp (hB.trans (by norm_num))
    exact ⟨true, u, σ, by nlinarith [norm_nonneg u.1, Real.sqrt_nonneg (1 / 2 : ℝ)], rfl⟩
  · have hA : symRadSqA q.1 ≤ 1 / 128 := by
      by_contra h; exact hq ⟨lt_of_not_ge hB, lt_of_not_ge h⟩
    obtain ⟨u, σ, hsq, rfl⟩ := swarmW13_part2C_symCapA_decomp (hA.trans (by norm_num))
    exact ⟨false, u, σ, by nlinarith [norm_nonneg u.1, Real.sqrt_nonneg (1 / 2 : ℝ)], rfl⟩

lemma swarmW13_part2C_decide_neg_int {a : ℤ} (ha : a ≠ 0) :
    decide (0 < -a) = !decide (0 < a) := by
  by_cases h : 0 < a <;> simp [h] <;> omega

lemma swarmW13_part2C_decide_mul_neg {c a : ℤ} (hc : c = 1 ∨ c = -1) (ha : a ≠ 0) :
    decide (0 < (-c) * a) = !decide (0 < c * a) := by
  rw [neg_mul]
  exact swarmW13_part2C_decide_neg_int (mul_ne_zero (by rcases hc with rfl | rfl <;> decide) ha)

lemma swarmW13_part2C_stage4Piece_le_etaFill (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤ η_fill t :=
  ((chainControlRadius_le_self _ (by omega) t).trans
    ((stage4LoopFillRadius_le_capSep_A3 η_fill t).trans
      (stage4CapSepRadius_le_target_A3 η_fill t))).trans
    (stage4TargetRadius_lt_etaFill_A3 η_fill t).le

lemma swarmW13_part2C_isClosed_bodyObs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) :
    IsClosed fb.B.S3.pkg.bodyObstacle_v4 := by
  have hF_cl : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') :=
    P.isClosed_K_union_bdy.union
      ((fb.B.hF_lf.subset fun i => (fb.B.S3.S.F' i).range_core_subset).isClosed_iUnion fun i =>
        (isCompact_range (fb.B.S3.S.F' i).core.continuous).isClosed)
  have hCol_cl : IsClosed
      (⋃ m : fb.B.S3.S.κ, (fb.B.S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) :=
    (fb.B.S3.S.outerCollar_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion
      fun m => (isCompact_outerCollarClosedHalf.image
        (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBP_cl : IsClosed (⋃ m : fb.B.S3.S.κ,
      (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) := by
    have hlf : LocallyFinite (fun m : fb.B.S3.S.κ =>
        (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) :=
      fb.B.S3.pkg.CC.locally_finite.subset fun m => fb.B.S3.pkg.body_and_puncture_subset_imgBall m
    exact hlf.isClosed_iUnion fun m =>
      ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  exact (hF_cl.union hCol_cl).union hBP_cl

lemma swarmW13_part2C_Mpar_disj_bodyObs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) :
    Disjoint (Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing)
      fb.B.S3.pkg.bodyObstacle_v4 := by
  refine ((pre.M_par_avoid_obs k).union_right ?_).union_right ?_
  · exact Set.disjoint_iUnion_right.mpr fun m =>
      (pre.M_par_avoid_collar k m).mono_right (Set.image_subset_range _ _)
  · exact Set.disjoint_iUnion_right.mpr fun m => pre.M_par_avoid_orig_body_punc k m

lemma swarmW13_part2C_env_union_small
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ)
    {S : Set M}
    (hS : HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) S)
    (hmeet : (pre.closedEnvelope k ∩ S).Nonempty) :
    HasControlDiameter r η_fill (pre.closedEnvelope k ∪ S) := by
  have hst := hasControlDiameter_star_union (ι := Unit) (pre.env_small k)
    (fun _ => hS) (fun _ => hmeet)
  exact hasControlDiameter_mono_radius (swarmW13_part2C_stage4Piece_le_etaFill η_fill)
    (hst.mono (by rintro x (hx | hx); exact Or.inl hx; exact Or.inr (Set.mem_iUnion.mpr ⟨(), hx⟩)))

/-- Unified parallel meridian disc selector (`false` = `MA_par`, `true` = `MB_par`). -/
def swarmW13_part2C_Mdisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) :
    (s : Bool) → CInfFramedDisc (if s then pre.b_MB_par k else pre.b_MA_par k)
  | false => pre.MA_par k
  | true => pre.MB_par k

/-- Unified tubed-cap disc selector (`false` = `meridianA_tubed`, `true` = `meridianB_tubed`). -/
def swarmW13_part2C_Udisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) :
    (b : Bool) → CInfFramedDisc (preparedWeakenBoundary
      (if b then (fb.B.S3.pkg.lift l).model.toThickened.basisB
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift l).genus_one.symm)
       else (fb.B.S3.pkg.lift l).model.toThickened.basisA
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift l).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S))
  | false => fb.U.meridianA_tubed l
  | true => fb.U.meridianB_tubed l

omit [SecondCountableTopology M] in
lemma swarmW13_part2C_capPt_core_eq
    {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (s : Bool) (u : ClosedD2) (σ : Bool) :
    S.sphere.core (swarmW13_part2C_capPt s u σ) =
      (if s then M_B.framing (u, symSheetOffset hε0 hηM hεM σ)
       else M_A.framing (u, symSheetOffset hε0 hηM hεM σ)) := by
  cases s
  · exact symCapAPoint_core_eq hε0 hηM hεM S u σ
  · exact symCapBPoint_core_eq hε0 hηM hεM S u σ

private lemma part2C_hemiPlus_mem (v : Euc 2) : sphereS2HemispherePlus v ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm]
  have hd := stereoDenom_ne_zero v
  have hsq : ‖sphereS2HemispherePlus v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphereS2HemispherePlus, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    unfold stereoDenom at hd ⊢; field_simp [hd]; ring
  nlinarith [norm_nonneg (sphereS2HemispherePlus v)]

omit [SecondCountableTopology M] in
lemma swarmW13_part2C_sphereRefl_eq_core (S : CInfFramedSphere M K) (q : SphereS2) :
    swarmV5SphereCoreAt S q 0 = S.core q := by
  change S.extMap (sphereReflectTo q (sphereS2HemispherePlus 0), (0 : Euc 2)) = _
  have h0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  rw [h0, sphereReflectTo_northPole]
  exact S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩

omit [SecondCountableTopology M] in
lemma swarmW13_part2C_sphereLoc_eq_core (S : CInfFramedSphere M K) (q : SphereS2) :
    sphereLocalCoreMap4D S q (sphereLocalCoord4D q) = S.core q := by
  have hmem : sphereLocalParam4D q (sphereLocalCoord4D q) = q.1 := by
    unfold sphereLocalParam4D sphereLocalCoord4D
    have hsq := sphereS2_coord_sq_sum q
    split_ifs with hq2
    · have h1p : 1 + q.1 2 ≠ 0 := by linarith
      have hd : stereoDenom (WithLp.toLp 2 ![q.1 0 / (1 + q.1 2), q.1 1 / (1 + q.1 2)]) =
          2 / (1 + q.1 2) := by
        unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [h1p]; linarith
      ext i; fin_cases i
      · change 2 * (q.1 0 / (1 + q.1 2)) / stereoDenom _ = q.1 0; rw [hd]; field_simp [h1p]
      · change 2 * (q.1 1 / (1 + q.1 2)) / stereoDenom _ = q.1 1; rw [hd]; field_simp [h1p]
      · change (1 - (q.1 0 / (1 + q.1 2)) ^ 2 - (q.1 1 / (1 + q.1 2)) ^ 2) / stereoDenom _ = q.1 2
        rw [hd]; field_simp [h1p]; linarith
    · have h1c : 1 - q.1 2 ≠ 0 := by linarith
      unfold sphereS2HemisphereMinusOriented
      have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))] : Euc 2) 0,
          -(WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), -(q.1 1 / (1 - q.1 2))] : Euc 2) 1] : Euc 2) =
          WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), q.1 1 / (1 - q.1 2)] := by ext j; fin_cases j <;> simp
      rw [harg]
      have hd : stereoDenom (WithLp.toLp 2 ![q.1 0 / (1 - q.1 2), q.1 1 / (1 - q.1 2)]) =
          2 / (1 - q.1 2) := by
        unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [h1c]; linarith
      ext i; fin_cases i
      · change 2 * (q.1 0 / (1 - q.1 2)) / stereoDenom _ = q.1 0; rw [hd]; field_simp [h1c]
      · change 2 * (q.1 1 / (1 - q.1 2)) / stereoDenom _ = q.1 1; rw [hd]; field_simp [h1c]
      · change ((q.1 0 / (1 - q.1 2)) ^ 2 + (q.1 1 / (1 - q.1 2)) ^ 2 - 1) / stereoDenom _ = q.1 2
        rw [hd]; field_simp [h1c]; linarith
  change S.extMap (sphereLocalParam4D q (sphereLocalCoord4D q), 0) = _
  rw [hmem]; exact S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩

lemma swarmW13_part2C_cap_loc_sgn
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) {ε : ℝ} (hε0 : 0 < ε) (hεM : ε ≤ pre.ηM_sym k / 2)
    (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k))
    (s : Bool) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1) (σ : Bool) (β : Euc 2 → M) (y : Euc 2) :
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D S.sphere (swarmW13_part2C_capPt s u σ))
      β (sphereLocalCoord4D (swarmW13_part2C_capPt s u σ)) y =
    (if s then (if σ then (1 : ℤ) else -1) else (if σ then -1 else 1)) *
      manifoldTransverseSign4D P.orient
        (fun x => (swarmW13_part2C_Mdisc pre k s).extMap
          (euc2ProdToEuc4 (x, (symSheetOffset hε0 (pre.hηM_pos k) hεM σ).1))) β u.1 y := by
  cases s
  · exact swarmW13_part2C_symCapA_local_sign_eq P.orient hε0 (pre.hηM_pos k) hεM S u hu σ β y
  · exact swarmW13_part2C_symCapB_local_sign_eq P.orient hε0 (pre.hηM_pos k) hεM S u hu σ β y

lemma swarmW13_part2C_cap_refl_sgn
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) {ε : ℝ} (hε0 : 0 < ε) (hεM : ε ≤ pre.ηM_sym k / 2)
    (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k))
    (s : Bool) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1) (σ : Bool) (β : Euc 2 → M) (y : Euc 2) :
    manifoldTransverseSign4D P.orient
      (swarmV5SphereCoreAt S.sphere (swarmW13_part2C_capPt s u σ)) β 0 y =
    (if s then (if (symCapBPoint u σ).1 = northPoleS2.1 then (1 : ℤ) else if σ then -1 else 1)
     else (if σ then 1 else -1)) *
      manifoldTransverseSign4D P.orient
        (fun x => (swarmW13_part2C_Mdisc pre k s).extMap
          (euc2ProdToEuc4 (x, (symSheetOffset hε0 (pre.hηM_pos k) hεM σ).1))) β u.1 y := by
  cases s
  · exact swarmW13_part2C_symCapA_reflect_sign_eq P.orient hε0 (pre.hηM_pos k) hεM S u hu σ β y
  · exact swarmW13_part2C_symCapB_reflect_sign_eq P.orient hε0 (pre.hηM_pos k) hεM S u hu σ β y

lemma swarmW13_part2C_cap_fill_both
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hεM : ε ≤ pre.ηM_sym k / 2)
    (S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k) ε (pre.ηM_sym k))
    (s : Bool) (u_pos u_neg : ClosedD2) {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      ((swarmW13_part2C_Mdisc pre k s).framing.comp ((closedD2SegPath u_pos u_neg).prodMk
        (closedD2SegPath (symSheetOffset hε0 (pre.hηM_pos k) hεM true)
                         (symSheetOffset hε0 (pre.hηM_pos k) hεM false))))
      γ₂)
    (hH_obs : Disjoint (Set.range H_fib.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4)
    (hH_sm : HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range H_fib.toContinuousMap)) :
    ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2))
      (H : SwarmW09BSegHomotopy M (S.sphere.core.comp γS) γ₂),
      γS swarmUnitI0 = swarmW13_part2C_capPt s u_pos true ∧
      γS swarmUnitI1 = swarmW13_part2C_capPt s u_neg false ∧
      (∀ t, γS t ≠ symHitPole) ∧
      Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range H.toContinuousMap) := by
  have hM_obs := swarmW13_part2C_Mpar_disj_bodyObs fb pre k
  have hRib_obs := pre.ribBox_avoid_bodyObs k
  have hRib_sub : (pre.C_par k).scaledEmbed ''
      (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) ⊆ pre.closedEnvelope k := by
    rintro _ ⟨z, ⟨hz2, _⟩, rfl⟩; exact Or.inr ⟨z, Metric.ball_subset_closedBall hz2, rfl⟩
  cases s
  · obtain ⟨γS, H, h0, h1, hne, hrng⟩ := swarmW13_part2C_sym_ribbonA_fill (pre.hR_par k)
      hε0 (hε1.trans (by norm_num)) (pre.hηM_pos k) hεM
      (fun p hp => pre.hMA_col k p (by linarith)) S u_pos u_neg H_fib
    have hdisj : Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 :=
      (((hM_obs.mono_left Set.subset_union_left).union_left hRib_obs).union_left hH_obs).mono_left
        hrng
    have hmeet : (pre.closedEnvelope k ∩ Set.range H_fib.toContinuousMap).Nonempty := by
      refine ⟨H_fib.toContinuousMap (swarmUnitI0, swarmUnitI0), ?_, ⟨_, rfl⟩⟩
      rw [H_fib.top_eq]; exact Or.inl (Or.inl ⟨_, rfl⟩)
    have hsm : HasControlDiameter r η_fill (Set.range H.toContinuousMap) :=
      (swarmW13_part2C_env_union_small fb pre k hH_sm hmeet).mono
        (hrng.trans (Set.union_subset_union_left _ (Set.union_subset
          (fun _ hx => Or.inl (Or.inl hx)) hRib_sub)))
    exact ⟨γS, H, h0, h1, hne, hdisj, hsm⟩
  · obtain ⟨γS, H, h0, h1, hne, hrng⟩ := swarmW13_part2C_sym_ribbonB_fill (pre.hR_par k)
      hε0 (hε1.trans (by norm_num)) (pre.hηM_pos k) hεM
      (fun p hp => pre.hMB_col k p (by linarith)) S u_pos u_neg H_fib
    have hdisj : Disjoint (Set.range H.toContinuousMap) fb.B.S3.pkg.bodyObstacle_v4 :=
      (((hM_obs.mono_left Set.subset_union_right).union_left hRib_obs).union_left hH_obs).mono_left
        hrng
    have hmeet : (pre.closedEnvelope k ∩ Set.range H_fib.toContinuousMap).Nonempty := by
      refine ⟨H_fib.toContinuousMap (swarmUnitI0, swarmUnitI0), ?_, ⟨_, rfl⟩⟩
      rw [H_fib.top_eq]; exact Or.inl (Or.inr ⟨_, rfl⟩)
    have hsm : HasControlDiameter r η_fill (Set.range H.toContinuousMap) :=
      (swarmW13_part2C_env_union_small fb pre k hH_sm hmeet).mono
        (hrng.trans (Set.union_subset_union_left _ (Set.union_subset
          (fun _ hx => Or.inl (Or.inr hx)) hRib_sub)))
    exact ⟨γS, H, h0, h1, hne, hdisj, hsm⟩

/-- Packaged output of small-`ε` stability for any `symFam` with `0 < ε k ≤ ε_stab k`. -/
structure SwarmW13Part2CSymStabilityOutput
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (ε : fb.B.S3.S.κ → ℝ)
    (sym : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε k) (pre.ηM_sym k)) where
  sym_transverse_U_caps : ∀ k l (b : Bool) (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (if b then discCoreMap4D (fb.U.meridianB_tubed l)
       else discCoreMap4D (fb.U.meridianA_tubed l)) 0 x.1
  sym_transverse_sym : ∀ k l (u v : SphereS2), (k, u) ≠ (l, v) →
    IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (sym k).sphere u)
      (swarmV5SphereCoreAt (sym l).sphere v) 0 0
  sym_pair_fill_U_local : ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M :=
      if b then discCoreMap4D (fb.U.meridianB_tubed l)
      else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} →
        {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1) gMap
          (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1) gMap
          (sphereLocalCoord4D p.1.1) p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  sym_pair_fill_sym_local : ∀ k l,
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(SphereS2, M) := (sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1)
          (sphereLocalCoreMap4D (sym l).sphere (inv p).1.2)
          (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (sym k).sphere p.1.1)
          (sphereLocalCoreMap4D (sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z))
          else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  sym_U_hits_finite : ∀ k l (b : Bool),
    {p : SphereS2 × ClosedD2 | (sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2}.Finite
  sym_pair_fill_U_reflect : SwarmW13Part2CNorthPoleClear fb pre → ∀ k l (b : Bool),
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M :=
      if b then discCoreMap4D (fb.U.meridianB_tubed l)
      else discCoreMap4D (fb.U.meridianA_tubed l)
    ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} →
        {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere (inv p).1.1) gMap 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere p.1.1) gMap 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γS (swarmV5FinalBdyParam z))
          else g (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))
  sym_pair_fill_sym_reflect : SwarmW13Part2CNorthPoleClear fb pre → ∀ k l,
    let f : C(SphereS2, M) := (sym k).sphere.core
    let g : C(SphereS2, M) := (sym l).sphere.core
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere (inv p).1.1)
          (swarmV5SphereCoreAt (sym l).sphere (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5SphereCoreAt (sym k).sphere p.1.1)
          (swarmV5SphereCoreAt (sym l).sphere p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ f p.1 = g p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then f (γ1 (swarmV5FinalBdyParam z))
          else g (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D))

/-- **Transport stability across any thinning `sym'` preserving `.core` verbatim!** -/
theorem SwarmW13Part2CSymStabilityOutput.ofCoreEq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {ε : fb.B.S3.S.κ → ℝ}
    {sym sym' : ∀ k, SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (ε k) (pre.ηM_sym k)}
    (h : SwarmW13Part2CSymStabilityOutput fb pre ε sym)
    (hcore : ∀ k (q : SphereS2),
      (sym' k).sphere.extMap (q.1, 0) = (sym k).sphere.extMap (q.1, 0)) :
    SwarmW13Part2CSymStabilityOutput fb pre ε sym' := by
  have hcp : ∀ k q, (sym' k).sphere.core q = (sym k).sphere.core q := fun k q => by
    change (sym' k).sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) =
      (sym k).sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← (sym' k).sphere.extMap_eq, ← (sym k).sphere.extMap_eq]; exact hcore k q
  have hc : ∀ k, (sym' k).sphere.core = (sym k).sphere.core := fun k =>
    ContinuousMap.ext (hcp k)
  have hrefl : ∀ k u, swarmV5SphereCoreAt (sym' k).sphere u =
      swarmV5SphereCoreAt (sym k).sphere u := fun k u => funext fun v =>
    hcore k ⟨sphereReflectTo u (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere u (part2C_hemiPlus_mem v)⟩
  have hloc : ∀ k u, sphereLocalCoreMap4D (sym' k).sphere u =
      sphereLocalCoreMap4D (sym k).sphere u := fun k u => funext fun v => by
    have hmem : sphereLocalParam4D u v ∈ SphereS2 := by
      unfold sphereLocalParam4D; split_ifs
      · exact part2C_hemiPlus_mem v
      · rw [SphereS2, mem_sphere_zero_iff_norm]; unfold sphereS2HemisphereMinusOriented
        set w : Euc 2 := WithLp.toLp 2 ![v 0, -v 1]; have hd := stereoDenom_ne_zero w
        have hsq : ‖sphereS2HemisphereMinus w‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [sphereS2HemisphereMinus, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          unfold stereoDenom at hd ⊢; field_simp [hd]; ring
        nlinarith [norm_nonneg (sphereS2HemisphereMinus w)]
    exact hcore k ⟨sphereLocalParam4D u v, hmem⟩
  exact {
    sym_transverse_U_caps := fun k l b u x => by
      rw [hrefl k u]; exact h.sym_transverse_U_caps k l b u x
    sym_transverse_sym := fun k l u v hne => by
      rw [hrefl k u, hrefl l v]; exact h.sym_transverse_sym k l u v hne
    sym_pair_fill_U_local := fun k l b => by
      obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h.sym_pair_fill_U_local k l b
      let toO : {p : SphereS2 × ClosedD2 | (sym' k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} →
          {p : SphereS2 × ClosedD2 | (sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
        fun p => ⟨p.1, (hcp k p.1.1).symm.trans p.2⟩
      let ofO : {p : SphereS2 × ClosedD2 | (sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} →
          {p : SphereS2 × ClosedD2 | (sym' k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
        fun p => ⟨p.1, (hcp k p.1.1).trans p.2⟩
      refine ⟨fun p => ofO (inv (toO p)), fun p => Subtype.ext (congrArg (fun x => x.1) (hi (toO p))),
        fun p he => hnf (toO p) (Subtype.ext (congrArg (fun x => x.1) he)),
        fun p => by
          dsimp only [ofO, toO]; rw [hloc k, hloc k]; exact hsgn (toO p),
        fun p => by
          obtain ⟨γS, D, h0, h1, hne, hbdy, hobs, hsm⟩ := hfill (toO p)
          refine ⟨γS, D, h0, h1, hne, fun z => ?_, hobs, hsm⟩
          dsimp only [ofO, toO]; rw [hbdy z]; split_ifs with hz
          · exact (hcp k _).symm
          · rfl⟩
    sym_pair_fill_sym_local := fun k l => by
      obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h.sym_pair_fill_sym_local k l
      let toO : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym' k).sphere.core p.1 = (sym' l).sphere.core p.2} →
          {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym k).sphere.core p.1 = (sym l).sphere.core p.2} :=
        fun p => ⟨p.1, p.2.1, ((hcp k p.1.1).symm.trans p.2.2).trans (hcp l p.1.2)⟩
      let ofO : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym k).sphere.core p.1 = (sym l).sphere.core p.2} →
          {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym' k).sphere.core p.1 = (sym' l).sphere.core p.2} :=
        fun p => ⟨p.1, p.2.1, ((hcp k p.1.1).trans p.2.2).trans (hcp l p.1.2).symm⟩
      refine ⟨fun p => ofO (inv (toO p)), fun p => Subtype.ext (congrArg (fun x => x.1) (hi (toO p))),
        fun p he => hnf (toO p) (Subtype.ext (congrArg (fun x => x.1) he)),
        fun p => by
          dsimp only [ofO, toO]; rw [hloc k, hloc l, hloc k, hloc l]; exact hsgn (toO p),
        fun p => by
          obtain ⟨γ1, γ2, D, h0, h1, h2, h3, hne1, hne2, hbdy, hobs, hsm⟩ := hfill (toO p)
          refine ⟨γ1, γ2, D, h0, h1, h2, h3, hne1, hne2, fun z => ?_, hobs, hsm⟩
          dsimp only [ofO, toO]; rw [hbdy z]; split_ifs with hz
          · exact (hcp k _).symm
          · exact (hcp l _).symm⟩
    sym_U_hits_finite := fun k l b => by
      simp_rw [hc k]; exact h.sym_U_hits_finite k l b
    sym_pair_fill_U_reflect := fun hnp k l b => by
      obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h.sym_pair_fill_U_reflect hnp k l b
      let toO : {p : SphereS2 × ClosedD2 | (sym' k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} →
          {p : SphereS2 × ClosedD2 | (sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
        fun p => ⟨p.1, (hcp k p.1.1).symm.trans p.2⟩
      let ofO : {p : SphereS2 × ClosedD2 | (sym k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} →
          {p : SphereS2 × ClosedD2 | (sym' k).sphere.core p.1 = swarmV5FinalUCore fb l b p.2} :=
        fun p => ⟨p.1, (hcp k p.1.1).trans p.2⟩
      refine ⟨fun p => ofO (inv (toO p)), fun p => Subtype.ext (congrArg (fun x => x.1) (hi (toO p))),
        fun p he => hnf (toO p) (Subtype.ext (congrArg (fun x => x.1) he)),
        fun p => by
          dsimp only [ofO, toO]; rw [hrefl k, hrefl k]; exact hsgn (toO p),
        fun p => by
          obtain ⟨γS, D, h0, h1, hne, hbdy, hobs, hsm⟩ := hfill (toO p)
          refine ⟨γS, D, h0, h1, hne, fun z => ?_, hobs, hsm⟩
          dsimp only [ofO, toO]; rw [hbdy z]; split_ifs with hz
          · exact (hcp k _).symm
          · rfl⟩
    sym_pair_fill_sym_reflect := fun hnp k l => by
      obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h.sym_pair_fill_sym_reflect hnp k l
      let toO : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym' k).sphere.core p.1 = (sym' l).sphere.core p.2} →
          {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym k).sphere.core p.1 = (sym l).sphere.core p.2} :=
        fun p => ⟨p.1, p.2.1, ((hcp k p.1.1).symm.trans p.2.2).trans (hcp l p.1.2)⟩
      let ofO : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym k).sphere.core p.1 = (sym l).sphere.core p.2} →
          {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ (sym' k).sphere.core p.1 = (sym' l).sphere.core p.2} :=
        fun p => ⟨p.1, p.2.1, ((hcp k p.1.1).trans p.2.2).trans (hcp l p.1.2).symm⟩
      refine ⟨fun p => ofO (inv (toO p)), fun p => Subtype.ext (congrArg (fun x => x.1) (hi (toO p))),
        fun p he => hnf (toO p) (Subtype.ext (congrArg (fun x => x.1) he)),
        fun p => by
          dsimp only [ofO, toO]; rw [hrefl k, hrefl l, hrefl k, hrefl l]; exact hsgn (toO p),
        fun p => by
          obtain ⟨γ1, γ2, D, h0, h1, h2, h3, hne1, hne2, hbdy, hobs, hsm⟩ := hfill (toO p)
          refine ⟨γ1, γ2, D, h0, h1, h2, h3, hne1, hne2, fun z => ?_, hobs, hsm⟩
          dsimp only [ofO, toO]; rw [hbdy z]; split_ifs with hz
          · exact (hcp k _).symm
          · exact (hcp l _).symm⟩ }

/-- **R4 Formal Audit Theorem (`swarmW13_part2C_northPole_sign_obstruction`)**:
Whenever a symmetric contraction sphere `symFam.sph k` satisfies `SwarmW13Part2CSymStabilityOutput`
and hits `U l b` at `northPoleS2` with a unique preimage `x₀ : ClosedD2`, **NO** sign-reversing
involution exists for `swarmV5SphereCoreAt` on `{p | sym_k p.1 = U_{l,b} p.2}` (even though an
orientation-consistent `sphereLocalCoreMap4D` involution exists unconditionally!).
Replacing `swarmV5SphereCoreAt` by `sphereLocalCoreMap4D` in `SwarmV5FinalM2.sym_pair_fill_{U,sym}`
removes this 1-point Householder parity jump (`det = +1` at `northPoleS2` vs `det = -1` elsewhere). -/
theorem swarmW13_part2C_northPole_sign_obstruction
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    {ε : fb.B.S3.S.κ → ℝ} (hε0 : ∀ k, 0 < ε k) (hεM : ∀ k, ε k ≤ pre.ηM_sym k / 2)
    (symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε)
    (hStab : SwarmW13Part2CSymStabilityOutput fb pre ε symFam.sph)
    (k l : fb.B.S3.S.κ) (b : Bool) (x₀ : ClosedD2)
    (hHit0 : (symFam.sph k).sphere.core northPoleS2 = swarmV5FinalUCore fb l b x₀)
    (hUniq0 : ∀ x : ClosedD2,
      (symFam.sph k).sphere.core northPoleS2 = swarmV5FinalUCore fb l b x → x = x₀) :
    let f : C(SphereS2, M) := (symFam.sph k).sphere.core
    let g : C(ClosedD2, M) := swarmV5FinalUCore fb l b
    let gMap : Euc 2 → M :=
      if b then discCoreMap4D (fb.U.meridianB_tubed l)
      else discCoreMap4D (fb.U.meridianA_tubed l)
    ¬ ∃ inv : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} →
        {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
        Function.Involutive inv ∧
        ∀ p, decide (0 < manifoldTransverseSign4D P.orient
            (swarmV5SphereCoreAt (symFam.sph k).sphere (inv p).1.1) gMap 0 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1) gMap 0 p.1.2.1)) := by
  classical
  intro f g gMap
  let : Fintype {p : SphereS2 × ClosedD2 | f p.1 = g p.2} :=
    (hStab.sym_U_hits_finite k l b).fintype
  obtain ⟨inv₀, hinv₀, _, hP, _⟩ := hStab.sym_pair_fill_U_local k l b
  let P_sgn (p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2}) : Bool :=
    decide (0 < manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (symFam.sph k).sphere p.1.1) gMap
      (sphereLocalCoord4D p.1.1) p.1.2.1)
  let Q_sgn (p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2}) : Bool :=
    decide (0 < manifoldTransverseSign4D P.orient
      (swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1) gMap 0 p.1.2.1)
  let p₀ : {p : SphereS2 × ClosedD2 | f p.1 = g p.2} := ⟨(northPoleS2, x₀), hHit0⟩
  have hrel : ∀ p : {p : SphereS2 × ClosedD2 | f p.1 = g p.2},
      Q_sgn p = if p.1.1 = northPoleS2 then P_sgn p else !P_sgn p := by
    intro p
    have hnotMod : ¬ (1 / 128 < symRadSqB p.1.1.1 ∧ 1 / 128 < symRadSqA p.1.1.1) := fun ⟨hB, hA⟩ =>
      symFam.model_disj_U k l b p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩ hB hA (by
        change f p.1.1 ∈ _; rw [p.2]
        cases b
        · exact (fb.U.meridianA_tubed l).range_core_subset ⟨p.1.2, rfl⟩
        · exact (fb.U.meridianB_tubed l).range_core_subset ⟨p.1.2, rfl⟩)
    obtain ⟨s, u, σ, hu_le, hq⟩ := swarmW13_part2C_capPt_decomp128 hnotMod
    have hu_lt : ‖(u : Euc 2)‖ < 1 := hu_le.trans_lt (by
      have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)])
    have htr : manifoldTransverseSign4D P.orient
        (swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1) gMap 0 p.1.2.1 ≠ 0 := by
      have hEq : swarmV5SphereCoreAt (symFam.sph k).sphere p.1.1 0 = gMap p.1.2.1 :=
        (swarmW13_part2C_sphereRefl_eq_core _ _).trans
          (p.2.trans (by cases b <;> exact (discCoreMap4D_eq_core _ _).symm))
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mpr
        (hStab.sym_transverse_U_caps k l b p.1.1 p.1.2)
    dsimp only [P_sgn, Q_sgn]; rw [hq] at htr ⊢
    cases s
    · have hne : symCapAPoint u σ ≠ northPoleS2 := fun h =>
        swarmW13_part2C_symCapA_ne_northPole u σ (congrArg Subtype.val h)
      simp only [swarmW13_part2C_capPt, Bool.false_eq_true, ↓reduceIte, hne] at htr ⊢
      rw [swarmW13_part2C_symCapA_reflect_sign_eq P.orient (hε0 k) (pre.hηM_pos k) (hεM k)
            (symFam.sph k) u hu_lt σ,
          swarmW13_part2C_symCapA_local_sign_eq P.orient (hε0 k) (pre.hηM_pos k) (hεM k)
            (symFam.sph k) u hu_lt σ]
      rw [swarmW13_part2C_symCapA_reflect_sign_eq P.orient (hε0 k) (pre.hηM_pos k) (hεM k)
            (symFam.sph k) u hu_lt σ] at htr
      have hnz := right_ne_zero_of_mul htr
      cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
      · exact swarmW13_part2C_decide_neg_int hnz
      · by_cases ha : 0 < manifoldTransverseSign4D P.orient
            (fun x => (pre.MA_par k).extMap
              (euc2ProdToEuc4 (x, (symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) true).1)))
            gMap u.1 p.1.2.1 <;> simp [ha] <;> omega
    · simp only [swarmW13_part2C_capPt, ↓reduceIte] at htr ⊢
      rw [swarmW13_part2C_symCapB_reflect_sign_eq P.orient (hε0 k) (pre.hηM_pos k) (hεM k)
            (symFam.sph k) u hu_lt σ,
          swarmW13_part2C_symCapB_local_sign_eq P.orient (hε0 k) (pre.hηM_pos k) (hεM k)
            (symFam.sph k) u hu_lt σ]
      rw [swarmW13_part2C_symCapB_reflect_sign_eq P.orient (hε0 k) (pre.hηM_pos k) (hεM k)
            (symFam.sph k) u hu_lt σ] at htr
      have hnz := right_ne_zero_of_mul htr
      by_cases hnp : symCapBPoint u σ = northPoleS2
      · have hv : (symCapBPoint u σ).1 = northPoleS2.1 := congrArg Subtype.val hnp
        have hσt : σ = true := ((swarmW13_part2C_symCapB_eq_northPole_iff u σ).mp hv).2
        subst hσt; simp only [hnp, ↓reduceIte]
      · have hv : (symCapBPoint u σ).1 ≠ northPoleS2.1 := fun h => hnp (Subtype.ext h)
        simp only [hnp, hv, ↓reduceIte]
        cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
        · by_cases ha : 0 < manifoldTransverseSign4D P.orient
              (fun x => (pre.MB_par k).extMap
                (euc2ProdToEuc4 (x, (symSheetOffset (hε0 k) (pre.hηM_pos k) (hεM k) false).1)))
              gMap u.1 p.1.2.1 <;> simp [ha] <;> omega
        · exact swarmW13_part2C_decide_neg_int hnz
  exact swarmW13_part2C_no_invol_of_single_flip P_sgn Q_sgn inv₀ hinv₀ hP p₀
    (by simpa [p₀] using hrel p₀)
    (fun p hne => by
      have hq : p.1.1 ≠ northPoleS2 :=
        fun h => hne (Subtype.ext (Prod.ext h (hUniq0 p.1.2 (h ▸ p.2))))
      simpa [hq] using hrel p)

end SymStabilityHelpers

end Poincare4DModern.Core
