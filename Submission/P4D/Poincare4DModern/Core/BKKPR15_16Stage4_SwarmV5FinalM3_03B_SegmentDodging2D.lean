import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_03_StabilityAndHitSetup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Frontier #2 Final M3 Part 03B: Elementary 2D Segment-Dodging & Thinned 30-Field Assembly (`SwarmV5FinalM3_03B_SegmentDodging2D`)

Contains:
1. `swarmV5FinalM3_exists_point_avoid_finite_segments`: parabola-vs-line proof that every open ball
   in `Euc 2` contains a point avoiding finitely many affine lines.
2. `swarmV5FinalM3_exists_dodge_diffeo`: compactly supported `C^∞` 2D diffeomorphism `ψ : Euc 2 ≃ₜ Euc 2`
   moving finitely many hit centers `X i` inside disjoint balls `Metric.ball (X i) (ρ i)` so that
   `ψ.symm (X i)` avoids all finitely many affine lines while fixing `(⋃ i, ball (X i) (ρ i))ᶜ`.
3. `swarmV5FinalM3_build_tubedCapsPackage_thinned`: 30-field assembly of
   `SwarmV5TubedCapsPackage m2.S3'` allowing inner-disc reparameterizations and normal-fiber
   thinning inside `{‖q.1‖ < 1 / 2}`.

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SegmentDodging2D

private lemma swarmV5FinalM3_line_inter_parabola_finite (c a b : Euc 2) {r : ℝ} :
    {t : ℝ | t ∈ Set.Ioo (0 : ℝ) (min (r / 4) 1) ∧
      ∃ s : ℝ, c + WithLp.toLp 2 ![t, t ^ 2] = (1 - s) • a + s • b}.Finite := by
  let d : Euc 2 := b - a
  let w : Euc 2 := c - a
  by_cases hd0 : d 0 = 0
  · refine (Set.finite_singleton (-w 0)).subset ?_
    rintro t ⟨_, s, hs⟩
    have h0 : c 0 + t = (1 - s) * a 0 + s * b 0 := by simpa using congrArg (fun z : Euc 2 => z 0) hs
    have hba : b 0 = a 0 := sub_eq_zero.mp hd0
    rw [hba] at h0
    rw [Set.mem_singleton_iff]; change t = -(c 0 - a 0); linarith
  · let P : Polynomial ℝ := Polynomial.C (d 0) * Polynomial.X ^ 2 -
        Polynomial.C (d 1) * Polynomial.X + Polynomial.C (d 0 * w 1 - d 1 * w 0)
    have hPne : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff 2) h0
      simp [P] at hcoeff
      exact hd0 hcoeff
    refine (P.roots.toFinset.finite_toSet).subset fun t ⟨_, s, hs⟩ => ?_
    have h0 : c 0 + t = (1 - s) * a 0 + s * b 0 := by simpa using congrArg (fun z : Euc 2 => z 0) hs
    have h1 : c 1 + t ^ 2 = (1 - s) * a 1 + s * b 1 := by simpa using congrArg (fun z : Euc 2 => z 1) hs
    have hrt : d 0 * t ^ 2 - d 1 * t + (d 0 * w 1 - d 1 * w 0) = 0 := by
      have hd0' : d 0 = b 0 - a 0 := rfl
      have hd1' : d 1 = b 1 - a 1 := rfl
      have hw0' : w 0 = c 0 - a 0 := rfl
      have hw1' : w 1 = c 1 - a 1 := rfl
      rw [hd0', hd1', hw0', hw1']; linear_combination (b 0 - a 0) * h1 - (b 1 - a 1) * h0
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
      Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    exact hrt

/-- Every nonempty open ball `Metric.ball c r ⊆ Euc 2` contains a point avoiding any finite
collection of affine lines. -/
lemma swarmV5FinalM3_exists_point_avoid_finite_segments
    {c : Euc 2} {r : ℝ} (hr : 0 < r) {N : ℕ} (segs : Fin N → Euc 2 × Euc 2) :
    ∃ q ∈ Metric.ball c r, ∀ j : Fin N, ∀ s : ℝ, q ≠ (1 - s) • (segs j).1 + s • (segs j).2 := by
  let m : ℝ := min (r / 4) 1
  have hm_pos : 0 < m := lt_min (by positivity) zero_lt_one
  have hbad_fin : (⋃ j : Fin N, {t : ℝ | t ∈ Set.Ioo (0 : ℝ) m ∧
      ∃ s : ℝ, c + WithLp.toLp 2 ![t, t ^ 2] = (1 - s) • (segs j).1 + s • (segs j).2}).Finite :=
    Set.finite_iUnion fun j => swarmV5FinalM3_line_inter_parabola_finite c (segs j).1 (segs j).2
  obtain ⟨t, ht_in, ht_not⟩ := ((Set.Ioo_infinite hm_pos).sdiff hbad_fin).nonempty
  refine ⟨c + WithLp.toLp 2 ![t, t ^ 2], ?_, fun j s hs => ht_not (mem_iUnion.mpr ⟨j, ht_in, s, hs⟩)⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  have ht0 : 0 < t := ht_in.1
  have ht1 : t < 1 := ht_in.2.trans_le (min_le_right _ _)
  have htr : t < r / 4 := ht_in.2.trans_le (min_le_left _ _)
  have hsq : ‖(WithLp.toLp 2 ![t, t ^ 2] : Euc 2)‖ ^ 2 = t ^ 2 + t ^ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; ring
  have ht2_le : t ^ 2 ≤ r ^ 2 / 16 := by nlinarith
  have ht4_le : t ^ 4 ≤ t ^ 2 := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg t]
  have hlt : t ^ 2 + t ^ 4 < r ^ 2 := by nlinarith [sq_pos_of_pos hr]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![t, t ^ 2] : Euc 2)]

/-- **Compactly Supported 2D Segment-Dodging Diffeomorphism**:
Moves each of finitely many hit centers `X i` inside disjoint open balls `Metric.ball (X i) (ρ i)`
so `ψ.symm (X i) ∈ Metric.ball (X i) (ρ i / 4)` avoids all finitely many affine lines `segs j`,
fixing `(⋃ i, Metric.ball (X i) (ρ i))ᶜ` identically. -/
theorem swarmV5FinalM3_exists_dodge_diffeo
    {m N : ℕ} (X : Fin m → Euc 2) (ρ : Fin m → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hdisj : Pairwise fun i j => Disjoint (Metric.ball (X i) (ρ i)) (Metric.ball (X j) (ρ j)))
    (segs : Fin N → Euc 2 × Euc 2) :
    ∃ ψ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      (∀ u : Euc 2, (∀ i, ρ i ≤ ‖u - X i‖) → ψ u = u ∧ ψ.symm u = u) ∧
      (∀ i (u : Euc 2), u ∈ Metric.ball (X i) (ρ i) →
        ψ u ∈ Metric.ball (X i) (ρ i) ∧ ψ.symm u ∈ Metric.ball (X i) (ρ i)) ∧
      (∀ i, ψ.symm (X i) ∈ Metric.ball (X i) (ρ i / 4) ∧
        ∀ j : Fin N, ∀ s : ℝ, ψ.symm (X i) ≠ (1 - s) • (segs j).1 + s • (segs j).2) := by
  classical
  have hpt : ∀ i : Fin m, ∃ q ∈ Metric.ball (X i) (ρ i / 4),
      ∀ j : Fin N, ∀ s : ℝ, q ≠ (1 - s) • (segs j).1 + s • (segs j).2 := fun i =>
    swarmV5FinalM3_exists_point_avoid_finite_segments (div_pos (hρ_pos i) (by norm_num)) segs
  choose q hq_in hq_av using hpt
  have hstep : ∀ i : Fin m, ∃ φ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧
      φ (q i) = X i ∧ ∀ u, ρ i ≤ ‖u - X i‖ → φ u = u ∧ φ.symm u = u := fun i =>
    swarmW10_slide2D_in_ball (hρ_pos i) (hq_in i)
      (Metric.mem_ball_self (div_pos (hρ_pos i) (by norm_num)))
  choose φ hφ_cd hφ_inv hφ_at hφ_out using hstep
  have hφ_in_ball : ∀ i u, u ∈ Metric.ball (X i) (ρ i) →
      φ i u ∈ Metric.ball (X i) (ρ i) ∧ (φ i).symm u ∈ Metric.ball (X i) (ρ i) := fun i u hu => by
    constructor <;> by_contra hnot <;> rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    · have he := (hφ_out i (φ i u) hnot).2; rw [(φ i).symm_apply_apply] at he
      rw [Metric.mem_ball, dist_eq_norm] at hu; rw [← he] at hnot; linarith
    · have he := (hφ_out i ((φ i).symm u) hnot).1; rw [(φ i).apply_symm_apply] at he
      rw [Metric.mem_ball, dist_eq_norm] at hu; rw [← he] at hnot; linarith
  have hcomp : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ ψ : Euc 2 ≃ₜ Euc 2,
        ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
        (∀ u, (∀ i : Fin m, i.1 < k → ρ i ≤ ‖u - X i‖) → ψ u = u ∧ ψ.symm u = u) ∧
        (∀ i : Fin m, i.1 < k → ∀ u ∈ Metric.ball (X i) (ρ i),
          ψ u = φ i u ∧ ψ.symm u = (φ i).symm u) := by
    intro k; induction k with
    | zero =>
      intro _; exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ => ⟨rfl, rfl⟩,
        fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkm
      obtain ⟨ψ₀, h0_cd, h0_inv, h0_out, h0_in⟩ := ih (Nat.le_of_succ_le hkm)
      let idx : Fin m := ⟨k, hkm⟩
      let ψ : Euc 2 ≃ₜ Euc 2 := ψ₀.trans (φ idx)
      refine ⟨ψ, (hφ_cd idx).comp h0_cd, h0_inv.comp (hφ_inv idx), ?_, ?_⟩
      · intro u hu
        have h0u := h0_out u fun i hi => hu i (Nat.lt_succ_of_lt hi)
        have hiu := hφ_out idx u (hu idx (Nat.lt_succ_self k))
        exact ⟨by change φ idx (ψ₀ u) = u; rw [h0u.1, hiu.1],
               by change ψ₀.symm ((φ idx).symm u) = u; rw [hiu.2, h0u.2]⟩
      · intro i hi u hu
        by_cases hik : i = idx
        · subst hik
          have hu_not_prev : ∀ j : Fin m, j.1 < k → ρ j ≤ ‖u - X j‖ := fun j hj => by
            by_contra hlt; push Not at hlt
            exact Set.disjoint_left.mp (hdisj (fun h => Nat.ne_of_lt hj (congrArg Fin.val h)))
              (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)) hu
          have h0u := h0_out u hu_not_prev
          have hinv_in := (hφ_in_ball idx u hu).2
          have hinv_not_prev : ∀ j : Fin m, j.1 < k → ρ j ≤ ‖(φ idx).symm u - X j‖ := fun j hj => by
            by_contra hlt; push Not at hlt
            exact Set.disjoint_left.mp (hdisj (fun h => Nat.ne_of_lt hj (congrArg Fin.val h)))
              (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)) hinv_in
          exact ⟨by change φ idx (ψ₀ u) = φ idx u; rw [h0u.1],
                 by change ψ₀.symm ((φ idx).symm u) = (φ idx).symm u; exact (h0_out _ hinv_not_prev).2⟩
        · have hilt : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => hik (Fin.ext h))
          have h0u := h0_in i hilt u hu
          have hfwd_in := (hφ_in_ball i u hu).1
          have hfwd_out : ρ idx ≤ ‖φ i u - X idx‖ := by
            by_contra hlt; push Not at hlt
            exact Set.disjoint_left.mp (hdisj hik) hfwd_in
              (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt))
          have hu_out : ρ idx ≤ ‖u - X idx‖ := by
            by_contra hlt; push Not at hlt
            exact Set.disjoint_left.mp (hdisj hik) hu
              (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt))
          exact ⟨by change φ idx (ψ₀ u) = φ i u; rw [h0u.1]; exact (hφ_out idx _ hfwd_out).1,
                 by change ψ₀.symm ((φ idx).symm u) = (φ i).symm u; rw [(hφ_out idx _ hu_out).2, h0u.2]⟩
  obtain ⟨ψ, hcd, hinv, hout, hin⟩ := hcomp m le_rfl
  refine ⟨ψ, hcd, hinv, fun u hu => hout u (fun i _ => hu i),
    fun i u hu => by
      obtain ⟨h1, h2⟩ := hin i i.2 u hu; rw [h1, h2]; exact hφ_in_ball i u hu,
    fun i => ?_⟩
  have hX_in : X i ∈ Metric.ball (X i) (ρ i) := Metric.mem_ball_self (hρ_pos i)
  have hsymm_eq : ψ.symm (X i) = q i := by
    rw [(hin i i.2 (X i) hX_in).2, ← hφ_at i, (φ i).symm_apply_apply]
  rw [hsymm_eq]; exact ⟨hq_in i, hq_av i⟩

end SegmentDodging2D

section ThinnedAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- **28-of-30 Unconditional Core-and-Framing Package (`SwarmV5FinalM3Thinned28 fb pre m2`)**:
Accepts normal-fiber thinning and inner `ball 0 (1/2)` reparameterizations (`U.framing '' {‖q.1‖ < 1/2}`
placed inside `added k b`), covering ALL 28/30 non-Clause-6 fields of `SwarmV5TubedCapsPackage m2.S3'`. -/
structure SwarmV5FinalM3Thinned28
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre) where
  D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisA
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisB
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capA_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capA k).extMap (handleToEuc4 p)) ∘ (D_capA k).extMap) (handleToEuc4 p))
  D_capB_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capB k).extMap (handleToEuc4 p)) ∘ (D_capB k).extMap) (handleToEuc4 p))
  pipeSet : fb.B.S3.S.κ → Bool → Set M
  hitIdx : fb.B.S3.S.κ → Bool → Set fb.B.S3.S.κ
  hitIdx_meets : ∀ k b l, l ∈ hitIdx k b →
    (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ∩
      Set.range (m2.W' l).framing).Nonempty
  D_cap_outer_eq : ∀ k (b : Bool) (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p
  D_cap_inner_sub : ∀ k (b : Bool) (p : StandardHandle), ‖(p.1 : Euc 2)‖ < 1 / 2 →
    (if b then (D_capB k).framing else (D_capA k).framing) p ∈
      ((if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ''
        {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2}) ∪
      pipeSet k b ∪ ⋃ l ∈ hitIdx k b, Set.range (m2.sym l).sphere.framing
  D_cap_inner_core_sub : ∀ k (b : Bool) (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
    (if b then (D_capB k).core else (D_capA k).core) x ∈
      (swarmV5FinalUCore fb k b '' {y : ClosedD2 | ‖(y : Euc 2)‖ < 1 / 2}) ∪
      pipeSet k b ∪ ⋃ l ∈ hitIdx k b, Set.range (m2.sym l).sphere.framing
  pipeSet_sub_W' : ∀ k b, pipeSet k b ⊆ ⋃ l ∈ hitIdx k b, Set.range (m2.W' l).framing
  pipeSet_avoid_bodyPunc : ∀ k b l, Disjoint (pipeSet k b)
    ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing)
  pipeSet_avoid_collar : ∀ k b l,
    Disjoint (pipeSet k b) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  pipeSet_avoid_outer_meridian : ∀ k b l b', Disjoint (pipeSet k b)
    (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  cap_whitney_clear : ∀ k (b : Bool),
    Disjoint (Set.range (if b then (D_capB k).framing else (D_capA k).framing))
      (⋃ l, Set.range (m2.W' l).core)
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k))
      (if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)) x.1 y.1

/-- Complete 30-field assembly of `SwarmV5TubedCapsPackage m2.S3'` from `SwarmV5FinalM3Thinned28`
plus fields #29–30 (`distinct_pair_fill`, `self_pair_fill`). -/
def swarmV5FinalM3_build_tubedCapsPackage_thinned
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2 fb pre} (t28 : SwarmV5FinalM3Thinned28 fb pre m2)
    (hDist : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
      let f : C(ClosedD2, M) := if b then (t28.D_capB k).core else (t28.D_capA k).core
      let g : C(ClosedD2, M) := if b' then (t28.D_capB l).core else (t28.D_capA l).core
      let fMap : Euc 2 → M := if b then discCoreMap4D (t28.D_capB k) else discCoreMap4D (t28.D_capA k)
      let gMap : Euc 2 → M := if b' then discCoreMap4D (t28.D_capB l) else discCoreMap4D (t28.D_capA l)
      ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)))
    (hSelf : ∀ k (b : Bool),
      let f : C(ClosedD2, M) := if b then (t28.D_capB k).core else (t28.D_capA k).core
      let fMap : Euc 2 → M := if b then discCoreMap4D (t28.D_capB k) else discCoreMap4D (t28.D_capA k)
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2}, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))) :
    SwarmV5TubedCapsPackage m2.S3' := by
  let U_in (k : fb.B.S3.S.κ) (b : Bool) : Set M :=
    (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ''
      {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2}
  let addedF (k : fb.B.S3.S.κ) (b : Bool) : Set M :=
    U_in k b ∪ t28.pipeSet k b ∪ ⋃ l ∈ t28.hitIdx k b, Set.range (m2.sym l).sphere.framing
  let U_k (k : fb.B.S3.S.κ) : Set M :=
    (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.U.meridianA_tubed k).framing ∪ Set.range (fb.U.meridianB_tubed k).framing
  let WEnv (l : fb.B.S3.S.κ) : Set M := Set.range (m2.W' l).framing ∪ pre.closedEnvelope l
  have hCap_cases : ∀ k (b : Bool) (p : StandardHandle),
      (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p =
        fb.B.S3.pkg.rawMeridianFraming k b p ∨
      (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p ∈ addedF k b := fun k b p => by
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · left; rw [t28.D_cap_outer_eq k b p hp]
      cases b; exact fb.U.meridianA_tubed_outer_eq k p hp; exact fb.U.meridianB_tubed_outer_eq k p hp
    · right; exact t28.D_cap_inner_sub k b p (not_le.mp hp)
  have hUin_outer : ∀ k l b b', Disjoint (U_in k b)
      (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    intro k l b b'; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, hEq⟩
    have hcoe : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) q =
        (if b then ⇑(fb.U.meridianB_tubed k).framing else ⇑(fb.U.meridianA_tubed k).framing) q := by cases b <;> rfl
    rcases fb.U.cap_cases k b q with hraw | hadd
    · rw [← hcoe, hraw] at hEq
      by_cases hkl : k = l
      · subst hkl
        by_cases hbb : b = b'
        · subst hbb
          have hqp : p = q := by
            cases b; exact fb.B.S3.pkg.meridianA_framing_injective k hEq
            exact fb.B.S3.pkg.meridianB_framing_injective k hEq
          rw [hqp] at hp; exact not_lt_of_ge (Set.mem_ofPred.mp hp) (Set.mem_ofPred.mp hq)
        · cases b <;> cases b'
          · exact hbb rfl
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridians_disjoint ⟨q, rfl⟩ ⟨p, hEq⟩
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridians_disjoint ⟨p, hEq⟩ ⟨q, rfl⟩
          · exact hbb rfl
      · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hkl)
          (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨q, rfl⟩)
          (hEq ▸ fb.B.S3.pkg.rawMeridianFraming_subset_imgBall l b' ⟨p, rfl⟩)
    · exact Set.disjoint_left.mp (fb.U.added_outer_meridian k l b b') hadd ⟨p, hp, hEq.trans hcoe.symm⟩
  have hUin_forBody : ∀ k l, k ≠ l → ∀ b,
      Disjoint (U_in k b) (fb.B.S3.pkg.lift l).model.toThickened.thickening := by
    intro k l hkl b; rw [Set.disjoint_left]; rintro _ ⟨q, _, rfl⟩ hth
    have hcoe : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) q =
        (if b then ⇑(fb.U.meridianB_tubed k).framing else ⇑(fb.U.meridianA_tubed k).framing) q := by cases b <;> rfl
    rcases fb.U.cap_cases k b q with hraw | hadd
    · rw [← hcoe, hraw] at hth
      exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hkl)
        (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨q, rfl⟩)
        (fb.B.S3.pkg.body_and_puncture_subset_imgBall l (Or.inl hth))
    · exact Set.disjoint_left.mp (fb.U.added_foreign_body k l hkl b) hadd (hcoe.symm ▸ hth)
  have hUin_punc : ∀ k l b,
      Disjoint (U_in k b) (Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) := by
    intro k l b; rw [Set.disjoint_left]; rintro _ ⟨q, _, rfl⟩ hpunc
    have hcoe : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) q =
        (if b then ⇑(fb.U.meridianB_tubed k).framing else ⇑(fb.U.meridianA_tubed k).framing) q := by cases b <;> rfl
    rcases fb.U.cap_cases k b q with hraw | hadd
    · rw [← hcoe, hraw] at hpunc
      by_cases hkl : k = l
      · subst hkl; cases b
        · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridianA_disjoint_puncture ⟨q, rfl⟩ hpunc
        · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridianB_disjoint_puncture ⟨q, rfl⟩ hpunc
      · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hkl)
          (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨q, rfl⟩)
          (fb.B.S3.pkg.body_and_puncture_subset_imgBall l (Or.inr hpunc))
    · exact Set.disjoint_left.mp (fb.U.added_puncture k l b) hadd (hcoe.symm ▸ hpunc)
  have hAdd_outer : ∀ k l b b', Disjoint (addedF k b)
      (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    fun k l b b' => ((hUin_outer k l b b').union_left (t28.pipeSet_avoid_outer_meridian k b l b')).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ => m2.sym_avoid_outer_meridian m l b')
  have hAdd_forBody : ∀ k l, k ≠ l → ∀ b,
      Disjoint (addedF k b) (fb.B.S3.pkg.lift l).model.toThickened.thickening :=
    fun k l hkl b => ((hUin_forBody k l hkl b).union_left
      ((t28.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_left)).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ =>
        (swarmV5FinalM3_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_left)
  have hAdd_punc : ∀ k l b,
      Disjoint (addedF k b) (Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) :=
    fun k l b => ((hUin_punc k l b).union_left
      ((t28.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_right)).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ =>
        (swarmV5FinalM3_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_right)
  have hCap_clear : ∀ k (b : Bool),
      Disjoint (Set.range (if b then (t28.D_capB k).framing else (t28.D_capA k).framing))
        (stage3WhitneyObstacle P fb.B.S3.S.F') := fun k b => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hobs
    have hcoe : (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p =
        (if b then ⇑(t28.D_capB k).framing else ⇑(t28.D_capA k).framing) p := by cases b <;> rfl
    rw [← hcoe] at hobs
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · rw [t28.D_cap_outer_eq k b p hp] at hobs; cases b
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_clear k) ⟨p, rfl⟩ hobs
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_clear k) ⟨p, rfl⟩ hobs
    · rcases t28.D_cap_inner_sub k b p (not_le.mp hp) with (⟨q, _, hq⟩ | hP) | hS
      · rw [← hq] at hobs; cases b
        · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_clear k) ⟨q, rfl⟩ hobs
        · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_clear k) ⟨q, rfl⟩ hobs
      · obtain ⟨l, _, hW⟩ := mem_iUnion₂.mp (t28.pipeSet_sub_W' k b hP)
        exact Set.disjoint_left.mp (m2.W' l).disjoint_K hW hobs
      · obtain ⟨l, _, hSl⟩ := mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_obs m2 l) hSl hobs
  have hCap_collar : ∀ k l (b : Bool),
      Disjoint (Set.range (if b then (t28.D_capB k).framing else (t28.D_capA k).framing))
        (Set.range (fb.B.S3.S.outerCollar l).collarMap) := fun k l b => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hcol
    have hcoe : (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p =
        (if b then ⇑(t28.D_capB k).framing else ⇑(t28.D_capA k).framing) p := by cases b <;> rfl
    rw [← hcoe] at hcol
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · rw [t28.D_cap_outer_eq k b p hp] at hcol; cases b
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_collar_clear k l) ⟨p, rfl⟩ hcol
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_collar_clear k l) ⟨p, rfl⟩ hcol
    · rcases t28.D_cap_inner_sub k b p (not_le.mp hp) with (⟨q, _, hq⟩ | hP) | hS
      · rw [← hq] at hcol; cases b
        · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_collar_clear k l) ⟨q, rfl⟩ hcol
        · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_collar_clear k l) ⟨q, rfl⟩ hcol
      · exact Set.disjoint_left.mp (t28.pipeSet_avoid_collar k b l) hP hcol
      · obtain ⟨m, _, hSm⟩ := mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (m2.sym_avoid_collar m l) hSm hcol
  have hCap_int_core : ∀ k (b : Bool),
      Disjoint ((if b then (t28.D_capB k).core else (t28.D_capA k).core) ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (fb.B.S3.pkg.lift k).model.toThickened.coreSurface := fun k b => by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hcore
    have hcoe : (if b then (t28.D_capB k).core else (t28.D_capA k).core) x =
        (if b then ⇑(t28.D_capB k).core else ⇑(t28.D_capA k).core) x := by cases b <;> rfl
    rw [← hcoe] at hcore
    have hthick := (fb.B.S3.pkg.lift k).model.toThickened.coreSurface_subset hcore
    by_cases hxh : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖
    · have hout := t28.D_cap_outer_eq k b (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxh
      cases b
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_int_disj_core k) ⟨x, hx, hout.symm⟩ hcore
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_int_disj_core k) ⟨x, hx, hout.symm⟩ hcore
    · rcases t28.D_cap_inner_core_sub k b x (not_le.mp hxh) with (⟨y, hy, hyEq⟩ | hP) | hS
      · cases b
        · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_int_disj_core k)
            ⟨y, by change ‖(y : Euc 2)‖ < 1; linarith [show ‖(y : Euc 2)‖ < 1 / 2 from hy], hyEq⟩ hcore
        · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_int_disj_core k)
            ⟨y, by change ‖(y : Euc 2)‖ < 1; linarith [show ‖(y : Euc 2)‖ < 1 / 2 from hy], hyEq⟩ hcore
      · exact Set.disjoint_left.mp (t28.pipeSet_avoid_bodyPunc k b k) hP (Or.inl hthick)
      · obtain ⟨m, _, hSm⟩ := mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_orig_body_punc m2 m k) hSm (Or.inl hthick)
  have hStar_sub : ∀ k, (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (t28.D_capA k).framing ∪ Set.range (t28.D_capB k).framing ⊆
      U_k k ∪ ⋃ l ∈ {l : fb.B.S3.S.κ | (U_k k ∩ WEnv l).Nonempty}, WEnv l := fun k y hy => by
    have hHit_mem : ∀ (b : Bool) (l : fb.B.S3.S.κ), l ∈ t28.hitIdx k b →
        (U_k k ∩ WEnv l).Nonempty := fun b l hl => by
      obtain ⟨z, hzU, hzW⟩ := t28.hitIdx_meets k b l hl
      refine ⟨z, ?_, Or.inl hzW⟩; cases b; exact Or.inl (Or.inr hzU); exact Or.inr hzU
    have hbranch : ∀ (b : Bool) (p : StandardHandle),
        (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p ∈
          U_k k ∪ ⋃ l ∈ {l : fb.B.S3.S.κ | (U_k k ∩ WEnv l).Nonempty}, WEnv l := fun b p => by
      by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
      · rw [t28.D_cap_outer_eq k b p hp]; left; cases b
        · exact Or.inl (Or.inr ⟨p, rfl⟩)
        · exact Or.inr ⟨p, rfl⟩
      · rcases t28.D_cap_inner_sub k b p (not_le.mp hp) with (⟨q, _, hq⟩ | hP) | hS
        · left; rw [← hq]; cases b; exact Or.inl (Or.inr ⟨q, rfl⟩); exact Or.inr ⟨q, rfl⟩
        · obtain ⟨l, hl, hWl⟩ := mem_iUnion₂.mp (t28.pipeSet_sub_W' k b hP)
          exact Or.inr (mem_iUnion₂.mpr ⟨l, hHit_mem b l hl, Or.inl hWl⟩)
        · obtain ⟨l, hl, hSl⟩ := mem_iUnion₂.mp hS
          exact Or.inr (mem_iUnion₂.mpr ⟨l, hHit_mem b l hl, Or.inr (m2.sym_framing_sub_env l hSl)⟩)
    rcases hy with (hB | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hB))
    · exact hbranch false p
    · exact hbranch true p
  exact {
    capA := fun k => swarmV5FinalM3LiftCap (t28.D_capA k) (hCap_clear k false) (t28.D_capA_bij k)
      (swarmV5FinalM3_open_disj_bdy k false (t28.D_capA k) (addedF k false)
        (hCap_cases k false) (hAdd_outer k k false false))
    capB := fun k => swarmV5FinalM3LiftCap (t28.D_capB k) (hCap_clear k true) (t28.D_capB_bij k)
      (swarmV5FinalM3_open_disj_bdy k true (t28.D_capB k) (addedF k true)
        (hCap_cases k true) (hAdd_outer k k true true))
    capA_int_disj_core := fun k => hCap_int_core k false
    capB_int_disj_core := fun k => hCap_int_core k true
    transverse_small := fun k =>
      (swarmW13_hasControlDiameter_starUnion3 (fb.U_small_fine k)
        (fun l _ => m2.hW'_env_small_fine l)).mono (hStar_sub k)
    transverse_lf :=
      (swarmW13_locallyFinite_starUnion fb.U.transverse_lf
        (swarmV5FinalM3_locallyFinite_WEnv m2) (swarmV5FinalM3_isCompact_WEnv m2)).subset hStar_sub
    meridianA_raw := fb.U.meridianA_raw
    meridianB_raw := fb.U.meridianB_raw
    meridianA_raw_core_eq := fb.U.meridianA_raw_core_eq
    meridianB_raw_core_eq := fb.U.meridianB_raw_core_eq
    meridianA_tubed := fb.U.meridianA_tubed
    meridianB_tubed := fb.U.meridianB_tubed
    meridianA_dual_tube := fun k =>
      ⟨fb.U.offA k, fb.U.gA k, fb.U.offA_ne k, fb.U.gA_core_rng k, fb.U.meridianA_dual_prep k⟩
    meridianB_dual_tube := fun k =>
      ⟨fb.U.offB k, fb.U.gB k, fb.U.offB_ne k, fb.U.gB_core_rng k, fb.U.meridianB_dual_prep k⟩
    meridianA_tubed_clear := fb.U.meridianA_tubed_clear
    meridianB_tubed_clear := fb.U.meridianB_tubed_clear
    capA_outer_eq := fun k p hp =>
      (t28.D_cap_outer_eq k false p hp).trans (fb.U.meridianA_tubed_outer_eq k p hp)
    capB_outer_eq := fun k p hp =>
      (t28.D_cap_outer_eq k true p hp).trans (fb.U.meridianB_tubed_outer_eq k p hp)
    added := addedF
    cap_cases := hCap_cases
    added_foreign_body := hAdd_forBody
    added_puncture := hAdd_punc
    added_outer_meridian := hAdd_outer
    capA_whitney_clear := fun k => t28.cap_whitney_clear k false
    capB_whitney_clear := fun k => t28.cap_whitney_clear k true
    capA_collar_clear := fun k l => hCap_collar k l false
    capB_collar_clear := fun k l => hCap_collar k l true
    cap_transverse := t28.cap_transverse
    distinct_pair_fill := hDist
    self_pair_fill := hSelf
  }

end ThinnedAssembly

end Poincare4DModern.Core
