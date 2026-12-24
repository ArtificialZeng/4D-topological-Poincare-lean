import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_08A: General 2D-Vector Offset & Rotated-Central Pairing Transfer
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_08A_ChildAPairingTransfer4D`)

Provides the general pairing-transfer, inner-hit, transversality, and finite double-point engine
for `Sub2.5` Piece 2 (`Extra05ESub25_ChildACapFactory`), supporting ANY L-tapered longitude top cap
`CA : SmoothCap4D b_A` whose central disc `{‖u‖ < r_cent}` (`1/2 < r_cent < 1`) agrees with an
arbitrarily rotated, arbitrary 2D-vector normal slice `u ↦ discOffsetCore4D M_targ.disc v (rotAngle2D θ u)`
of `M_targ` (`sep.M_A1 l` or `sep.M_B1 l`):

1. **Section 1 — Rotation-Invariance Primitives (`r2bRotCLM`, `r2bRotClosedD2`)**:
   - `r2b_whitneySegLoop_comp_rotAngle2D_of_central`: exact pointwise equality of `whitneySegLoop`
     under central agreement `f u = f' (r2bRotClosedD2 θ u)` on `{‖u‖ ≤ 1/2}` (using exact linearity
     and norm-preservation of `rotAngle2D θ`).
   - `r2b_manifoldTransverseSign4D_comp_rotAngle2D`: exact invariance of `manifoldTransverseSign4D`
     and `IsManifoldTransverseAt 4` under germ-level precomposition by `rotAngle2D θ` (`det = +1`).
2. **Section 2 — General 2D-Vector Normal-Offset Transfer (`v : Euc 2`, NOT restricted to `(0, o)`)**:
   - `r2b_offset_vec_doublePoints_finite`: finiteness and `{‖u‖ < 1/2}`-containment of self-double-points
     of `discOffsetCore4D C.disc v` for every self-transverse `C` and all `‖v‖ < ε` (via
     `SwarmV5.swarm_self_disc_parallelOffset_signs_close` at `v = w`).
   - `r2b_offset_vec_transfer_distinct` (allows `v = 0`!) and `r2b_offset_vec_transfer_self` (`0 < ‖v‖ < ε`):
     transfers inner hits, transversality, and `SwarmFilledPairing r η Z_obs` from `(C₁, C₂)` at
     `chainControlRadius η 3` to `discOffsetCore4D C₁.disc v` at radius `η`.
   - `r2b_sep_simultaneous_childA_thresholds`: produces a single per-label threshold
     `ε_tr : Qv.Q.S.κ → ℝ` (`0 < ε_tr l ≤ 1/4`) working simultaneously across ALL `(l, m : Qv.Q.S.κ)`
     for BOTH `sep.M_A1 l` (arbitrary `‖v‖ < ε_tr l`, INCLUDING `v = 0`!) and `sep.M_B1 l`
     (arbitrary nonzero `0 < ‖v‖ < ε_tr l`, ALSO certifying finite self-double-points of
     `discOffsetCore4D (sep.M_B1 l).disc v`!).
3. **Section 3 — L-Tapered `ChildA` Cap Transfer (`r2b_childA_cap_transfer_of_central_slice`)**:
   - Discharges `hFin`, `hHit_inner`, `hHit_transv`, and `hPair` for any L-tapered `SmoothCap4D`
     whose central disc `{‖u‖ < r_cent}` (`1/2 < r_cent < 1`) matches a rotated small-offset slice
     of `sep.M_A1 l` or `sep.M_B1 l` and whose outer annulus `{1/2 ≤ ‖u‖ ≤ 1}` avoids `sep.M_B1 m`
     and carries no double points.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Rotation-Invariance of `whitneySegLoop` and `manifoldTransverseSign4D` -/

section RotInvarianceChildA

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Continuous linear map realizing `rotAngle2D θ` on `Euc 2`. -/
def r2bRotCLM (θ : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => Real.cos θ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          Real.sin θ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      | ⟨1, _⟩ => Real.sin θ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          Real.cos θ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

lemma r2bRotCLM_apply (θ : ℝ) (u : Euc 2) : r2bRotCLM θ u = rotAngle2D θ u := by
  ext i; fin_cases i <;> simp [r2bRotCLM, rotAngle2D]

lemma r2b_rotAngle2D_add_vec (θ : ℝ) (u v : Euc 2) :
    rotAngle2D θ (u + v) = rotAngle2D θ u + rotAngle2D θ v := by
  rw [← r2bRotCLM_apply, ← r2bRotCLM_apply, ← r2bRotCLM_apply, map_add]

lemma r2b_rotAngle2D_smul_vec (θ c : ℝ) (u : Euc 2) :
    rotAngle2D θ (c • u) = c • rotAngle2D θ u := by
  rw [← r2bRotCLM_apply, ← r2bRotCLM_apply, map_smul]

lemma r2b_rotAngle2D_comp_neg (θ : ℝ) (u : Euc 2) :
    rotAngle2D (-θ) (rotAngle2D θ u) = u := by
  ext i; fin_cases i
  · simp only [rotAngle2D, Real.cos_neg, Real.sin_neg, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.isValue]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination (u 0) * hcs
  · simp only [rotAngle2D, Real.cos_neg, Real.sin_neg, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, Fin.isValue]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination (u 1) * hcs

lemma r2b_rotAngle2D_neg_comp (θ : ℝ) (u : Euc 2) :
    rotAngle2D θ (rotAngle2D (-θ) u) = u := by
  simpa using r2b_rotAngle2D_comp_neg (-θ) u

lemma r2b_rotAngle2D_fderiv (θ : ℝ) (x : Euc 2) :
    fderiv ℝ (rotAngle2D θ) x = r2bRotCLM θ := by
  have hfun : rotAngle2D θ = r2bRotCLM θ := funext (fun u => (r2bRotCLM_apply θ u).symm)
  rw [hfun]
  exact (r2bRotCLM θ).hasFDerivAt.fderiv

lemma r2b_rotCLM_det (θ : ℝ) :
    LinearMap.det (r2bRotCLM θ).toLinearMap = 1 := by
  let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b2.toBasis, Matrix.det_fin_two]
  have hentry : ∀ i j : Fin 2,
      LinearMap.toMatrix b2.toBasis b2.toBasis (r2bRotCLM θ).toLinearMap i j =
        (rotAngle2D θ (EuclideanSpace.single j (1 : ℝ))) i := fun i j => by
    rw [LinearMap.toMatrix_apply]
    have hbj : b2.toBasis j = EuclideanSpace.single j (1 : ℝ) := by
      ext m; simp [b2, EuclideanSpace.single]
    change (r2bRotCLM θ (b2.toBasis j)) i = _
    rw [hbj, r2bRotCLM_apply]
  rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  have h00 : (rotAngle2D θ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 = Real.cos θ := by
    simp [rotAngle2D, EuclideanSpace.single]
  have h10 : (rotAngle2D θ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 1 = Real.sin θ := by
    simp [rotAngle2D, EuclideanSpace.single]
  have h01 : (rotAngle2D θ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 = -Real.sin θ := by
    simp [rotAngle2D, EuclideanSpace.single]
  have h11 : (rotAngle2D θ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 = Real.cos θ := by
    simp [rotAngle2D, EuclideanSpace.single]
  rw [h00, h11, h01, h10]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Norm-preserving homeomorphism of `ClosedD2` induced by `rotAngle2D θ`. -/
def r2bRotClosedD2 (θ : ℝ) : ClosedD2 ≃ₜ ClosedD2 where
  toFun u := ⟨rotAngle2D θ u.1, mem_closedBall_zero_iff.mpr
    (by rw [norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp u.2)⟩
  invFun u := ⟨rotAngle2D (-θ) u.1, mem_closedBall_zero_iff.mpr
    (by rw [norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp u.2)⟩
  left_inv u := Subtype.ext (r2b_rotAngle2D_comp_neg θ u.1)
  right_inv u := Subtype.ext (r2b_rotAngle2D_neg_comp θ u.1)
  continuous_toFun := Continuous.subtype_mk
    ((r2bRotCLM θ).continuous.comp continuous_subtype_val |>.congr fun u => r2bRotCLM_apply θ u.1) _
  continuous_invFun := Continuous.subtype_mk
    ((r2bRotCLM (-θ)).continuous.comp continuous_subtype_val |>.congr fun u => r2bRotCLM_apply (-θ) u.1) _

lemma r2bRotClosedD2_val (θ : ℝ) (u : ClosedD2) :
    ((r2bRotClosedD2 θ u : ClosedD2) : Euc 2) = rotAngle2D θ u.1 := rfl

lemma r2bRotClosedD2_norm (θ : ℝ) (u : ClosedD2) :
    ‖((r2bRotClosedD2 θ u : ClosedD2) : Euc 2)‖ = ‖(u : Euc 2)‖ :=
  norm_rotAngle2D θ u.1

lemma r2bRotClosedD2_closedD2Seg (θ : ℝ) (x₁ x₂ : ClosedD2) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    r2bRotClosedD2 θ (closedD2Seg x₁ x₂ t h0 h1) =
      closedD2Seg (r2bRotClosedD2 θ x₁) (r2bRotClosedD2 θ x₂) t h0 h1 := by
  apply Subtype.ext
  change rotAngle2D θ ((1 - t) • (x₁ : Euc 2) + t • (x₂ : Euc 2)) =
    (1 - t) • rotAngle2D θ x₁.1 + t • rotAngle2D θ x₂.1
  rw [r2b_rotAngle2D_add_vec, r2b_rotAngle2D_smul_vec, r2b_rotAngle2D_smul_vec]

/-- Exact equality of `whitneySegLoop` when `f` agrees with `f' ∘ r2bRotClosedD2 θ` on `{‖u‖ ≤ 1/2}`. -/
theorem r2b_whitneySegLoop_comp_rotAngle2D_of_central
    {X : Type} [TopologicalSpace X]
    {f g f' g' : C(ClosedD2, X)} (θ : ℝ)
    (hf : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 → f x = f' (r2bRotClosedD2 θ x))
    (hg : ∀ y : ClosedD2, ‖(y : Euc 2)‖ ≤ 1 / 2 → g y = g' y)
    {x₁ x₂ y₁ y₂ : ClosedD2}
    (hx₁ : ‖(x₁ : Euc 2)‖ ≤ 1 / 2) (hx₂ : ‖(x₂ : Euc 2)‖ ≤ 1 / 2)
    (hy₁ : ‖(y₁ : Euc 2)‖ ≤ 1 / 2) (hy₂ : ‖(y₂ : Euc 2)‖ ≤ 1 / 2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (h₁' : f' (r2bRotClosedD2 θ x₁) = g' y₁) (h₂' : f' (r2bRotClosedD2 θ x₂) = g' y₂) :
    whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ =
      whitneySegLoop f' g' (r2bRotClosedD2 θ x₁) (r2bRotClosedD2 θ x₂) y₁ y₂ h₁' h₂' := by
  ext z
  by_cases hz : (0 : ℝ) ≤ (z : Euc 2) 1
  · simp only [whitneySegLoop, ContinuousMap.coe_mk, ite_eq_left hz]
    rw [hf _ (SwarmV5.swarm_closedD2Seg_central hx₁ hx₂ _ _ _), r2bRotClosedD2_closedD2Seg]
  · simp only [whitneySegLoop, ContinuousMap.coe_mk, ite_eq_right hz]
    exact hg _ (SwarmV5.swarm_closedD2Seg_central hy₁ hy₂ _ _ _)

omit [SecondCountableTopology M] in
/-- Germ-level precomposition by `rotAngle2D θ` preserves `manifoldTransverseSign4D` identically
(since `det(rotAngle2D θ) = +1 > 0`). -/
theorem r2b_manifoldTransverseSign4D_comp_rotAngle2D
    (orient : SmoothOrientation4D M)
    {F F' G : Euc 2 → M} (θ : ℝ) {u v : Euc 2}
    (hF'_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ F' (rotAngle2D θ u))
    (hgerm : F =ᶠ[𝓝 u] fun x => F' (rotAngle2D θ x)) :
    manifoldTransverseSign4D orient F G u v =
      manifoldTransverseSign4D orient F' G (rotAngle2D θ u) v := by
  have h1 := SwarmV5.swarm_sign_congr_germ orient (α₁ := F) (α₂ := F' ∘ rotAngle2D θ)
    (β₁ := G) (β₂ := G) (x := u) (y := v) hgerm Filter.EventuallyEq.rfl
  rw [h1]
  unfold manifoldTransverseSign4D
  set e := chartAt Euc4 (F' (rotAngle2D θ u))
  have he_mem : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (F' (rotAngle2D θ u))
  have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F' (rotAngle2D θ u)) :=
    (contMDiffOn_of_mem_maximalAtlas he_mem).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 (F' (rotAngle2D θ u))))
  have heF'_diff : DifferentiableAt ℝ (e ∘ F') (rotAngle2D θ u) :=
    (contMDiffAt_iff_contDiffAt.mp (he_at.comp (rotAngle2D θ u) hF'_sm)).differentiableAt (by simp)
  have hT_diff : DifferentiableAt ℝ (rotAngle2D θ) u := by
    have hfun : rotAngle2D θ = r2bRotCLM θ := funext (fun w => (r2bRotCLM_apply θ w).symm)
    rw [hfun]; exact (r2bRotCLM θ).differentiableAt
  have hdet : LinearMap.det (fderiv ℝ (rotAngle2D θ) u).toLinearMap = 1 := by
    rw [r2b_rotAngle2D_fderiv]; exact r2b_rotCLM_det θ
  have hts := transverseSign_comp_left_eq (f₁ := e ∘ F') (f₂ := e ∘ G) (T := rotAngle2D θ)
    (x₁ := u) (x₂ := v) heF'_diff hT_diff (by rw [hdet]; norm_num)
  rw [hdet, ite_eq_left (by norm_num : (0 : ℝ) < 1), one_mul] at hts
  change orient.chartSign e (F' (rotAngle2D θ u)) *
      transverseSign (show 2 + 2 = 4 by norm_num) ((e ∘ F') ∘ rotAngle2D θ) (e ∘ G) u v = _
  rw [hts]

/-- Monotonicity of `SwarmFilledPairing` under any larger control radius `η₁ ≤ η₂`. -/
def r2b_filledPairing_mono_radius
    {r : M → HalfLine} {η₁ η₂ : ControlRadius} (hle : ∀ t, η₁ t ≤ η₂ t)
    {Z : Set M} {f g : C(ClosedD2, M)} {S : Set (ClosedD2 × ClosedD2)}
    {sgn : ClosedD2 × ClosedD2 → ℤ}
    (A : SwarmV5.SwarmFilledPairing r η₁ Z f g S sgn) :
    SwarmV5.SwarmFilledPairing r η₂ Z f g S sgn where
  toSwarmFiniteOppositePairing := A.toSwarmFiniteOppositePairing
  hit := A.hit
  fill p := by
    obtain ⟨D, hDb, hDZ, hDs⟩ := A.fill p
    exact ⟨D, hDb, hDZ, hasControlDiameter_mono_radius hle hDs⟩

end RotInvarianceChildA

/-! ## Section 2: General 2D-Vector Offset Transfer (`v : Euc 2`) & Double-Point Finiteness -/

section GeneralOffsetVecTransfer

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- For a self-transverse `SmoothCap4D` `C` with finite inner double points (`{‖u‖ < 1/2}`),
ALL sufficiently small 2D normal slices `discOffsetCore4D C.disc v` (`‖v‖ < ε`, including `v = 0`)
have finite self-double-points, ALL lying strictly inside `{‖u‖ < 1/2 ∧ ‖w‖ < 1/2}`! -/
theorem r2b_offset_vec_doublePoints_finite
    (orient : SmoothOrientation4D M)
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁}
    (C : SmoothCap4D b₁)
    (hFin : C.disc.doublePoints.Finite)
    (hInner : ∀ u w : ClosedD2, u ≠ w → C.disc.core u = C.disc.core w →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2)
    (hTransv : ∀ u w : ClosedD2, u ≠ w → C.disc.core u = C.disc.core w →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 w.1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : Euc 2), ‖v‖ < ε →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc v p.2.1}.Finite ∧
        (∀ u w : ClosedD2, u ≠ w →
          discOffsetCore4D C.disc v u.1 = discOffsetCore4D C.disc v w.1 →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hS_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite :=
    hFin
  have hTransv_nz : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0 :=
    fun x y hxy he =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        ((C.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
          (he.trans (C.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
        (hTransv x y hxy he)
  -- Pick `τ > 0` small enough that any point within `τ` of an original double point stays in `{‖u‖ < 1/2}`!
  have hτ_ex : ∃ τ : ℝ, 0 < τ ∧ ∀ p ∈ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2},
      ‖(p.1 : Euc 2)‖ + τ < 1 / 2 ∧ ‖(p.2 : Euc 2)‖ + τ < 1 / 2 := by
    by_cases hne : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Nonempty
    · let Sfin := hS_fin.toFinset
      have hSfin_ne : Sfin.Nonempty := by
        rcases hne with ⟨p, hp⟩; exact ⟨p, hS_fin.mem_toFinset.mpr hp⟩
      let m : ℝ := Sfin.inf' hSfin_ne fun p => min (1 / 2 - ‖(p.1 : Euc 2)‖) (1 / 2 - ‖(p.2 : Euc 2)‖)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hSfin_ne).mpr fun p hp => by
        have hp' := hS_fin.mem_toFinset.mp hp
        obtain ⟨h1, h2⟩ := hInner p.1 p.2 hp'.1 hp'.2
        exact lt_min (by linarith) (by linarith)
      refine ⟨m / 2, half_pos hm_pos, fun p hp => ?_⟩
      have hle : m ≤ min (1 / 2 - ‖(p.1 : Euc 2)‖) (1 / 2 - ‖(p.2 : Euc 2)‖) :=
        Finset.inf'_le _ (hS_fin.mem_toFinset.mpr hp)
      exact ⟨by linarith [le_trans hle (min_le_left _ _)], by linarith [le_trans hle (min_le_right _ _)]⟩
    · refine ⟨1 / 4, by norm_num, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨τ, hτ0, hτ_in⟩ := hτ_ex
  obtain ⟨ε, hε0, hεle, hclose⟩ :=
    SwarmV5.swarm_self_disc_parallelOffset_signs_close orient τ hτ0 C.disc
      (fun x y hxy he => by
        obtain ⟨h1, h2⟩ := hInner x y hxy he
        exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩)
      hTransv_nz hS_fin
  refine ⟨ε, hε0, hεle, fun v hv => ?_⟩
  obtain ⟨e, _, hdist⟩ := hclose v v hv hv
  have hEqSet :
      {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ v) ∧
        discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc v p.2.1} =
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc v p.2.1} := by
    ext p; simp
  have hFin_img : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ v) ∧
      discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc v p.2.1}.Finite := by
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2} :=
      hS_fin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  refine ⟨hEqSet ▸ hFin_img, fun u w huw hEq => ?_⟩
  let q : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ v) ∧
      discOffsetCore4D C.disc v p.1.1 = discOffsetCore4D C.disc v p.2.1} :=
    ⟨(u, w), Or.inl huw, hEq⟩
  let p := e.symm q
  have hdp : dist (e p).1 p.1 < τ := hdist p
  rw [e.apply_symm_apply q] at hdp
  have hd1 : dist u p.1.1 < τ := (max_lt_iff.mp (by simpa [q, Prod.dist_eq] using hdp)).1
  have hd2 : dist w p.1.2 < τ := (max_lt_iff.mp (by simpa [q, Prod.dist_eq] using hdp)).2
  obtain ⟨hp1, hp2⟩ := hτ_in p.1 p.2
  have hn1 : ‖(u : Euc 2)‖ ≤ ‖(p.1.1 : Euc 2)‖ + dist u p.1.1 := by
    have h := norm_sub_norm_le (u : Euc 2) (p.1.1 : Euc 2)
    have hd : dist u p.1.1 = ‖(u : Euc 2) - (p.1.1 : Euc 2)‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    linarith
  have hn2 : ‖(w : Euc 2)‖ ≤ ‖(p.1.2 : Euc 2)‖ + dist w p.1.2 := by
    have h := norm_sub_norm_le (w : Euc 2) (p.1.2 : Euc 2)
    have hd : dist w p.1.2 = ‖(w : Euc 2) - (p.1.2 : Euc 2)‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    linarith
  exact ⟨by linarith, by linarith⟩

omit [SecondCountableTopology M] in
/-- **General 2D-Vector Distinct-Cap Offset Transfer (`r2b_offset_vec_transfer_distinct`)**:
For EVERY `v : Euc 2` with `‖v‖ < ε` (INCLUDING `v = 0`!), transfers inner hits `{‖u‖ < 1/2}`,
transversality, and `SwarmFilledPairing r η Z_obs` from `(C₁, C₂)` at `chainControlRadius η 3`
to `(swarmDiscSlice C₁.disc ⟨v, _⟩, C₂.disc.core)` at radius `η`. -/
theorem r2b_offset_vec_transfer_distinct
    (orient : SmoothOrientation4D M)
    (hr : Continuous r) (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs) (η : ControlRadius)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (hInner : ∀ u w : ClosedD2, C₁.disc.core u = C₂.disc.core w →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2)
    (hTransv : ∀ u w : ClosedD2, C₁.disc.core u = C₂.disc.core w →
      IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) u.1 w.1)
    (A : SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs
      C₁.disc.core C₂.disc.core {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = C₂.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc)
        p.1.1 p.2.1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : ClosedD2), ‖(v : Euc 2)‖ < ε →
        (∀ u w : ClosedD2, discOffsetCore4D C₁.disc v.1 u.1 = C₂.disc.core w →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
        (∀ u w : ClosedD2, discOffsetCore4D C₁.disc v.1 u.1 = C₂.disc.core w →
          IsManifoldTransverseAt 4 (discOffsetCore4D C₁.disc v.1) (discCoreMap4D C₂.disc) u.1 w.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs
          (SwarmV5.swarmDiscSlice C₁.disc v) C₂.disc.core
          {p : ClosedD2 × ClosedD2 | SwarmV5.swarmDiscSlice C₁.disc v p.1 = C₂.disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discOffsetCore4D C₁.disc v.1) (discCoreMap4D C₂.disc)
            p.1.1 p.2.1)) := by
  classical
  obtain ⟨ε_in, hεin0, hεin_le, hin_off⟩ :=
    extra05E_exists_distinct_offset_inner_thresh C₁ C₂ hInner
  let S' (v w : ClosedD2) : Set (ClosedD2 × ClosedD2) :=
    {p | discOffsetCore4D C₁.disc v.1 p.1.1 = discOffsetCore4D C₂.disc w.1 p.2.1}
  let sgn' (v w : ClosedD2) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D orient (discOffsetCore4D C₁.disc v.1) (discOffsetCore4D C₂.disc w.1)
      p.1.1 p.2.1
  have hHit : ∀ (v w : ClosedD2) (p : S' v w),
      SwarmV5.swarmDiscSlice C₁.disc v p.1.1 = SwarmV5.swarmDiscSlice C₂.disc w p.1.2 := by
    intro v w p
    change C₁.disc.framing (p.1.1, v) = C₂.disc.framing (p.1.2, w)
    rw [← C₁.disc.extMap_eq, ← C₂.disc.extMap_eq]; exact p.2
  have hTransv_nz : ∀ x y : ClosedD2, C₁.disc.core x = C₂.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) x.1 y.1 ≠ 0 :=
    fun x y he =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        ((C₁.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
          (he.trans (C₂.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
        (hTransv x y he)
  obtain ⟨ε_pair, hεp0, hpair_slice⟩ :=
    SwarmV5.swarm_offset_filled_pairing_of_close_correspondence C₁.disc C₂.disc hr hproper hZ_cl η A
      S' sgn' hHit (fun τ hτ => by
        obtain ⟨ε_c, hεc0, _, heq⟩ :=
          SwarmV5.swarm_distinct_disc_parallelOffset_signs_close orient τ hτ C₁.disc C₂.disc
            (fun x y he => by
              obtain ⟨h1, h2⟩ := hInner x y he
              exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩)
            hTransv_nz A.finite
        exact ⟨ε_c, hεc0, fun v w hv hw => heq v.1 w.1 hv hw⟩)
  let ε : ℝ := min ε_in ε_pair
  refine ⟨ε, lt_min hεin0 hεp0, (min_le_left _ _).trans hεin_le, fun vv hv => ?_⟩
  have hv_in : ‖(vv : Euc 2)‖ < ε_in := hv.trans_le (min_le_left _ _)
  have hv_p : ‖(vv : Euc 2)‖ < ε_pair := hv.trans_le (min_le_right _ _)
  let zz : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz_p : ‖(zz : Euc 2)‖ < ε_pair := by simpa [zz] using hεp0
  obtain ⟨B_sl⟩ := hpair_slice vv zz hv_p hz_p
  have hSl_eq (u : ClosedD2) : SwarmV5.swarmDiscSlice C₁.disc vv u = discOffsetCore4D C₁.disc vv.1 u.1 :=
    (C₁.disc.extMap_eq (u, vv)).symm
  have hC2_zero (w : ClosedD2) : discOffsetCore4D C₂.disc (0 : Euc 2) w.1 = C₂.disc.core w :=
    C₂.disc.extMap_eq (w, zz)
  have hSet_eq : S' vv zz =
      {p : ClosedD2 × ClosedD2 | SwarmV5.swarmDiscSlice C₁.disc vv p.1 = C₂.disc.core p.2} := by
    ext p
    change discOffsetCore4D C₁.disc vv.1 p.1.1 = discOffsetCore4D C₂.disc 0 p.2.1 ↔
      SwarmV5.swarmDiscSlice C₁.disc vv p.1 = C₂.disc.core p.2
    rw [hSl_eq, hC2_zero]
  have hTransv_v : ∀ u w : ClosedD2, discOffsetCore4D C₁.disc vv.1 u.1 = C₂.disc.core w →
      IsManifoldTransverseAt 4 (discOffsetCore4D C₁.disc vv.1) (discCoreMap4D C₂.disc) u.1 w.1 := by
    intro u w hEq
    have hmem : (u, w) ∈ S' vv zz := by
      change discOffsetCore4D C₁.disc vv.1 u.1 = discOffsetCore4D C₂.disc 0 w.1
      rw [hC2_zero]; exact hEq
    have hnz : sgn' vv zz (u, w) ≠ 0 := by
      have habs := B_sl.sign_abs ⟨(u, w), hmem⟩
      intro hz; rw [hz] at habs; norm_num at habs
    have hEq' : discOffsetCore4D C₁.disc vv.1 u.1 = discCoreMap4D C₂.disc w.1 :=
      hEq.trans (C₂.disc.extMap_eq (w, zz)).symm
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mp hnz
  refine ⟨fun u w hEq => hin_off vv.1 hv_in u w hEq, hTransv_v, ?_⟩
  let e : S' vv zz ≃ {p : ClosedD2 × ClosedD2 | SwarmV5.swarmDiscSlice C₁.disc vv p.1 = C₂.disc.core p.2} :=
    { toFun := fun p => ⟨p.1, hSet_eq ▸ p.2⟩
      invFun := fun p => ⟨p.1, hSet_eq.symm ▸ p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨{
    toSwarmFiniteOppositePairing := B_sl.toSwarmFiniteOppositePairing.transport e (fun _ => rfl)
    hit := fun p => p.2
    fill := fun y => by
      let p := e.symm y
      obtain ⟨F, hF, hFC, hFS⟩ := B_sl.fill p
      refine ⟨F, fun z => ?_, hFC, hFS⟩
      rw [hF z]
      exact congrFun (congrArg DFunLike.coe
        (SwarmV5.swarm_whitneySegLoop_eq_of_central
          (fun _ _ => rfl) (fun _ _ => rfl)
          (hin_off vv.1 hv_in p.1.1 p.1.2 (by rw [← hC2_zero]; exact p.2)).1.le
          (hin_off vv.1 hv_in (B_sl.inv p).1.1 (B_sl.inv p).1.2 (by rw [← hC2_zero]; exact (B_sl.inv p).2)).1.le
          (hin_off vv.1 hv_in p.1.1 p.1.2 (by rw [← hC2_zero]; exact p.2)).2.le
          (hin_off vv.1 hv_in (B_sl.inv p).1.1 (B_sl.inv p).1.2 (by rw [← hC2_zero]; exact (B_sl.inv p).2)).2.le
          (B_sl.hit p) (B_sl.hit (B_sl.inv p)) (e p).2 (e (B_sl.inv p)).2)) z
  }⟩

omit [SecondCountableTopology M] in
/-- **General 2D-Vector Self-Cap Offset Transfer (`r2b_offset_vec_transfer_self`)**:
For EVERY **nonzero** `v : Euc 2` with `0 < ‖v‖ < ε`, transfers inner hits `{‖u‖ < 1/2}`,
transversality, and `SwarmFilledPairing r η Z_obs` from `(C, C)` off-diagonal at `chainControlRadius η 3`
to `(swarmDiscSlice C.disc ⟨v, _⟩, C.disc.core)` at radius `η`. -/
theorem r2b_offset_vec_transfer_self
    (orient : SmoothOrientation4D M)
    (hr : Continuous r) (hproper : Tendsto r (cocompact M) (cocompact HalfLine))
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs) (η : ControlRadius)
    {K₁ : Set M} {b₁ : FramedDiskBoundary M K₁}
    (C : SmoothCap4D b₁)
    (hInner : ∀ u w : ClosedD2, u ≠ w → C.disc.core u = C.disc.core w →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2)
    (hTransv : ∀ u w : ClosedD2, u ≠ w → C.disc.core u = C.disc.core w →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 w.1)
    (A : SwarmV5.SwarmFilledPairing r (chainControlRadius η 3 (by omega)) Z_obs
      C.disc.core C.disc.core {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc)
        p.1.1 p.2.1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ < ε →
        (∀ u w : ClosedD2, discOffsetCore4D C.disc v.1 u.1 = C.disc.core w →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
        (∀ u w : ClosedD2, discOffsetCore4D C.disc v.1 u.1 = C.disc.core w →
          IsManifoldTransverseAt 4 (discOffsetCore4D C.disc v.1) (discCoreMap4D C.disc) u.1 w.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η Z_obs
          (SwarmV5.swarmDiscSlice C.disc v) C.disc.core
          {p : ClosedD2 × ClosedD2 | SwarmV5.swarmDiscSlice C.disc v p.1 = C.disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discOffsetCore4D C.disc v.1) (discCoreMap4D C.disc)
            p.1.1 p.2.1)) := by
  classical
  obtain ⟨ε_in, hεin0, hεin_le, hin_off⟩ :=
    extra05E_exists_self_offset_inner_thresh C hInner
  let S' (v w : ClosedD2) : Set (ClosedD2 × ClosedD2) :=
    {p | (p.1 ≠ p.2 ∨ v.1 ≠ w.1) ∧
      discOffsetCore4D C.disc v.1 p.1.1 = discOffsetCore4D C.disc w.1 p.2.1}
  let sgn' (v w : ClosedD2) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D orient (discOffsetCore4D C.disc v.1) (discOffsetCore4D C.disc w.1)
      p.1.1 p.2.1
  have hHit : ∀ (v w : ClosedD2) (p : S' v w),
      SwarmV5.swarmDiscSlice C.disc v p.1.1 = SwarmV5.swarmDiscSlice C.disc w p.1.2 := by
    intro v w p
    change C.disc.framing (p.1.1, v) = C.disc.framing (p.1.2, w)
    rw [← C.disc.extMap_eq, ← C.disc.extMap_eq]; exact p.2.2
  have hTransv_nz : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0 :=
    fun x y hxy he =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        ((C.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
          (he.trans (C.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mpr
        (hTransv x y hxy he)
  obtain ⟨ε_pair, hεp0, hpair_slice⟩ :=
    SwarmV5.swarm_offset_filled_pairing_of_close_correspondence C.disc C.disc hr hproper hZ_cl η A
      S' sgn' hHit (fun τ hτ => by
        obtain ⟨ε_c, hεc0, _, heq⟩ :=
          SwarmV5.swarm_self_disc_parallelOffset_signs_close orient τ hτ C.disc
            (fun x y hxy he => by
              obtain ⟨h1, h2⟩ := hInner x y hxy he
              exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩)
            hTransv_nz A.finite
        exact ⟨ε_c, hεc0, fun v w hv hw => heq v.1 w.1 hv hw⟩)
  let ε : ℝ := min ε_in ε_pair
  refine ⟨ε, lt_min hεin0 hεp0, (min_le_left _ _).trans hεin_le, fun vv hv0 hv => ?_⟩
  have hv_ne0 : (vv : Euc 2) ≠ 0 := norm_pos_iff.mp hv0
  have hv_in : ‖(vv : Euc 2)‖ < ε_in := hv.trans_le (min_le_left _ _)
  have hv_p : ‖(vv : Euc 2)‖ < ε_pair := hv.trans_le (min_le_right _ _)
  let zz : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz_p : ‖(zz : Euc 2)‖ < ε_pair := by simpa [zz] using hεp0
  obtain ⟨B_sl⟩ := hpair_slice vv zz hv_p hz_p
  have hSl_eq (u : ClosedD2) : SwarmV5.swarmDiscSlice C.disc vv u = discOffsetCore4D C.disc vv.1 u.1 :=
    (C.disc.extMap_eq (u, vv)).symm
  have hC_zero (w : ClosedD2) : discOffsetCore4D C.disc (0 : Euc 2) w.1 = C.disc.core w :=
    C.disc.extMap_eq (w, zz)
  have hSet_eq : S' vv zz =
      {p : ClosedD2 × ClosedD2 | SwarmV5.swarmDiscSlice C.disc vv p.1 = C.disc.core p.2} := by
    ext p
    change ((p.1 ≠ p.2 ∨ vv.1 ≠ (0 : Euc 2)) ∧
      discOffsetCore4D C.disc vv.1 p.1.1 = discOffsetCore4D C.disc 0 p.2.1) ↔
      SwarmV5.swarmDiscSlice C.disc vv p.1 = C.disc.core p.2
    rw [hSl_eq, hC_zero]
    exact ⟨fun h => h.2, fun h => ⟨Or.inr hv_ne0, h⟩⟩
  have hTransv_v : ∀ u w : ClosedD2, discOffsetCore4D C.disc vv.1 u.1 = C.disc.core w →
      IsManifoldTransverseAt 4 (discOffsetCore4D C.disc vv.1) (discCoreMap4D C.disc) u.1 w.1 := by
    intro u w hEq
    have hmem : (u, w) ∈ S' vv zz := by
      refine ⟨Or.inr hv_ne0, ?_⟩
      change discOffsetCore4D C.disc vv.1 u.1 = discOffsetCore4D C.disc 0 w.1
      rw [hC_zero]; exact hEq
    have hnz : sgn' vv zz (u, w) ≠ 0 := by
      have habs := B_sl.sign_abs ⟨(u, w), hmem⟩
      intro hz; rw [hz] at habs; norm_num at habs
    have hEq' : discOffsetCore4D C.disc vv.1 u.1 = discCoreMap4D C.disc w.1 :=
      hEq.trans (C.disc.extMap_eq (w, zz)).symm
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mp hnz
  refine ⟨fun u w hEq => hin_off vv.1 hv0 hv_in u w hEq, hTransv_v, ?_⟩
  let e : S' vv zz ≃ {p : ClosedD2 × ClosedD2 | SwarmV5.swarmDiscSlice C.disc vv p.1 = C.disc.core p.2} :=
    { toFun := fun p => ⟨p.1, hSet_eq ▸ p.2⟩
      invFun := fun p => ⟨p.1, hSet_eq.symm ▸ p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨{
    toSwarmFiniteOppositePairing := B_sl.toSwarmFiniteOppositePairing.transport e (fun _ => rfl)
    hit := fun p => p.2
    fill := fun y => by
      let p := e.symm y
      obtain ⟨F, hF, hFC, hFS⟩ := B_sl.fill p
      refine ⟨F, fun z => ?_, hFC, hFS⟩
      rw [hF z]
      exact congrFun (congrArg DFunLike.coe
        (SwarmV5.swarm_whitneySegLoop_eq_of_central
          (fun _ _ => rfl) (fun _ _ => rfl)
          (hin_off vv.1 hv0 hv_in p.1.1 p.1.2 (by rw [← hC_zero]; exact p.2.2)).1.le
          (hin_off vv.1 hv0 hv_in (B_sl.inv p).1.1 (B_sl.inv p).1.2 (by rw [← hC_zero]; exact (B_sl.inv p).2.2)).1.le
          (hin_off vv.1 hv0 hv_in p.1.1 p.1.2 (by rw [← hC_zero]; exact p.2.2)).2.le
          (hin_off vv.1 hv0 hv_in (B_sl.inv p).1.1 (B_sl.inv p).1.2 (by rw [← hC_zero]; exact (B_sl.inv p).2.2)).2.le
          (B_sl.hit p) (B_sl.hit (B_sl.inv p)) (e p).2 (e (B_sl.inv p)).2)) z
  }⟩

/-- **Simultaneous Per-Label `ChildA` Thresholds on `sep` (`r2b_sep_simultaneous_childA_thresholds`)**:
Produces a SINGLE per-label threshold `ε_tr : Qv.Q.S.κ → ℝ` (`0 < ε_tr l ≤ 1/4`) simultaneously
controlling EVERY `(l, m : Qv.Q.S.κ)` for BOTH:
- `sep.M_A1 l` at ANY `v : ClosedD2` with `‖(v : Euc 2)‖ < ε_tr l` (INCLUDING `v = 0`!), and
- `sep.M_B1 l` at ANY nonzero `v : ClosedD2` with `0 < ‖(v : Euc 2)‖ < ε_tr l` (PLUS finite inner
  self-double-points of `discOffsetCore4D (sep.M_B1 l).disc v.1` for ALL `‖(v : Euc 2)‖ < ε_tr l`!). -/
theorem r2b_sep_simultaneous_childA_thresholds
    {η η_cap η_pre2 η_sep : ControlRadius}
    (hη_le : ∀ t, η_sep t ≤ chainControlRadius η_cap 3 (by omega) t)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    ∃ ε_tr : Qv.Q.S.κ → ℝ, (∀ l, 0 < ε_tr l ∧ ε_tr l ≤ 1 / 4) ∧
      (∀ (l : Qv.Q.S.κ) (v : ClosedD2), ‖(v : Euc 2)‖ < ε_tr l →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          discOffsetCore4D (sep.M_B1 l).disc v.1 p.1.1 =
            discOffsetCore4D (sep.M_B1 l).disc v.1 p.2.1}.Finite ∧
        (∀ u w : ClosedD2, u ≠ w →
          discOffsetCore4D (sep.M_B1 l).disc v.1 u.1 =
            discOffsetCore4D (sep.M_B1 l).disc v.1 w.1 →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2)) ∧
      (∀ (l m : Qv.Q.S.κ) (v : ClosedD2), ‖(v : Euc 2)‖ < ε_tr l →
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_A1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_A1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          IsManifoldTransverseAt 4 (discOffsetCore4D (sep.M_A1 l).disc v.1)
            (discCoreMap4D (sep.M_B1 m).disc) u.1 w.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
          (SwarmV5.swarmDiscSlice (sep.M_A1 l).disc v) (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 |
            SwarmV5.swarmDiscSlice (sep.M_A1 l).disc v p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discOffsetCore4D (sep.M_A1 l).disc v.1) (discCoreMap4D (sep.M_B1 m).disc)
            p.1.1 p.2.1))) ∧
      (∀ (l m : Qv.Q.S.κ) (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ < ε_tr l →
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_B1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_B1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          IsManifoldTransverseAt 4 (discOffsetCore4D (sep.M_B1 l).disc v.1)
            (discCoreMap4D (sep.M_B1 m).disc) u.1 w.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
          (SwarmV5.swarmDiscSlice (sep.M_B1 l).disc v) (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 |
            SwarmV5.swarmDiscSlice (sep.M_B1 l).disc v p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discOffsetCore4D (sep.M_B1 l).disc v.1) (discCoreMap4D (sep.M_B1 m).disc)
            p.1.1 p.2.1))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hZ_cl : IsClosed (v0Stage4Obs Qv) := v0Stage4Obs_isClosed Qv hLift
  have hDP_B : ∀ l : Qv.Q.S.κ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : Euc 2), ‖v‖ < ε →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          discOffsetCore4D (sep.M_B1 l).disc v p.1.1 =
            discOffsetCore4D (sep.M_B1 l).disc v p.2.1}.Finite ∧
        (∀ u w : ClosedD2, u ≠ w →
          discOffsetCore4D (sep.M_B1 l).disc v u.1 =
            discOffsetCore4D (sep.M_B1 l).disc v w.1 →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) := fun l =>
    r2b_offset_vec_doublePoints_finite P.orient (sep.M_B1 l) (sep.hMB1_finDP l) (sep.hMB1_dp_inner l)
      (fun u w huw hEq => sep.hM1_hit_transv l l true u w (by simp [huw]) hEq)
  have hPairA : ∀ l m : Qv.Q.S.κ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : ClosedD2), ‖(v : Euc 2)‖ < ε →
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_A1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_A1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          IsManifoldTransverseAt 4 (discOffsetCore4D (sep.M_A1 l).disc v.1)
            (discCoreMap4D (sep.M_B1 m).disc) u.1 w.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
          (SwarmV5.swarmDiscSlice (sep.M_A1 l).disc v) (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 |
            SwarmV5.swarmDiscSlice (sep.M_A1 l).disc v p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discOffsetCore4D (sep.M_A1 l).disc v.1) (discCoreMap4D (sep.M_B1 m).disc)
            p.1.1 p.2.1)) := by
    intro l m
    obtain ⟨A0, _⟩ := sep.hM1_pair l m false
    have hSeq : {p : ClosedD2 × ClosedD2 | ((l, false), p.1) ≠ ((m, true), p.2) ∧
        (sep.M_A1 l).disc.core p.1 = (sep.M_B1 m).disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | (sep.M_A1 l).disc.core p.1 = (sep.M_B1 m).disc.core p.2} := by
      ext p; simp
    have A : SwarmV5.SwarmFilledPairing r (chainControlRadius η_cap 3 (by omega)) (v0Stage4Obs Qv)
        (sep.M_A1 l).disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | (sep.M_A1 l).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (sep.M_A1 l).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1) :=
      r2b_filledPairing_mono_radius hη_le (hSeq ▸ A0)
    obtain ⟨ε, hε0, hεle, h⟩ := r2b_offset_vec_transfer_distinct P.orient P.continuous_r P.proper_r
      hZ_cl η_cap (sep.M_A1 l) (sep.M_B1 m)
      (fun u w he => sep.hM1_hit_inner l m false u w (by simp) he)
      (fun u w he => sep.hM1_hit_transv l m false u w (by simp) he) A
    exact ⟨ε, hε0, hεle, fun v hv => h v hv⟩
  have hPairB : ∀ l m : Qv.Q.S.κ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ < ε →
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_B1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
        (∀ u w : ClosedD2, discOffsetCore4D (sep.M_B1 l).disc v.1 u.1 = (sep.M_B1 m).disc.core w →
          IsManifoldTransverseAt 4 (discOffsetCore4D (sep.M_B1 l).disc v.1)
            (discCoreMap4D (sep.M_B1 m).disc) u.1 w.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
          (SwarmV5.swarmDiscSlice (sep.M_B1 l).disc v) (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 |
            SwarmV5.swarmDiscSlice (sep.M_B1 l).disc v p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discOffsetCore4D (sep.M_B1 l).disc v.1) (discCoreMap4D (sep.M_B1 m).disc)
            p.1.1 p.2.1)) := by
    intro l m
    by_cases hlm : l = m
    · subst hlm
      obtain ⟨A0, _⟩ := sep.hM1_pair l l true
      have hSeq : {p : ClosedD2 × ClosedD2 | ((l, true), p.1) ≠ ((l, true), p.2) ∧
          (sep.M_B1 l).disc.core p.1 = (sep.M_B1 l).disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (sep.M_B1 l).disc.core p.1 = (sep.M_B1 l).disc.core p.2} := by
        ext p; simp
      have A : SwarmV5.SwarmFilledPairing r (chainControlRadius η_cap 3 (by omega)) (v0Stage4Obs Qv)
          (sep.M_B1 l).disc.core (sep.M_B1 l).disc.core
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (sep.M_B1 l).disc.core p.1 = (sep.M_B1 l).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (sep.M_B1 l).disc) (discCoreMap4D (sep.M_B1 l).disc) p.1.1 p.2.1) :=
        r2b_filledPairing_mono_radius hη_le (hSeq ▸ A0)
      obtain ⟨ε, hε0, hεle, h⟩ := r2b_offset_vec_transfer_self P.orient P.continuous_r P.proper_r
        hZ_cl η_cap (sep.M_B1 l) (sep.hMB1_dp_inner l)
        (fun u w huw he => sep.hM1_hit_transv l l true u w (by simp [huw]) he) A
      exact ⟨ε, hε0, hεle, fun v hv0 hv => h v hv0 hv⟩
    · obtain ⟨A0, _⟩ := sep.hM1_pair l m true
      have hSeq : {p : ClosedD2 × ClosedD2 | ((l, true), p.1) ≠ ((m, true), p.2) ∧
          (sep.M_B1 l).disc.core p.1 = (sep.M_B1 m).disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | (sep.M_B1 l).disc.core p.1 = (sep.M_B1 m).disc.core p.2} := by
        ext p; simp [hlm]
      have A : SwarmV5.SwarmFilledPairing r (chainControlRadius η_cap 3 (by omega)) (v0Stage4Obs Qv)
          (sep.M_B1 l).disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | (sep.M_B1 l).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (sep.M_B1 l).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1) :=
        r2b_filledPairing_mono_radius hη_le (hSeq ▸ A0)
      obtain ⟨ε, hε0, hεle, h⟩ := r2b_offset_vec_transfer_distinct P.orient P.continuous_r P.proper_r
        hZ_cl η_cap (sep.M_B1 l) (sep.M_B1 m)
        (fun u w he => sep.hM1_hit_inner l m true u w (by simp [hlm]) he)
        (fun u w he => sep.hM1_hit_transv l m true u w (by simp [hlm]) he) A
      exact ⟨ε, hε0, hεle, fun v _ hv => h v hv⟩
  choose dDP hdDP0 _ hdDP_ok using hDP_B
  choose dA hdA0 _ hdA_ok using hPairA
  choose dB hdB0 _ hdB_ok using hPairB
  let A_set (l : Qv.Q.S.κ) : Set M :=
    Set.range (sep.M_A1 l).disc.framing ∪ Set.range (sep.M_B1 l).disc.framing
  have hMA_lf := extra05E_sep_MA1_lf sep
  have hMB_lf := extra05E_sep_MB1_lf sep
  have hA_lf : LocallyFinite A_set := fun x => by
    obtain ⟨U, hU, hfinU⟩ := hMA_lf x
    obtain ⟨V, hV, hfinV⟩ := hMB_lf x
    refine ⟨U ∩ V, Filter.inter_mem hU hV, (hfinU.union hfinV).subset ?_⟩
    rintro k ⟨y, hyA | hyB, hyU, hyV⟩
    · exact Or.inl ⟨y, hyA, hyU⟩
    · exact Or.inr ⟨y, hyB, hyV⟩
  have hA_cpt (l : Qv.Q.S.κ) : IsCompact (A_set l) :=
    (isCompact_range (sep.M_A1 l).disc.framing.continuous).union
      (isCompact_range (sep.M_B1 l).disc.framing.continuous)
  let d_min (l m : Qv.Q.S.κ) : ℝ := min (dA l m) (dB l m)
  obtain ⟨a, ha0, hbound⟩ := SwarmV5.swarm_locallyFinite_pair_thresholds hA_lf hA_cpt d_min
    (fun l m => lt_min (hdA0 l m) (hdB0 l m))
  let ε_tr (l : Qv.Q.S.κ) : ℝ := min (min (a l) (dDP l)) (1 / 4)
  refine ⟨ε_tr, fun l => ⟨lt_min (lt_min (ha0 l) (hdDP0 l)) (by norm_num), min_le_right _ _⟩,
    fun l v hv => hdDP_ok l v.1 (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))), ?_, ?_⟩
  · intro l m v hv
    by_cases hmeet : (A_set l ∩ A_set m).Nonempty
    · have h1 := (hbound l m hmeet).1
      exact hdA_ok l m v (hv.trans_le ((((min_le_left _ _).trans (min_le_left _ _)).trans h1).trans (min_le_left _ _)))
    · have hEmpty : ∀ u w : ClosedD2, discOffsetCore4D (sep.M_A1 l).disc v.1 u.1 ≠ (sep.M_B1 m).disc.core w :=
        fun u w hEq => hmeet ⟨_, Or.inl ⟨(u, v), ((sep.M_A1 l).disc.extMap_eq (u, v)).symm⟩,
          Or.inr ((sep.M_B1 m).disc.range_core_subset ⟨w, hEq.symm⟩)⟩
      have hEmptySl : ∀ p : ClosedD2 × ClosedD2,
          SwarmV5.swarmDiscSlice (sep.M_A1 l).disc v p.1 ≠ (sep.M_B1 m).disc.core p.2 := fun p hEq =>
        hEmpty p.1 p.2 (((sep.M_A1 l).disc.extMap_eq (p.1, v)).trans hEq)
      refine ⟨fun u w h => (hEmpty u w h).elim, fun u w h => (hEmpty u w h).elim, ⟨{
        finite := Set.finite_empty.subset (fun p hp => (hEmptySl p hp).elim)
        inv := id, involutive := fun _ => rfl, no_fixed := fun p => (hEmptySl p.1 p.2).elim
        opposite := fun p => (hEmptySl p.1 p.2).elim, sign_abs := fun p => (hEmptySl p.1 p.2).elim
        hit := fun p => (hEmptySl p.1 p.2).elim, fill := fun p => (hEmptySl p.1 p.2).elim
      }⟩⟩
  · intro l m v hv0 hv
    by_cases hmeet : (A_set l ∩ A_set m).Nonempty
    · have h1 := (hbound l m hmeet).1
      exact hdB_ok l m v hv0
        (hv.trans_le ((((min_le_left _ _).trans (min_le_left _ _)).trans h1).trans (min_le_right _ _)))
    · have hEmpty : ∀ u w : ClosedD2, discOffsetCore4D (sep.M_B1 l).disc v.1 u.1 ≠ (sep.M_B1 m).disc.core w :=
        fun u w hEq => hmeet ⟨_, Or.inr ⟨(u, v), ((sep.M_B1 l).disc.extMap_eq (u, v)).symm⟩,
          Or.inr ((sep.M_B1 m).disc.range_core_subset ⟨w, hEq.symm⟩)⟩
      have hEmptySl : ∀ p : ClosedD2 × ClosedD2,
          SwarmV5.swarmDiscSlice (sep.M_B1 l).disc v p.1 ≠ (sep.M_B1 m).disc.core p.2 := fun p hEq =>
        hEmpty p.1 p.2 (((sep.M_B1 l).disc.extMap_eq (p.1, v)).trans hEq)
      refine ⟨fun u w h => (hEmpty u w h).elim, fun u w h => (hEmpty u w h).elim, ⟨{
        finite := Set.finite_empty.subset (fun p hp => (hEmptySl p hp).elim)
        inv := id, involutive := fun _ => rfl, no_fixed := fun p => (hEmptySl p.1 p.2).elim
        opposite := fun p => (hEmptySl p.1 p.2).elim, sign_abs := fun p => (hEmptySl p.1 p.2).elim
        hit := fun p => (hEmptySl p.1 p.2).elim, fill := fun p => (hEmptySl p.1 p.2).elim
      }⟩⟩

end GeneralOffsetVecTransfer

/-! ## Section 3: L-Tapered `ChildA` Cap Transfer Theorem (`r2b_childA_cap_transfer_of_central_slice`) -/

section ChildALocalCapTransfer

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- **Master L-Tapered `ChildA` Pairing & Double-Point Transfer (`r2b_childA_cap_transfer_of_central_slice`)**:
Given ANY L-tapered `CA : SmoothCap4D b_A` and target cap `M_targ : SmoothCap4D b_M`, normal offset
`v : ClosedD2`, central rotation angle `θ_rot : ℝ`, and central radius `r_cent > 1/2` such that:
1. On `Metric.ball (0 : Euc 2) r_cent`, `discCoreMap4D CA.disc u = discOffsetCore4D M_targ.disc v.1 (rotAngle2D θ_rot u)`,
2. On `{1/2 ≤ ‖u‖ ≤ 1}`, `CA.disc.core` avoids `Set.range C₂.disc.core`,
3. `(SwarmV5.swarmDiscSlice M_targ.disc v, C₂.disc.core)` already has inner hits `{‖u‖ < 1/2 ∧ ‖w‖ < 1/2}`,
   transversality, and a `SwarmFilledPairing r η_cap Z_obs`,
transfers ALL THREE (`hHit_inner`, `hHit_transv`, `hPair`) to `(CA, C₂)` with ZERO extra error! -/
theorem r2b_childA_cap_transfer_of_central_slice
    (orient : SmoothOrientation4D M) (η_cap : ControlRadius) (Z_obs : Set M)
    {K₁ K₂ K₃ : Set M}
    {b₁ : FramedDiskBoundary M K₁} {bM : FramedDiskBoundary M K₂} {b₂ : FramedDiskBoundary M K₃}
    (CA : SmoothCap4D b₁) (M_targ : SmoothCap4D bM) (C₂ : SmoothCap4D b₂)
    (v : ClosedD2) (θ_rot r_cent : ℝ) (hr_cent : 1 / 2 < r_cent)
    (hCent : ∀ u : Euc 2, ‖u‖ < r_cent →
      discCoreMap4D CA.disc u = discOffsetCore4D M_targ.disc v.1 (rotAngle2D θ_rot u))
    (hOut_disj : Disjoint (CA.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖})
      (Set.range C₂.disc.core))
    (hSl_inner : ∀ u w : ClosedD2, discOffsetCore4D M_targ.disc v.1 u.1 = C₂.disc.core w →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2)
    (A_sl : SwarmV5.SwarmFilledPairing r η_cap Z_obs
      (SwarmV5.swarmDiscSlice M_targ.disc v) C₂.disc.core
      {p : ClosedD2 × ClosedD2 | SwarmV5.swarmDiscSlice M_targ.disc v p.1 = C₂.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient
        (discOffsetCore4D M_targ.disc v.1) (discCoreMap4D C₂.disc) p.1.1 p.2.1)) :
    (∀ u w : ClosedD2, CA.disc.core u = C₂.disc.core w →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
    (∀ u w : ClosedD2, CA.disc.core u = C₂.disc.core w →
      IsManifoldTransverseAt 4 (discCoreMap4D CA.disc) (discCoreMap4D C₂.disc) u.1 w.1) ∧
    Nonempty (SwarmV5.SwarmFilledPairing r η_cap Z_obs CA.disc.core C₂.disc.core
      {p : ClosedD2 × ClosedD2 | CA.disc.core p.1 = C₂.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient
        (discCoreMap4D CA.disc) (discCoreMap4D C₂.disc) p.1.1 p.2.1)) := by
  have hCA_core_eq : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < r_cent →
      CA.disc.core u = SwarmV5.swarmDiscSlice M_targ.disc v (r2bRotClosedD2 θ_rot u) := fun u hu => by
    change CA.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
      M_targ.disc.framing (r2bRotClosedD2 θ_rot u, v)
    rw [← CA.disc.extMap_eq, ← M_targ.disc.extMap_eq]
    exact hCent u.1 hu
  have hSl_eq : ∀ u : ClosedD2,
      SwarmV5.swarmDiscSlice M_targ.disc v u = discOffsetCore4D M_targ.disc v.1 u.1 := fun u =>
    (M_targ.disc.extMap_eq (u, v)).symm
  have hHit_inner : ∀ u w : ClosedD2, CA.disc.core u = C₂.disc.core w →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2 := fun u w hEq => by
    have hu_lt : ‖(u : Euc 2)‖ < 1 / 2 := by
      by_contra hge; push Not at hge
      exact Set.disjoint_left.mp hOut_disj ⟨u, hge, rfl⟩ ⟨w, hEq.symm⟩
    have hEq' : discOffsetCore4D M_targ.disc v.1 (r2bRotClosedD2 θ_rot u).1 = C₂.disc.core w := by
      rw [← hSl_eq, ← hCA_core_eq u (hu_lt.trans hr_cent)]; exact hEq
    exact ⟨hu_lt, (hSl_inner _ w hEq').2⟩
  let S_sl : Set (ClosedD2 × ClosedD2) :=
    {p | SwarmV5.swarmDiscSlice M_targ.disc v p.1 = C₂.disc.core p.2}
  let S_CA : Set (ClosedD2 × ClosedD2) :=
    {p | CA.disc.core p.1 = C₂.disc.core p.2}
  let e : S_sl ≃ S_CA :=
    { toFun := fun p => ⟨((r2bRotClosedD2 θ_rot).symm p.1.1, p.1.2), by
        have hp_in := (hSl_inner p.1.1 p.1.2 (by rw [← hSl_eq]; exact p.2)).1
        have hnorm : ‖(((r2bRotClosedD2 θ_rot).symm p.1.1 : ClosedD2) : Euc 2)‖ < r_cent := by
          have : ‖(((r2bRotClosedD2 θ_rot).symm p.1.1 : ClosedD2) : Euc 2)‖ = ‖(p.1.1 : Euc 2)‖ :=
            norm_rotAngle2D (-θ_rot) p.1.1.1
          linarith
        show CA.disc.core ((r2bRotClosedD2 θ_rot).symm p.1.1) = C₂.disc.core p.1.2
        rw [hCA_core_eq _ hnorm, (r2bRotClosedD2 θ_rot).apply_symm_apply]; exact p.2⟩
      invFun := fun q => ⟨(r2bRotClosedD2 θ_rot q.1.1, q.1.2), by
        have hq_in := (hHit_inner q.1.1 q.1.2 q.2).1
        show SwarmV5.swarmDiscSlice M_targ.disc v (r2bRotClosedD2 θ_rot q.1.1) = C₂.disc.core q.1.2
        rw [← hCA_core_eq q.1.1 (hq_in.trans hr_cent)]; exact q.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext ((r2bRotClosedD2 θ_rot).apply_symm_apply p.1.1) rfl)
      right_inv := fun q => Subtype.ext (Prod.ext ((r2bRotClosedD2 θ_rot).symm_apply_apply q.1.1) rfl) }
  have hF'_sm : ∀ u : Euc 2,
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discOffsetCore4D M_targ.disc v.1) u := fun u => by
    have hpair : ContDiff ℝ ∞ (fun x : Euc 2 => euc2ProdToEuc4 (x, v.1)) :=
      contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
    exact (M_targ.disc.contMDiff_extMap.comp hpair.contMDiff).contMDiffAt
  have hsgn : ∀ p : S_sl,
      manifoldTransverseSign4D orient (discCoreMap4D CA.disc) (discCoreMap4D C₂.disc)
        (e p).1.1.1 (e p).1.2.1 =
      manifoldTransverseSign4D orient (discOffsetCore4D M_targ.disc v.1) (discCoreMap4D C₂.disc)
        p.1.1.1 p.1.2.1 := fun p => by
    set u₀ : ClosedD2 := (r2bRotClosedD2 θ_rot).symm p.1.1
    have hp_in := (hSl_inner p.1.1 p.1.2 (by rw [← hSl_eq]; exact p.2)).1
    have hu0_norm : ‖(u₀ : Euc 2)‖ < r_cent := by
      have : ‖(u₀ : Euc 2)‖ = ‖(p.1.1 : Euc 2)‖ := norm_rotAngle2D (-θ_rot) p.1.1.1
      linarith
    have hgerm : discCoreMap4D CA.disc =ᶠ[𝓝 u₀.1]
        fun x => discOffsetCore4D M_targ.disc v.1 (rotAngle2D θ_rot x) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu0_norm)] with x hx
      exact hCent x (mem_ball_zero_iff.mp hx)
    have hrot_eq : rotAngle2D θ_rot u₀.1 = p.1.1.1 :=
      congrArg Subtype.val ((r2bRotClosedD2 θ_rot).apply_symm_apply p.1.1)
    have hres := r2b_manifoldTransverseSign4D_comp_rotAngle2D orient (G := discCoreMap4D C₂.disc)
      θ_rot (v := p.1.2.1) (hF'_sm (rotAngle2D θ_rot u₀.1)) hgerm
    rw [hrot_eq] at hres
    exact hres
  have hHit_transv : ∀ u w : ClosedD2, CA.disc.core u = C₂.disc.core w →
      IsManifoldTransverseAt 4 (discCoreMap4D CA.disc) (discCoreMap4D C₂.disc) u.1 w.1 := by
    intro u w hEq
    let q : S_CA := ⟨(u, w), hEq⟩
    let p : S_sl := e.symm q
    have hnz_sl : manifoldTransverseSign4D orient (discOffsetCore4D M_targ.disc v.1)
        (discCoreMap4D C₂.disc) p.1.1.1 p.1.2.1 ≠ 0 := by
      have habs := A_sl.sign_abs p
      intro hz; rw [hz] at habs; norm_num at habs
    have hnz_CA : manifoldTransverseSign4D orient (discCoreMap4D CA.disc)
        (discCoreMap4D C₂.disc) u.1 w.1 ≠ 0 := by
      have h1 := hsgn p
      have heq_ep : e p = q := e.apply_symm_apply q
      rw [heq_ep] at h1
      rw [h1]; exact hnz_sl
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient
      ((CA.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hEq.trans (C₂.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)).symm))).mp hnz_CA
  let B_fin : SwarmV5.SwarmFiniteOppositePairing S_CA
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D CA.disc) (discCoreMap4D C₂.disc)
        p.1.1 p.2.1) :=
    A_sl.toSwarmFiniteOppositePairing.transport e hsgn
  refine ⟨hHit_inner, hHit_transv, ⟨{
    toSwarmFiniteOppositePairing := B_fin
    hit := fun q => q.2
    fill := fun q => by
      let p := e.symm q
      obtain ⟨F, hF, hFC, hFS⟩ := A_sl.fill p
      have hq_eq : e p = q := e.apply_symm_apply q
      have hx1_lt : ‖(q.1.1 : Euc 2)‖ < 1 / 2 := (hHit_inner q.1.1 q.1.2 q.2).1
      have hy1_lt : ‖(q.1.2 : Euc 2)‖ < 1 / 2 := (hHit_inner q.1.1 q.1.2 q.2).2
      set q2 : S_CA := e (A_sl.inv p)
      have hx2_lt : ‖(q2.1.1 : Euc 2)‖ < 1 / 2 := (hHit_inner q2.1.1 q2.1.2 q2.2).1
      have hy2_lt : ‖(q2.1.2 : Euc 2)‖ < 1 / 2 := (hHit_inner q2.1.1 q2.1.2 q2.2).2
      have hR1 : r2bRotClosedD2 θ_rot q.1.1 = p.1.1 := rfl
      have hR2 : r2bRotClosedD2 θ_rot q2.1.1 = (A_sl.inv p).1.1 :=
        (r2bRotClosedD2 θ_rot).apply_symm_apply (A_sl.inv p).1.1
      have hloop := r2b_whitneySegLoop_comp_rotAngle2D_of_central θ_rot
        (f := CA.disc.core) (g := C₂.disc.core)
        (f' := SwarmV5.swarmDiscSlice M_targ.disc v) (g' := C₂.disc.core)
        (fun x hx => hCA_core_eq x (hx.trans_lt hr_cent))
        (fun _ _ => rfl)
        hx1_lt.le hx2_lt.le hy1_lt.le hy2_lt.le
        q.2 q2.2
        (by rw [hR1]; exact A_sl.hit p)
        (by rw [hR2]; exact A_sl.hit (A_sl.inv p))
      refine ⟨F, fun z => ?_, hFC, hFS⟩
      rw [hF z]
      have hinv_eq : B_fin.inv q = q2 := by
        change e (A_sl.inv (e.symm q)) = e (A_sl.inv p); rfl
      have hEqLoop : whitneySegLoop CA.disc.core C₂.disc.core q.1.1 q2.1.1 q.1.2 q2.1.2 q.2 q2.2 z =
          whitneySegLoop (SwarmV5.swarmDiscSlice M_targ.disc v) C₂.disc.core
            p.1.1 (A_sl.inv p).1.1 p.1.2 (A_sl.inv p).1.2 (A_sl.hit p) (A_sl.hit (A_sl.inv p)) z := by
        rw [congrFun (congrArg DFunLike.coe hloop) z]
        simp only [whitneySegLoop, ContinuousMap.coe_mk, hR1, hR2]; rfl
      simpa only [hinv_eq] using hEqLoop.symm
  }⟩⟩

omit [SecondCountableTopology M] in
/-- **Finite Double-Point Transfer for an L-Tapered `ChildA` Cap (`r2b_childA_doublePoints_finite_of_central_slice`)**:
If `CA.disc.core` has no double points outside `{‖u‖ < 1/2}` and agrees with a rotated slice
`u ↦ discOffsetCore4D M_targ.disc v.1 (rotAngle2D θ_rot u)` on `{‖u‖ < r_cent}` (`r_cent > 1/2`)
whose self-double-points are finite, then `CA.disc.doublePoints.Finite`. -/
theorem r2b_childA_doublePoints_finite_of_central_slice
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {bM : FramedDiskBoundary M K₂}
    (CA : SmoothCap4D b₁) (M_targ : SmoothCap4D bM)
    (v : ClosedD2) (θ_rot r_cent : ℝ) (hr_cent : 1 / 2 < r_cent)
    (hCent : ∀ u : Euc 2, ‖u‖ < r_cent →
      discCoreMap4D CA.disc u = discOffsetCore4D M_targ.disc v.1 (rotAngle2D θ_rot u))
    (hDP_inner : ∀ u w : ClosedD2, u ≠ w → CA.disc.core u = CA.disc.core w →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2)
    (hSl_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      discOffsetCore4D M_targ.disc v.1 p.1.1 = discOffsetCore4D M_targ.disc v.1 p.2.1}.Finite) :
    CA.disc.doublePoints.Finite := by
  let R := r2bRotClosedD2 θ_rot
  let emb : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p => (R p.1, R p.2)
  have hemb_inj : Function.Injective emb := fun p q h =>
    Prod.ext (R.injective (congrArg Prod.fst h)) (R.injective (congrArg Prod.snd h))
  refine Set.Finite.of_finite_image (f := emb) ?_ (hemb_inj.injOn)
  refine hSl_fin.subset ?_
  rintro _ ⟨⟨u, w⟩, ⟨huw, hEq⟩, rfl⟩
  obtain ⟨hu, hw⟩ := hDP_inner u w huw hEq
  refine ⟨fun h => huw (R.injective h), ?_⟩
  have h1 : CA.disc.core u = discOffsetCore4D M_targ.disc v.1 (R u).1 := by
    change CA.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← CA.disc.extMap_eq]; exact hCent u.1 (hu.trans hr_cent)
  have h2 : CA.disc.core w = discOffsetCore4D M_targ.disc v.1 (R w).1 := by
    change CA.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← CA.disc.extMap_eq]; exact hCent w.1 (hw.trans hr_cent)
  rw [← h1, ← h2]; exact hEq

end ChildALocalCapTransfer

#print axioms Poincare4DModern.Core.r2b_whitneySegLoop_comp_rotAngle2D_of_central
#print axioms Poincare4DModern.Core.r2b_manifoldTransverseSign4D_comp_rotAngle2D
#print axioms Poincare4DModern.Core.r2b_offset_vec_doublePoints_finite
#print axioms Poincare4DModern.Core.r2b_offset_vec_transfer_distinct
#print axioms Poincare4DModern.Core.r2b_offset_vec_transfer_self
#print axioms Poincare4DModern.Core.r2b_sep_simultaneous_childA_thresholds
#print axioms Poincare4DModern.Core.r2b_childA_cap_transfer_of_central_slice
#print axioms Poincare4DModern.Core.r2b_childA_doublePoints_finite_of_central_slice

end Poincare4DModern.Core
