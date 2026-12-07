import Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

/-! Obstruction from the full normal-plane agreement requirements in the
annular neck data (rather than agreement only on a small normal disk). -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private def neckCollisionPoint (z : ℝ) (hz : |z| < 1) : SphereS2 :=
  ⟨WithLp.toLp 2 ![Real.sqrt (1 - z ^ 2), 0, z], by
    have harg : 0 ≤ 1 - z ^ 2 := by
      have hz' := abs_lt.mp hz
      nlinarith [mul_pos (show 0 < 1 - z by linarith) (show 0 < 1 + z by linarith)]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero]
    rw [Real.sq_sqrt harg]
    have heq : 1 - z ^ 2 + z ^ 2 = 1 := by ring
    rw [heq, Real.sqrt_one]⟩

private def neckCollisionBottom : SphereS2 :=
  neckCollisionPoint (5 / 13) (by norm_num)

private def neckCollisionTop : SphereS2 :=
  neckCollisionPoint (8 / 13) (by norm_num)

private def neckCollisionNormal (ε : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![0, 2 / ε]

private lemma neckH_deriv_zero_of_lt {z : ℝ} (hz : z < -1 / 8) :
    deriv neckH z = 0 := by
  have hevent : neckH =ᶠ[𝓝 z] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hz] with z' hz'
    exact neckH_of_le (mem_Iio.mp hz').le
  rw [hevent.deriv_eq, deriv_const]

private lemma neckH_deriv_zero_of_gt {z : ℝ} (hz : 1 / 8 < z) :
    deriv neckH z = 0 := by
  have hevent : neckH =ᶠ[𝓝 z] (fun _ : ℝ => (-1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz'
    exact neckH_of_ge (mem_Ioi.mp hz').le
  rw [hevent.deriv_eq, deriv_const]

private lemma neckCollisionNormal_big {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    2 ≤ ‖neckCollisionNormal ε‖ := by
  have hcoord : neckCollisionNormal ε 1 = 2 / ε := rfl
  have hnorm := PiLp.norm_apply_le (neckCollisionNormal ε) (1 : Fin 2)
  rw [hcoord, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hε)] at hnorm
  exact ((le_div_iff₀ hε).mpr (by linarith : (2 : ℝ) * ε ≤ 2)).trans hnorm

private lemma neckModelMapZ_collision_flat {ε : ℝ} (hε : 0 < ε) :
    neckModelMapZ (1 / 2) ε (neckCollisionBottom.1, neckCollisionNormal ε) =
      neckModelMapZ (1 / 2) ε (neckCollisionTop.1, 0) := by
  let b := neckCollisionBottom
  let t := neckCollisionTop
  have hb0 : b.1 0 = Real.sqrt (1 - (5 / 13 : ℝ) ^ 2) := rfl
  have hb1 : b.1 1 = 0 := rfl
  have hb2 : b.1 2 = (5 / 13 : ℝ) := rfl
  have ht0 : t.1 0 = Real.sqrt (1 - (8 / 13 : ℝ) ^ 2) := rfl
  have ht1 : t.1 1 = 0 := rfl
  have ht2 : t.1 2 = (8 / 13 : ℝ) := rfl
  have hb0p : 0 < b.1 0 := by rw [hb0]; exact Real.sqrt_pos.mpr (by norm_num)
  have ht0p : 0 < t.1 0 := by rw [ht0]; exact Real.sqrt_pos.mpr (by norm_num)
  have hbρ : Real.sqrt (b.1 0 ^ 2 + b.1 1 ^ 2) = b.1 0 := by
    rw [hb1]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hb0p]
  have htρ : Real.sqrt (t.1 0 ^ 2 + t.1 1 ^ 2) = t.1 0 := by
    rw [ht1]; simp [Real.sqrt_sq_eq_abs, abs_of_pos ht0p]
  have hbz : 2 * (b.1 2 - 1 / 2) = (-3 / 13 : ℝ) := by rw [hb2]; norm_num
  have htz : 2 * (t.1 2 - 1 / 2) = (3 / 13 : ℝ) := by rw [ht2]; norm_num
  have hdb : deriv neckH (-3 / 13) = 0 := neckH_deriv_zero_of_lt (by norm_num)
  have hdt : deriv neckH (3 / 13) = 0 := neckH_deriv_zero_of_gt (by norm_num)
  have hHb : neckH (-3 / 13) = 1 := neckH_of_le (by norm_num)
  have hHt : neckH (3 / 13) = -1 := neckH_of_ge (by norm_num)
  have hRb : neckR (-3 / 13) = neckR (3 / 13) := by norm_num [neckR]
  have hv0 : neckCollisionNormal ε 0 = 0 := rfl
  have hv1 : neckCollisionNormal ε 1 = 2 / ε := rfl
  have hsb : Real.sqrt ((32 * (-3 / 13 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) =
      (96 / 13 : ℝ) := by
    rw [show (32 * (-3 / 13 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 = (96 / 13 : ℝ) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_pos (by norm_num)]
  have hst : Real.sqrt ((32 * (3 / 13 : ℝ)) ^ 2 + (0 : ℝ) ^ 2) =
      (96 / 13 : ℝ) := by
    rw [show (32 * (3 / 13 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 = (96 / 13 : ℝ) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_pos (by norm_num)]
  change neckModelMapZ (1 / 2) ε (b.1, neckCollisionNormal ε) =
    neckModelMapZ (1 / 2) ε (t.1, 0)
  unfold neckModelMapZ
  dsimp only [Prod.fst, Prod.snd]
  rw [hbz, htz, hdb, hdt, hHb, hHt, hRb, hbρ, htρ, hsb, hst, hb1, ht1, hv0, hv1]
  have hbdiv : b.1 0 / b.1 0 = 1 := div_self hb0p.ne'
  have htdiv : t.1 0 / t.1 0 = 1 := div_self ht0p.ne'
  rw [hbdiv, htdiv]
  ext i
  fin_cases i <;> norm_num [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    hε.ne'] <;> field_simp [hε.ne'] <;> ring

/-- Every purported neck with a full-plane bottom extension collapsing outside
radius two intersects the deleted southern cap of its positive pushoff. -/
theorem offDiskNeckCollision_intersects_deletedCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hOff : ∀ (w : SphereS2) (v : Euc 2), 2 ≤ ‖v‖ → L.extMap (w.1,v) = L.core w) :
    ∃ (wL wG : SphereS2),
      L.core wL = (G.shiftFrame v₁ r₀ hr₀ hb₁).core wG ∧ wG.1 2 ≤ -1 / 4 := by
  let b := neckCollisionBottom
  let t := neckCollisionTop
  have hb : b.1 2 = (5 / 13 : ℝ) := rfl
  have ht : t.1 2 = (8 / 13 : ℝ) := rfl
  let wL : SphereS2 := ⟨doubleBeltMid b.1, doubleBeltMid_mem_sphere (by rw [hb]; norm_num)⟩
  let wG : SphereS2 := ⟨doubleCapNorth t.1, doubleCapNorth_mem_sphere (by rw [ht]; norm_num)⟩
  let v := neckCollisionNormal N.ε₁
  have hbottom := N.agree_north_bot (b.1,v) b.2 (by change 5 / 16 < b.1 2; rw [hb]; norm_num)
    (by change b.1 2 < 7 / 16; rw [hb]; norm_num)
  have htop := N.agree_north_top (t.1,0) t.2 (by change 9 / 16 < t.1 2; rw [ht]; norm_num)
    (by change t.1 2 < 11 / 16; rw [ht]; norm_num)
  have hL := hOff wL v (neckCollisionNormal_big N.hε₁_pos N.hε₁_le)
  have hG := (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap_eq wG ⟨0, mem_closedBall_self zero_le_one⟩
  have hcollision : neckModelMapZ (1 / 2) N.ε₁ (b.1,v) =
      neckModelMapZ (1 / 2) N.ε₁ (t.1,0) := neckModelMapZ_collision_flat N.hε₁_pos
  refine ⟨wL, wG, ?_, ?_⟩
  · exact hL.symm.trans (hbottom.trans ((congrArg N.ψ₁ hcollision).trans (htop.symm.trans hG)))
  · change doubleCapLatNorth (t.1 2) ≤ -1 / 4
    rw [ht, doubleCapLatNorth_of_le (by norm_num)]
    norm_num

/-- The full-plane overlap identities and positive-pushoff-zone condition of the
purported family are inconsistent for a sphere extension that collapses outside
radius two. -/
theorem no_doubleTubedCliffordNeckFamily_of_offDiskCore
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (L : χ → AnnularCInfFramedSphere M ∅)
    (F : DoubleTubedCliffordNeckFamily orient C discCInf L)
    (k : χ)
    (hOff : ∀ (w : SphereS2) (v : Euc 2), 2 ≤ ‖v‖ → (L k).extMap (w.1,v) = (L k).core w) :
    False := by
  obtain ⟨wL,wG,hLG,hcap⟩ := offDiskNeckCollision_intersects_deletedCap (F.N k) hOff
  exact (not_lt_of_ge hcap) (F.L_gPos_zone k k wL wG hLG).2

#print axioms offDiskNeckCollision_intersects_deletedCap
#print axioms no_doubleTubedCliffordNeckFamily_of_offDiskCore

end Poincare4DModern.Outer
