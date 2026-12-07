import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Fill_02A_SegmentDodgeA14D

/-!
# AGY #73 — Frontier #2 Witness-Form M3.4 Part 02: Parallel-Copy Stability & Filling Upgraders (`SwarmV5FinalM3Fill_02_ParallelCopyStabilityA14D`)

Lifts `m2.sym_pair_fill_U` and `m2.sym_pair_fill_sym` from zero-offset `(m2.sym l).sphere.core`
(`v = 0`) to arbitrary small constant-offset parallel copies `v` (`‖v.1‖ < ε_tol l`) directly on
frozen Amendment **A1** (`m2 : SwarmV5FinalM2_A1 fb pre`), with **ZERO** extra hypotheses:

- `SwarmV5FinalM3FillSUPairProp` & `SwarmV5FinalM3FillSSPairProp`: clean parallel-copy opposite-sign
  fixed-point-free involution + pole clearance + outer-endpoint/segment clearance + ready-to-call
  `η_fill` filling-disc upgrade (via Claude-gated `swarmV5FinalM3_upgrade_sym_disc_fill` `30,398`
  and `swarmV5FinalM3_upgrade_sym_sym_fill` `30,235`).
- `SwarmV5FinalM3FillSpec_A1 fb pre m2`: complete global tolerance, dodging, and parallel-copy
  filling package covering `SU` and all three `SS` regimes (`l₁ ≠ l₂`, `l₁ = l₂ ∧ v₁ ≠ v₂` with
  zero diagonal hits via `swarmW10_twoSphere_constPushoff_stability_same`, and `l₁ = l₂ ∧ v₁ = v₂`
  off-diagonal self-hits).
- **`swarmV5FinalM3Fill_exists_spec_A1`**: **UNCONDITIONAL** existence for EVERY
  `(fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)`.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

section ParallelCopySpecA1

/-- Parallel-copy `SU` pairing, pole/outer/segment clearance, and `η_fill` filling-disc upgrade
at constant pushoff offset `v` on `(m2.sym l).sphere` against `U(k, b)`. -/
def SwarmV5FinalM3FillSUPairProp
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (ψ : Euc 2 ≃ₜ Euc 2)
    (ψ_fix : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u)
    (ρ_cap_max : ClosedD2 → ℝ) (pSep δp : ℝ)
    (l k : fb.B.S3.S.κ) (b : Bool) (v : ClosedD2) : Prop :=
  ∃ inv : SwarmV5FinalM3SUv m2 l k b v → SwarmV5FinalM3SUv m2 l k b v,
    Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
    (∀ q : SwarmV5FinalM3SUv m2 l k b v,
      manifoldTransverseSign4D P.orient
        (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D q.1.1 u, v.1))
        (swarmV5FinalM3FillUMap fb k b) (sphereLocalCoord4D q.1.1) q.1.2.1 ≠ 0) ∧
    (∀ q : SwarmV5FinalM3SUv m2 l k b v,
      decide (0 < manifoldTransverseSign4D P.orient
        (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (inv q).1.1 u, v.1))
        (swarmV5FinalM3FillUMap fb k b) (sphereLocalCoord4D (inv q).1.1) (inv q).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D q.1.1 u, v.1))
        (swarmV5FinalM3FillUMap fb k b) (sphereLocalCoord4D q.1.1) q.1.2.1))) ∧
    (∀ (q : SwarmV5FinalM3SUv m2 l k b v) (u_g : SphereS2),
      dist u_g symHitPole < δp → pSep / 2 ≤ dist q.1.1 u_g) ∧
    (∀ q : SwarmV5FinalM3SUv m2 l k b v,
      ‖q.1.2.1‖ < 1 / 2 ∧ ψ =ᶠ[𝓝 q.1.2.1] id ∧
      ψ q.1.2.1 = q.1.2.1 ∧ ψ.symm q.1.2.1 = q.1.2.1 ∧
      ∀ h : swarmV5FinalM3FillHitsOnU_A1 m2 k b,
        ρ_cap_max h.1.2.1 ≤ ‖q.1.2.1 - ψ.symm h.1.2.1.1‖) ∧
    (∀ (q : SwarmV5FinalM3SUv m2 l k b v) (t : Set.Icc (0 : ℝ) 1)
        (h : swarmV5FinalM3FillHitsOnU_A1 m2 k b),
      ρ_cap_max h.1.2.1 ≤ ‖(closedD2SegPath q.1.2 (inv q).1.2 t).1 - ψ.symm h.1.2.1.1‖) ∧
    (∀ (q : SwarmV5FinalM3SUv m2 l k b v) (u_g : SphereS2) (flip_b : Bool)
        (f g : C(ClosedD2, M)) (x₁ x₂ : ClosedD2) (w₁ w₂ : Euc 2)
        (hf₁ : f x₁ = g q.1.2) (hf₂ : f x₂ = g (inv q).1.2),
      dist u_g symHitPole < δp →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁) = q.1.1 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂) = (inv q).1.1 →
      (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
        (m2.sym l).sphere.parallelPushoff v
          (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
      (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg q.1.2 (inv q).1.2 t.1 t.2.1 t.2.2) =
        swarmV5FinalUCore fb k b
          (swarmV5FinalM3FillDiffeoOnD2 ψ ψ_fix (closedD2SegPath q.1.2 (inv q).1.2 t))) →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
          whitneySegLoop f g x₁ x₂ q.1.2 (inv q).1.2 hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D₁))

/-- Parallel-copy `SS` pairing, pole clearance, and `η_fill` filling-disc upgrade at constant
pushoff offsets `(v₁, v₂)` covering `l₁ ≠ l₂`, `l₁ = l₂ ∧ v₁ ≠ v₂`, and `l₁ = l₂ ∧ v₁ = v₂`. -/
def SwarmV5FinalM3FillSSPairProp
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (pSep₁ pSep₂ δp₁ δp₂ : ℝ)
    (l₁ l₂ : fb.B.S3.S.κ) (v₁ v₂ : ClosedD2) : Prop :=
  ∃ inv : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂ → SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
    Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
    (∀ q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
      manifoldTransverseSign4D P.orient
        (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D q.1.1 u, v₁.1))
        (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D q.1.2 u, v₂.1))
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) ≠ 0) ∧
    (∀ q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
      decide (0 < manifoldTransverseSign4D P.orient
        (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (inv q).1.1 u, v₁.1))
        (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D (inv q).1.2 u, v₂.1))
        (sphereLocalCoord4D (inv q).1.1) (sphereLocalCoord4D (inv q).1.2)) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D q.1.1 u, v₁.1))
        (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D q.1.2 u, v₂.1))
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)))) ∧
    (∀ (q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂) (u_g1 u_g2 : SphereS2),
      dist u_g1 symHitPole < δp₁ → dist u_g2 symHitPole < δp₂ →
      pSep₁ / 2 ≤ dist q.1.1 u_g1 ∧ pSep₂ / 2 ≤ dist q.1.2 u_g2) ∧
    (∀ (q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂) (u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
        (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
        (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
      dist u_g1 symHitPole < δp₁ → dist u_g2 symHitPole < δp₂ →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₁) = q.1.1 →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₂) = (inv q).1.1 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₁) = q.1.2 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₂) = (inv q).1.2 →
      (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
        (m2.sym l₁).sphere.parallelPushoff v₁
          (swarmW12SphereFlipHomeo u_g1 flip₁
            (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
      (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
        (m2.sym l₂).sphere.parallelPushoff v₂
          (swarmW12SphereFlipHomeo u_g2 flip₂
            (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
          whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D₁))

/-- **Complete Unconditional Parallel-Copy Stability & Filling-Upgrade Package** on frozen
Amendment **A1** (`m2 : SwarmV5FinalM2_A1 fb pre`). -/
structure SwarmV5FinalM3FillSpec_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) where
  poleSep : fb.B.S3.S.κ → ℝ
  ε_tol : fb.B.S3.S.κ → ℝ
  δ_pole : fb.B.S3.S.κ → ℝ
  ρ_loc_max : fb.B.S3.S.κ → ℝ
  poleSep_pos : ∀ l, 0 < poleSep l
  ε_tol_pos : ∀ l, 0 < ε_tol l
  ε_tol_le_q : ∀ l, ε_tol l ≤ 1 / 4
  δ_pole_pos : ∀ l, 0 < δ_pole l
  δ_pole_le_sep : ∀ l, δ_pole l ≤ poleSep l / 4
  ρ_loc_eq : ∀ l, ρ_loc_max l = poleSep l / 8
  ψ : fb.B.S3.S.κ → Bool → (Euc 2 ≃ₜ Euc 2)
  ψ_cd : ∀ k b, ContDiff ℝ ∞ (ψ k b) ∧ ContDiff ℝ ∞ (ψ k b).symm
  ψ_fix_outer : ∀ k b (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ψ k b u = u ∧ (ψ k b).symm u = u
  ρ_cap_max : fb.B.S3.S.κ → Bool → ClosedD2 → ℝ
  ρ_cap_max_pos : ∀ k b x, 0 < ρ_cap_max k b x
  UU_fix_ev : ∀ k b (z : ClosedD2), z ∈ swarmV5FinalUSegSet fb k b →
    ψ k b =ᶠ[𝓝 z.1] id ∧ ψ k b z.1 = z.1 ∧ (ψ k b).symm z.1 = z.1 ∧
      ∀ h : swarmV5FinalM3FillHitsOnU_A1 m2 k b,
        ρ_cap_max k b h.1.2.1 ≤ ‖z.1 - (ψ k b).symm h.1.2.1.1‖
  su_pair_fill : ∀ l k (b : Bool) (v : ClosedD2), ‖v.1‖ < ε_tol l →
    SwarmV5FinalM3FillSUPairProp m2 (ψ k b) (ψ_fix_outer k b) (ρ_cap_max k b)
      (poleSep l) (δ_pole l) l k b v
  ss_pair_fill : ∀ l₁ l₂ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε_tol l₁ → ‖v₂.1‖ < ε_tol l₂ →
    SwarmV5FinalM3FillSSPairProp m2 (poleSep l₁) (poleSep l₂) (δ_pole l₁) (δ_pole l₂) l₁ l₂ v₁ v₂

private lemma swarmV5FinalM3Fill_SUPairProp_mono_dp
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ψ ψ_fix ρ_cap_max pSep δp δp' l k b v}
    (hle : δp' ≤ δp)
    (h : SwarmV5FinalM3FillSUPairProp m2 ψ ψ_fix ρ_cap_max pSep δp l k b v) :
    SwarmV5FinalM3FillSUPairProp m2 ψ ψ_fix ρ_cap_max pSep δp' l k b v := by
  obtain ⟨inv, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨inv, h1, h2, h3, h4,
    fun q u_g hug => h5 q u_g (hug.trans_le hle), h6, h7,
    fun q u_g fl f g x₁ x₂ w₁ w₂ hf₁ hf₂ hug =>
      h8 q u_g fl f g x₁ x₂ w₁ w₂ hf₁ hf₂ (hug.trans_le hle)⟩

private lemma swarmV5FinalM3Fill_SSPairProp_mono_dp
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {pSep₁ pSep₂ δp₁ δp₂ δp₁' δp₂' l₁ l₂ v₁ v₂}
    (h1le : δp₁' ≤ δp₁) (h2le : δp₂' ≤ δp₂)
    (h : SwarmV5FinalM3FillSSPairProp m2 pSep₁ pSep₂ δp₁ δp₂ l₁ l₂ v₁ v₂) :
    SwarmV5FinalM3FillSSPairProp m2 pSep₁ pSep₂ δp₁' δp₂' l₁ l₂ v₁ v₂ := by
  obtain ⟨inv, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨inv, h1, h2, h3, h4,
    fun q u₁ u₂ hu₁ hu₂ => h5 q u₁ u₂ (hu₁.trans_le h1le) (hu₂.trans_le h2le),
    fun q u₁ u₂ fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂ hu₁ hu₂ =>
      h6 q u₁ u₂ fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
        (hu₁.trans_le h1le) (hu₂.trans_le h2le)⟩

set_option maxHeartbeats 600000 in
private lemma swarmV5FinalM3Fill_pair_SU_tol
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (invU0 : ∀ l k b, SwarmV5FinalM3SU0 m2 l k b → SwarmV5FinalM3SU0 m2 l k b)
    (hinv_U : ∀ l k b, Function.Involutive (invU0 l k b))
    (hne_U : ∀ l k b p, invU0 l k b p ≠ p)
    (hflip_U : ∀ l k b p,
      decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l).sphere (invU0 l k b p).1.1)
        (swarmV5FinalM3FillUMap fb k b)
        (sphereLocalCoord4D (invU0 l k b p).1.1) (invU0 l k b p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
        (swarmV5FinalM3FillUMap fb k b)
        (sphereLocalCoord4D p.1.1) p.1.2.1)))
    (hfill_U : ∀ l k b (p : SwarmV5FinalM3SU0 m2 l k b),
      ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (invU0 l k b p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then (m2.sym l).sphere.core (γS (swarmV5FinalBdyParam z))
          else swarmV5FinalUCore fb k b
            (closedD2SegPath p.1.2 (invU0 l k b p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range D))
    (dodge : ∀ k b, SwarmV5FinalM3FillCapDodge_A1 fb pre m2 invU0 k b)
    {pSep : ℝ} (hpSep_pos : 0 < pSep) (l k : fb.B.S3.S.κ) (b : Bool)
    (hpSep_le : ∀ p : SwarmV5FinalM3SU0 m2 l k b, pSep ≤ dist p.1.1 symHitPole) :
    ∃ (ε δp : ℝ), 0 < ε ∧ 0 < δp ∧
      ∀ v : ClosedD2, ‖v.1‖ < ε →
        SwarmV5FinalM3FillSUPairProp m2 (dodge k b).ψ (dodge k b).ψ_fix_outer
          (dodge k b).ρ_cap_max pSep δp l k b v := by
  classical
  let dg := dodge k b
  let U := swarmV5FinalM3FillUDiscK fb k b
  let _ : Fintype (SwarmV5FinalM3SU0 m2 l k b) := (swarmV5FinalM3Fill_SU0_finite m2 l k b).fintype
  have hup_p : ∀ p : SwarmV5FinalM3SU0 m2 l k b,
      ∃ (δpt δv : ℝ), 0 < δpt ∧ 0 < δv ∧
        ∀ (v : ClosedD2) (u_g : SphereS2) (flip_b : Bool)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁' y₂' : ClosedD2) (w₁ w₂ : Euc 2)
          (hf₁ : f x₁ = g y₁') (hf₂ : f x₂ = g y₂'),
          ‖v.1‖ < δv → dist u_g symHitPole < δpt →
          dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) p.1.1 < δpt →
          dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) (invU0 l k b p).1.1 < δpt →
          dist y₁' p.1.2 < δpt → dist y₂' (invU0 l k b p).1.2 < δpt →
          swarmV5FinalM3FillDiffeoOnD2 dg.ψ dg.ψ_fix_outer y₁' = y₁' →
          swarmV5FinalM3FillDiffeoOnD2 dg.ψ dg.ψ_fix_outer y₂' = y₂' →
          (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            (m2.sym l).sphere.parallelPushoff v
              (swarmW12SphereFlipHomeo u_g flip_b
                (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2) =
            swarmV5FinalUCore fb k b
              (swarmV5FinalM3FillDiffeoOnD2 dg.ψ dg.ψ_fix_outer (closedD2SegPath y₁' y₂' t))) →
          ∃ D₁ : C(ClosedD2, M),
            (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁' y₂' hf₁ hf₂ z) ∧
            Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D₁) := fun p => by
    obtain ⟨γS, D₀, hγ0, hγ1, hγne, hDbdy, hDav, hDsm⟩ := hfill_U l k b p
    have hUcore : U.core = swarmV5FinalUCore fb k b := swarmV5FinalM3FillUDiscK_core fb k b
    obtain ⟨δpt, δv, hδpt, hδv, hspec⟩ := swarmV5FinalM3_upgrade_sym_disc_fill η_fill P.continuous_r
      (swarmV5FinalM3Fill_isClosed_bodyObs fb) (m2.sym l).sphere U
      (m2.sym_small_fineFill l) (swarmV5FinalM3Fill_U_small_fineFill fb k b)
      (m2.sym_avoid_bodyObs l) dg.W_dodge (hUcore.symm ▸ dg.W_dodge_avoid_obs)
      p.1.1 (invU0 l k b p).1.1 p.1.2 (invU0 l k b p).1.2
      (hUcore.symm ▸ p.2) (hUcore.symm ▸ (invU0 l k b p).2)
      γS hγ0 hγ1 hγne D₀ (by intro z; rw [hDbdy z, hUcore]) hDav hDsm
    exact ⟨δpt, δv, hδpt, hδv, fun v u_g fl f g x₁ x₂ y₁' y₂' w₁ w₂ hf₁ hf₂
        hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 hfe hge =>
      hspec v u_g fl f g x₁ x₂ y₁' y₂' w₁ w₂ (swarmV5FinalM3FillDiffeoOnD2 dg.ψ dg.ψ_fix_outer)
        hf₁ hf₂ hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 dg.ψ_chord_case hfe
        (by intro t; rw [hge t, hUcore])⟩
  choose δpt_p δv_p hδpt_p hδv_p hup_spec using hup_p
  let δ0 : ℝ := min (pSep / 4) (min dg.δ_end (dg.d_seg / 4))
  have hδ0 : 0 < δ0 := lt_min (by linarith) (lt_min dg.δ_end_pos (by linarith [dg.d_seg_pos]))
  let δp : ℝ := Finset.univ.fold min δ0 δpt_p
  have hδp := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ δ0 δpt_p hδ0 fun p _ => hδpt_p p
  obtain ⟨_, ε_st, hεst_pos, _, hstab⟩ := swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
    U (m2.sym l).sphere
    (fun x u h => by
      rw [swarmV5FinalM3FillUDiscK_core] at h
      linarith [(swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 h.symm).2])
    (fun x u h => by
      rw [swarmV5FinalM3FillUDiscK_core] at h
      exact swarmV5FinalM3Fill_U_sym_local_sign_ne m2 l k b x u h)
    hδp.1
  let ε : ℝ := Finset.univ.fold min ε_st δv_p
  have hε := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ ε_st δv_p hεst_pos fun p _ => hδv_p p
  refine ⟨ε, δp, hε.1, hδp.1, fun v hv => ?_⟩
  obtain ⟨e_raw, he_dist, he_sgn⟩ := hstab v (hv.trans_le hε.2.1)
  have hUc_pt : ∀ x : ClosedD2, U.core x = swarmV5FinalUCore fb k b x := fun _ => by cases b <;> rfl
  let sw0 : SwarmV5FinalM3SU0 m2 l k b ≃
      {p : ClosedD2 × SphereS2 | U.core p.1 = (m2.sym l).sphere.core p.2} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), (hUc_pt p.1.2).trans p.2.symm⟩
      invFun := fun p => ⟨(p.1.2, p.1.1), ((hUc_pt p.1.1).symm.trans p.2).symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let swv : {q : ClosedD2 × SphereS2 | U.core q.1 = (m2.sym l).sphere.parallelPushoff v q.2} ≃
      SwarmV5FinalM3SUv m2 l k b v :=
    { toFun := fun q => ⟨(q.1.2, q.1.1), ((hUc_pt q.1.1).symm.trans q.2).symm⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), (hUc_pt q.1.2).trans q.2.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let e := (sw0.trans e_raw).trans swv
  have hed : ∀ p, dist (e p).1.1 p.1.1 < δp ∧ dist (e p).1.2 p.1.2 < δp := fun p =>
    ⟨(he_dist (sw0 p)).2, (he_dist (sw0 p)).1⟩
  have hes : ∀ p,
      manifoldTransverseSign4D P.orient
        (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v.1))
        (swarmV5FinalM3FillUMap fb k b) (sphereLocalCoord4D (e p).1.1) (e p).1.2.1 =
      manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
        (swarmV5FinalM3FillUMap fb k b) (sphereLocalCoord4D p.1.1) p.1.2.1 := fun p => by
    have h1 : (m2.sym l).sphere.extMap
        (sphereLocalParam4D (e p).1.1 (sphereLocalCoord4D (e p).1.1), v.1) =
        swarmV5FinalM3FillUMap fb k b (e p).1.2.1 := by
      rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym l).sphere.extMap_eq,
        ← swarmV5FinalM3FillUDiscK_map, discCoreMap4D_eq_core, swarmV5FinalM3FillUDiscK_core]
      exact (e p).2
    have h0 : sphereLocalCoreMap4D (m2.sym l).sphere p.1.1 (sphereLocalCoord4D p.1.1) =
        swarmV5FinalM3FillUMap fb k b p.1.2.1 := by
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D,
        (m2.sym l).sphere.extMap_eq p.1.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        ← swarmV5FinalM3FillUDiscK_map, discCoreMap4D_eq_core, swarmV5FinalM3FillUDiscK_core]
      exact p.2
    rw [← manifoldTransverseSign4D_swap P.orient h1, ← manifoldTransverseSign4D_swap P.orient h0,
      ← swarmV5FinalM3FillUDiscK_map]
    exact he_sgn (sw0 p)
  have htr := swarmV5FinalM3Fill_transport_involution e
    (fun p => manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1) (swarmV5FinalM3FillUMap fb k b)
      (sphereLocalCoord4D p.1.1) p.1.2.1)
    (fun q => manifoldTransverseSign4D P.orient
      (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D q.1.1 u, v.1))
      (swarmV5FinalM3FillUMap fb k b) (sphereLocalCoord4D q.1.1) q.1.2.1)
    (Or.inl rfl)
    (fun p => swarmV5FinalM3Fill_sym_U_local_sign_ne m2 l k b p.1.1 p.1.2 p.2)
    (fun p => by simp [hes p])
    (invU0 l k b) (hinv_U l k b) (hne_U l k b) (hflip_U l k b)
  refine ⟨fun q => e (invU0 l k b (e.symm q)), htr.1, htr.2.1, ?_, htr.2.2, ?_, ?_, ?_, ?_⟩
  · intro q; set p := e.symm q; have hq : q = e p := (e.apply_symm_apply q).symm
    rw [hq, hes p]; exact swarmV5FinalM3Fill_sym_U_local_sign_ne m2 l k b p.1.1 p.1.2 p.2
  · intro q u_g hug; set p := e.symm q; have hq : q = e p := (e.apply_symm_apply q).symm
    rw [hq]
    have h1 := hpSep_le p
    have h2 : dist (e p).1.1 p.1.1 < pSep / 4 := (hed p).1.trans_le (hδp.2.1.trans (min_le_left _ _))
    have h3 : dist u_g symHitPole < pSep / 4 := hug.trans_le (hδp.2.1.trans (min_le_left _ _))
    have ht1 := dist_triangle p.1.1 (e p).1.1 symHitPole
    have ht2 := dist_triangle (e p).1.1 u_g symHitPole
    rw [dist_comm p.1.1 (e p).1.1] at ht1; linarith
  · intro q; set p := e.symm q; have hq : q = e p := (e.apply_symm_apply q).symm
    rw [hq]
    exact dg.US_end_fix_ev l p (e p).1.2
      ((hed p).2.trans_le (hδp.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))))
  · intro q t h; set p := e.symm q; have hq : q = e p := (e.apply_symm_apply q).symm
    have h1 : dist q.1.2 p.1.2 < dg.d_seg / 4 := by
      rw [hq]; exact (hed p).2.trans_le (hδp.2.1.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : dist (e (invU0 l k b p)).1.2 (invU0 l k b p).1.2 < dg.d_seg / 4 :=
      (hed (invU0 l k b p)).2.trans_le (hδp.2.1.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact dg.US_seg_clear l p q.1.2 (e (invU0 l k b p)).1.2 h1 h2 t h
  · intro q u_g fl f g x₁ x₂ w₁ w₂ hf₁ hf₂ hug hw1 hw2 hfe hge
    set p := e.symm q
    have hq : q = e p := (e.apply_symm_apply q).symm
    have hle_pt : δp ≤ δpt_p p := hδp.2.2 p (Finset.mem_univ p)
    have hle_v : ε ≤ δv_p p := hε.2.2 p (Finset.mem_univ p)
    have hψ1 : swarmV5FinalM3FillDiffeoOnD2 dg.ψ dg.ψ_fix_outer q.1.2 = q.1.2 := Subtype.ext <| by
      rw [hq]
      exact (dg.US_end_fix_ev l p (e p).1.2
        ((hed p).2.trans_le (hδp.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))))).2.2.1
    have hψ2 : swarmV5FinalM3FillDiffeoOnD2 dg.ψ dg.ψ_fix_outer (e (invU0 l k b p)).1.2 =
        (e (invU0 l k b p)).1.2 := Subtype.ext <|
      (dg.US_end_fix_ev l (invU0 l k b p) (e (invU0 l k b p)).1.2
        ((hed (invU0 l k b p)).2.trans_le
          (hδp.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))))).2.2.1
    exact hup_spec p v u_g fl f g x₁ x₂ q.1.2 (e (invU0 l k b p)).1.2 w₁ w₂ hf₁ hf₂
      (hv.trans_le hle_v) (hug.trans_le hle_pt)
      (by rw [hw1, hq]; exact (hed p).1.trans_le hle_pt)
      (by rw [hw2]; exact (hed (invU0 l k b p)).1.trans_le hle_pt)
      (by rw [hq]; exact (hed p).2.trans_le hle_pt)
      ((hed (invU0 l k b p)).2.trans_le hle_pt)
      hψ1 hψ2 hfe hge

private lemma swarmV5FinalM3Fill_pair_SS_tol
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {pSep₁ pSep₂ : ℝ} (hp1 : 0 < pSep₁) (hp2 : 0 < pSep₂)
    (l₁ l₂ : fb.B.S3.S.κ)
    (hsep1 : ∀ p : SwarmV5FinalM3SS0 m2 l₁ l₂, pSep₁ ≤ dist p.1.1 symHitPole)
    (hsep2 : ∀ p : SwarmV5FinalM3SS0 m2 l₁ l₂, pSep₂ ≤ dist p.1.2 symHitPole) :
    ∃ (ε δp : ℝ), 0 < ε ∧ 0 < δp ∧
      ∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε → ‖v₂.1‖ < ε →
        SwarmV5FinalM3FillSSPairProp m2 pSep₁ pSep₂ δp δp l₁ l₂ v₁ v₂ := by
  classical
  obtain ⟨inv0, hinv0, hne0, hflip0, hfill0⟩ := m2.sym_pair_fill_sym l₁ l₂
  let _ : Fintype (SwarmV5FinalM3SS0 m2 l₁ l₂) := (swarmV5FinalM3Fill_SS0_finite m2 l₁ l₂).fintype
  have hup_p : ∀ p : SwarmV5FinalM3SS0 m2 l₁ l₂,
      ∃ (δpt δv : ℝ), 0 < δpt ∧ 0 < δv ∧
        ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
          (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
          ‖v₁.1‖ < δv → ‖v₂.1‖ < δv →
          dist u_g1 symHitPole < δpt → dist u_g2 symHitPole < δpt →
          dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₁)) p.1.1 < δpt →
          dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₂)) (inv0 p).1.1 < δpt →
          dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₁)) p.1.2 < δpt →
          dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₂)) (inv0 p).1.2 < δpt →
          (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            (m2.sym l₁).sphere.parallelPushoff v₁
              (swarmW12SphereFlipHomeo u_g1 flip₁
                (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
            (m2.sym l₂).sphere.parallelPushoff v₂
              (swarmW12SphereFlipHomeo u_g2 flip₂
                (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
          ∃ D₁ : C(ClosedD2, M),
            (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
            Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D₁) := fun p => by
    obtain ⟨γ₁, γ₂, D₀, h10, h11, h20, h21, h1n, h2n, hDbdy, hDav, hDsm⟩ := hfill0 p
    exact swarmV5FinalM3_upgrade_sym_sym_fill η_fill P.continuous_r
      (swarmV5FinalM3Fill_isClosed_bodyObs fb) (m2.sym l₁).sphere (m2.sym l₂).sphere
      (m2.sym_small_fineFill l₁) (m2.sym_small_fineFill l₂)
      (m2.sym_avoid_bodyObs l₁) (m2.sym_avoid_bodyObs l₂)
      p.1.1 (inv0 p).1.1 p.1.2 (inv0 p).1.2 p.2.2 (inv0 p).2.2
      γ₁ γ₂ h10 h11 h20 h21 h1n h2n D₀ hDbdy hDav hDsm
  choose δpt_p δv_p hδpt_p hδv_p hup_spec using hup_p
  let δ0 : ℝ := min (pSep₁ / 4) (pSep₂ / 4)
  have hδ0 : 0 < δ0 := lt_min (by linarith) (by linarith)
  let δp : ℝ := Finset.univ.fold min δ0 δpt_p
  have hδp := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ δ0 δpt_p hδ0 fun p _ => hδpt_p p
  have hstab_ex : ∃ ε_st : ℝ, 0 < ε_st ∧
      ∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε_st → ‖v₂.1‖ < ε_st →
        ∃ e : SwarmV5FinalM3SS0 m2 l₁ l₂ ≃ SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
          (∀ p, dist (e p).1.1 p.1.1 < δp ∧ dist (e p).1.2 p.1.2 < δp) ∧
          (∀ p, manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1)
              (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    by_cases hll : l₁ = l₂
    · subst hll
      obtain ⟨_, ε_st, hεst_pos, _, hne_v, heq_v⟩ :=
        swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l₁).sphere
          (fun u₁ u₂ hne => swarmV5FinalM3Fill_sym_sym_local_sign_ne m2 l₁ l₁ u₁ u₂
            (fun h => hne (congrArg Prod.snd h))) hδp.1
      let eq0 : SwarmV5FinalM3SS0 m2 l₁ l₁ ≃
          {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l₁).sphere.core p.1 = (m2.sym l₁).sphere.core p.2} :=
        Equiv.subtypeEquivRight fun p => ⟨fun h => ⟨fun he => h.1 (by rw [he]), h.2⟩,
          fun h => ⟨fun he => h.1 (congrArg Prod.snd he), h.2⟩⟩
      refine ⟨ε_st, hεst_pos, fun v₁ v₂ hv₁ hv₂ => ?_⟩
      by_cases hvv : v₁ = v₂
      · subst hvv
        obtain ⟨e, hd, hs⟩ := heq_v v₁ hv₁
        let eqv : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
              (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₁).sphere.parallelPushoff v₁ q.2} ≃
            SwarmV5FinalM3SSv m2 l₁ l₁ v₁ v₁ :=
          Equiv.subtypeEquivRight fun q => ⟨fun h => ⟨fun he => h.1 (congrArg (fun t => t.2.2) he), h.2⟩,
            fun h => ⟨fun he => h.1 (by rw [he]), h.2⟩⟩
        exact ⟨(eq0.trans e).trans eqv, fun p => hd (eq0 p), fun p => hs (eq0 p)⟩
      · obtain ⟨e, hd, hs⟩ := hne_v v₁ v₂ hv₁ hv₂ hvv
        let eqv : {q : SphereS2 × SphereS2 |
              (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₁).sphere.parallelPushoff v₂ q.2} ≃
            SwarmV5FinalM3SSv m2 l₁ l₁ v₁ v₂ :=
          Equiv.subtypeEquivRight fun q => ⟨fun h => ⟨fun he => hvv (congrArg (fun t => t.2.1) he), h⟩,
            fun h => h.2⟩
        exact ⟨(eq0.trans e).trans eqv, fun p => hd (eq0 p), fun p => hs (eq0 p)⟩
    · obtain ⟨_, ε_st, hεst_pos, _, hspec⟩ :=
        swarmW10_twoSphere_constPushoff_stability_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
          (fun u₁ u₂ => swarmV5FinalM3Fill_sym_sym_local_sign_ne m2 l₁ l₂ u₁ u₂
            (fun h => hll (congrArg Prod.fst h))) hδp.1
      let eq0 : SwarmV5FinalM3SS0 m2 l₁ l₂ ≃
          {p : SphereS2 × SphereS2 | (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2} :=
        Equiv.subtypeEquivRight fun p => ⟨fun h => h.2, fun h => ⟨fun he => hll (congrArg Prod.fst he), h⟩⟩
      refine ⟨ε_st, hεst_pos, fun v₁ v₂ hv₁ hv₂ => ?_⟩
      obtain ⟨e, hd, hs⟩ := hspec v₁ v₂ hv₁ hv₂
      let eqv : {q : SphereS2 × SphereS2 |
            (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2} ≃
          SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂ :=
        Equiv.subtypeEquivRight fun q => ⟨fun h => ⟨fun he => hll (congrArg Prod.fst he), h⟩, fun h => h.2⟩
      exact ⟨(eq0.trans e).trans eqv, fun p => hd (eq0 p), fun p => hs (eq0 p)⟩
  obtain ⟨ε_st, hεst_pos, hstab⟩ := hstab_ex
  let ε : ℝ := Finset.univ.fold min ε_st δv_p
  have hε := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ ε_st δv_p hεst_pos fun p _ => hδv_p p
  refine ⟨ε, δp, hε.1, hδp.1, fun v₁ v₂ hv₁ hv₂ => ?_⟩
  obtain ⟨e, hed, hes⟩ := hstab v₁ v₂ (hv₁.trans_le hε.2.1) (hv₂.trans_le hε.2.1)
  have htr := swarmV5FinalM3Fill_transport_involution e
    (fun p => manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1) (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
      (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (fun q => manifoldTransverseSign4D P.orient
      (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D q.1.1 u, v₁.1))
      (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D q.1.2 u, v₂.1))
      (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
    (Or.inl rfl)
    (fun p => swarmV5FinalM3Fill_sym_sym_local_sign_ne m2 l₁ l₂ p.1.1 p.1.2 p.2.1 p.2.2)
    (fun p => by simp [hes p])
    inv0 hinv0 hne0 hflip0
  refine ⟨fun q => e (inv0 (e.symm q)), htr.1, htr.2.1, ?_, htr.2.2, ?_, ?_⟩
  · intro q; set p := e.symm q; have hq : q = e p := (e.apply_symm_apply q).symm
    rw [hq, hes p]; exact swarmV5FinalM3Fill_sym_sym_local_sign_ne m2 l₁ l₂ p.1.1 p.1.2 p.2.1 p.2.2
  · intro q u_g1 u_g2 hu1 hu2; set p := e.symm q; have hq : q = e p := (e.apply_symm_apply q).symm
    rw [hq]
    have hd1 : dist (e p).1.1 p.1.1 < pSep₁ / 4 := (hed p).1.trans_le (hδp.2.1.trans (min_le_left _ _))
    have hd2 : dist (e p).1.2 p.1.2 < pSep₂ / 4 := (hed p).2.trans_le (hδp.2.1.trans (min_le_right _ _))
    have hug1 : dist u_g1 symHitPole < pSep₁ / 4 := hu1.trans_le (hδp.2.1.trans (min_le_left _ _))
    have hug2 : dist u_g2 symHitPole < pSep₂ / 4 := hu2.trans_le (hδp.2.1.trans (min_le_right _ _))
    have ht1a := dist_triangle p.1.1 (e p).1.1 symHitPole
    rw [dist_comm p.1.1 (e p).1.1] at ht1a
    have ht1b := dist_triangle (e p).1.1 u_g1 symHitPole
    have ht2a := dist_triangle p.1.2 (e p).1.2 symHitPole
    rw [dist_comm p.1.2 (e p).1.2] at ht2a
    have ht2b := dist_triangle (e p).1.2 u_g2 symHitPole
    exact ⟨by linarith [hsep1 p], by linarith [hsep2 p]⟩
  · intro q u_g1 u_g2 fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂ hu1 hu2 hw1 hw2 hz1 hz2 hfe hge
    set p := e.symm q; have hq : q = e p := (e.apply_symm_apply q).symm
    have hle_pt : δp ≤ δpt_p p := hδp.2.2 p (Finset.mem_univ p)
    have hle_v : ε ≤ δv_p p := hε.2.2 p (Finset.mem_univ p)
    exact hup_spec p v₁ v₂ u_g1 u_g2 fl₁ fl₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      (hv₁.trans_le hle_v) (hv₂.trans_le hle_v) (hu1.trans_le hle_pt) (hu2.trans_le hle_pt)
      (by rw [hw1, hq]; exact (hed p).1.trans_le hle_pt)
      (by rw [hw2]; exact (hed (inv0 p)).1.trans_le hle_pt)
      (by rw [hz1, hq]; exact (hed p).2.trans_le hle_pt)
      (by rw [hz2]; exact (hed (inv0 p)).2.trans_le hle_pt)
      hfe hge

/-- **UNCONDITIONAL Master Existence Theorem (`swarmV5FinalM3Fill_exists_spec_A1`)**:
Builds `SwarmV5FinalM3FillSpec_A1 fb pre m2` directly from frozen `SwarmV5FinalM2_A1` with
**ZERO** extra hypotheses! -/
theorem swarmV5FinalM3Fill_exists_spec_A1
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    Nonempty (SwarmV5FinalM3FillSpec_A1 fb pre m2) := by
  classical
  choose invU0 hinv_U hne_U hflip_U hfill_U using m2.sym_pair_fill_U
  let finU (l : fb.B.S3.S.κ) : Finset (fb.B.S3.S.κ × Bool) :=
    (swarmV5FinalM3Fill_nearU_finite m2 l).toFinset
  let finS (l : fb.B.S3.S.κ) : Finset fb.B.S3.S.κ :=
    (swarmV5FinalM3Fill_nearS_finite m2 l).toFinset
  let pSepU (l k : fb.B.S3.S.κ) (b : Bool) : ℝ :=
    letI := (swarmV5FinalM3Fill_SU0_finite m2 l k b).fintype
    Finset.univ.fold min 1 fun p : SwarmV5FinalM3SU0 m2 l k b => dist p.1.1 symHitPole
  let pSepS (l l' : fb.B.S3.S.κ) : ℝ :=
    letI := (swarmV5FinalM3Fill_SS0_finite m2 l l').fintype
    Finset.univ.fold min 1 fun p : SwarmV5FinalM3SS0 m2 l l' => dist p.1.1 symHitPole
  let poleSep (l : fb.B.S3.S.κ) : ℝ :=
    (finS l).fold min ((finU l).fold min 1 fun kb => pSepU l kb.1 kb.2) (pSepS l)
  have hpSepU_pos : ∀ l k b, 0 < pSepU l k b := fun l k b =>
    (swarmV5FinalM3Fill_finset_fold_min_pos _ 1 _ zero_lt_one fun p _ =>
      dist_pos.mpr (swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 p.2).1).1
  have hpSepS_pos : ∀ l l', 0 < pSepS l l' := fun l l' =>
    (swarmV5FinalM3Fill_finset_fold_min_pos _ 1 _ zero_lt_one fun p _ =>
      dist_pos.mpr fun h =>
        swarmV5FinalM3_A1_sym_hit_pole_avoid_sym m2 (h ▸ p.2.1) (h ▸ p.2.2)).1
  have hpSep_pos : ∀ l, 0 < poleSep l := fun l =>
    (swarmV5FinalM3Fill_finset_fold_min_pos (finS l) _ _
      (swarmV5FinalM3Fill_finset_fold_min_pos (finU l) 1 _ zero_lt_one
        fun kb _ => hpSepU_pos l kb.1 kb.2).1
      fun l' _ => hpSepS_pos l l').1
  have hpSep_le_SU : ∀ l k b (p : SwarmV5FinalM3SU0 m2 l k b), poleSep l ≤ dist p.1.1 symHitPole := by
    intro l k b p
    have hkb : (k, b) ∈ finU l := (Set.Finite.mem_toFinset _).mpr
      ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
        ⟨p.1.2, p.2.symm⟩⟩
    have h1 := (swarmV5FinalM3Fill_finset_fold_min_pos (finS l) _ _
      (swarmV5FinalM3Fill_finset_fold_min_pos (finU l) 1 _ zero_lt_one
        fun kb _ => hpSepU_pos l kb.1 kb.2).1
      fun l' _ => hpSepS_pos l l').2.1
    have h2 := (swarmV5FinalM3Fill_finset_fold_min_pos (finU l) 1 _ zero_lt_one
      fun kb _ => hpSepU_pos l kb.1 kb.2).2.2 (k, b) hkb
    let _ : Fintype (SwarmV5FinalM3SU0 m2 l k b) := (swarmV5FinalM3Fill_SU0_finite m2 l k b).fintype
    have h3 := (swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ 1
      (fun q : SwarmV5FinalM3SU0 m2 l k b => dist q.1.1 symHitPole) zero_lt_one
      fun q _ => dist_pos.mpr (swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 q.2).1).2.2
      p (Finset.mem_univ p)
    exact (h1.trans h2).trans h3
  have hpSep_le_SS : ∀ l l' (p : SwarmV5FinalM3SS0 m2 l l'), poleSep l ≤ dist p.1.1 symHitPole := by
    intro l l' p
    have hl' : l' ∈ finS l := (Set.Finite.mem_toFinset _).mpr
      ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
        (m2.sym l').sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩⟩
    have h1 := (swarmV5FinalM3Fill_finset_fold_min_pos (finS l) _ _
      (swarmV5FinalM3Fill_finset_fold_min_pos (finU l) 1 _ zero_lt_one
        fun kb _ => hpSepU_pos l kb.1 kb.2).1
      fun m _ => hpSepS_pos l m).2.2 l' hl'
    let _ : Fintype (SwarmV5FinalM3SS0 m2 l l') := (swarmV5FinalM3Fill_SS0_finite m2 l l').fintype
    have h2 := (swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ 1
      (fun q : SwarmV5FinalM3SS0 m2 l l' => dist q.1.1 symHitPole) zero_lt_one
      fun q _ => dist_pos.mpr fun h =>
        swarmV5FinalM3_A1_sym_hit_pole_avoid_sym m2 (h ▸ q.2.1) (h ▸ q.2.2)).2.2
      p (Finset.mem_univ p)
    exact h1.trans h2
  let dodge : ∀ k b, SwarmV5FinalM3FillCapDodge_A1 fb pre m2 invU0 k b :=
    fun k b => Classical.choice (swarmV5FinalM3Fill_exists_cap_dodge_A1 fb pre m2 invU0 k b)
  choose ε_SU δp_SU hεSU_pos hδSU_pos hSU_spec using fun l k b =>
    swarmV5FinalM3Fill_pair_SU_tol fb pre m2 invU0 hinv_U hne_U hflip_U hfill_U dodge
      (hpSep_pos l) l k b (hpSep_le_SU l k b)
  choose ε_SS δp_SS hεSS_pos hδSS_pos hSS_spec using fun l₁ l₂ =>
    swarmV5FinalM3Fill_pair_SS_tol fb pre m2 (hpSep_pos l₁) (hpSep_pos l₂) l₁ l₂
      (hpSep_le_SS l₁ l₂) (fun p => hpSep_le_SS l₂ l₁ ⟨(p.1.2, p.1.1), p.2.1.symm, p.2.2.symm⟩)
  let ε_tol (l : fb.B.S3.S.κ) : ℝ :=
    (finS l).fold min ((finU l).fold min (1 / 4) fun kb => ε_SU l kb.1 kb.2)
      fun l' => min (ε_SS l l') (ε_SS l' l)
  let δ_pole (l : fb.B.S3.S.κ) : ℝ :=
    (finS l).fold min ((finU l).fold min (poleSep l / 4) fun kb => δp_SU l kb.1 kb.2)
      fun l' => min (δp_SS l l') (δp_SS l' l)
  have hε1 : ∀ l, _ := fun l => swarmV5FinalM3Fill_finset_fold_min_pos (finU l) (1 / 4)
    (fun kb => ε_SU l kb.1 kb.2) (by norm_num) fun kb _ => hεSU_pos l kb.1 kb.2
  have hε2 : ∀ l, _ := fun l => swarmV5FinalM3Fill_finset_fold_min_pos (finS l) _
    (fun l' => min (ε_SS l l') (ε_SS l' l)) (hε1 l).1
    fun l' _ => lt_min (hεSS_pos l l') (hεSS_pos l' l)
  have hδ1 : ∀ l, _ := fun l => swarmV5FinalM3Fill_finset_fold_min_pos (finU l) (poleSep l / 4)
    (fun kb => δp_SU l kb.1 kb.2) (by linarith [hpSep_pos l]) fun kb _ => hδSU_pos l kb.1 kb.2
  have hδ2 : ∀ l, _ := fun l => swarmV5FinalM3Fill_finset_fold_min_pos (finS l) _
    (fun l' => min (δp_SS l l') (δp_SS l' l)) (hδ1 l).1
    fun l' _ => lt_min (hδSS_pos l l') (hδSS_pos l' l)
  refine ⟨{
    poleSep := poleSep, ε_tol := ε_tol, δ_pole := δ_pole, ρ_loc_max := fun l => poleSep l / 8,
    poleSep_pos := hpSep_pos,
    ε_tol_pos := fun l => (hε2 l).1,
    ε_tol_le_q := fun l => (hε2 l).2.1.trans (hε1 l).2.1,
    δ_pole_pos := fun l => (hδ2 l).1,
    δ_pole_le_sep := fun l => (hδ2 l).2.1.trans (hδ1 l).2.1,
    ρ_loc_eq := fun _ => rfl,
    ψ := fun k b => (dodge k b).ψ,
    ψ_cd := fun k b => (dodge k b).ψ_cd,
    ψ_fix_outer := fun k b => (dodge k b).ψ_fix_outer,
    ρ_cap_max := fun k b => (dodge k b).ρ_cap_max,
    ρ_cap_max_pos := fun k b => (dodge k b).ρ_cap_max_pos,
    UU_fix_ev := fun k b => (dodge k b).UU_fix_ev,
    su_pair_fill := fun l k b v hv => by
      by_cases hmem : (k, b) ∈ finU l
      · exact swarmV5FinalM3Fill_SUPairProp_mono_dp
          ((hδ2 l).2.1.trans ((hδ1 l).2.2 (k, b) hmem))
          (hSU_spec l k b v (hv.trans_le ((hε2 l).2.1.trans ((hε1 l).2.2 (k, b) hmem))))
      · have hemp : ∀ q : SwarmV5FinalM3SUv m2 l k b v, False := fun q =>
          hmem ((Set.Finite.mem_toFinset _).mpr ⟨_, ⟨(q.1.1, v), rfl⟩, ⟨q.1.2, q.2.symm⟩⟩)
        exact ⟨fun q => (hemp q).elim, fun q => (hemp q).elim, fun q => (hemp q).elim,
          fun q => (hemp q).elim, fun q => (hemp q).elim, fun q => (hemp q).elim,
          fun q => (hemp q).elim, fun q => (hemp q).elim, fun q => (hemp q).elim⟩,
    ss_pair_fill := fun l₁ l₂ v₁ v₂ hv₁ hv₂ => by
      by_cases hmem : l₂ ∈ finS l₁
      · have hmem' : l₁ ∈ finS l₂ := by
          obtain ⟨z, hz1, hz2⟩ := (Set.Finite.mem_toFinset _).mp hmem
          exact (Set.Finite.mem_toFinset _).mpr ⟨z, hz2, hz1⟩
        exact swarmV5FinalM3Fill_SSPairProp_mono_dp
          (((hδ2 l₁).2.2 l₂ hmem).trans (min_le_left _ _))
          (((hδ2 l₂).2.2 l₁ hmem').trans (min_le_right _ _))
          (hSS_spec l₁ l₂ v₁ v₂
            (hv₁.trans_le (((hε2 l₁).2.2 l₂ hmem).trans (min_le_left _ _)))
            (hv₂.trans_le (((hε2 l₂).2.2 l₁ hmem').trans (min_le_right _ _))))
      · have hemp : ∀ q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂, False := fun q =>
          hmem ((Set.Finite.mem_toFinset _).mpr ⟨_, ⟨(q.1.1, v₁), rfl⟩, ⟨(q.1.2, v₂), q.2.2.symm⟩⟩)
        exact ⟨fun q => (hemp q).elim, fun q => (hemp q).elim, fun q => (hemp q).elim,
          fun q => (hemp q).elim, fun q => (hemp q).elim, fun q => (hemp q).elim,
          fun q => (hemp q).elim⟩ }⟩

end ParallelCopySpecA1

#print axioms swarmV5FinalM3Fill_exists_spec_A1

end Poincare4DModern.Core
