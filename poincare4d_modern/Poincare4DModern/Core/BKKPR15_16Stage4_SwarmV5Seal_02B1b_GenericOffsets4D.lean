import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_01C_Sard4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_02A2_WGG4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_02B1a_RawMeridians4D

/-!
# Swarm V5 Seal — Module 02B1b: Generic Dual-Sphere Push-Off Offsets (`SwarmV5GenericOffsets`)

Given `B : SwarmW14FineStage3Bundle η_fill P A`, `WGG : SwarmV5WGGData B`, and
`raw : SwarmV5RawMerData B`, constructs pairwise-distinct generic normal offsets
`off : (B.S3.S.κ × Bool × Bool) → ClosedD2` and framed push-off spheres `g_push` achieving:
- C¹ stability & `swarmW12_upgrade_core_filling_via_reparam` margins against `B.S3.pkg.bodyObstacle_v4`;
- Complete avoidance of `WGG.W` by all `g_push` double points (self and distinct);
- Zero `g_push–g_push'–g_push''` triple points via `A.no_triple` + `sphere_framing_uniform_local_inj`;
- Global transversality `g_push a ⋔ WGG.W l` and avoidance of all `WGG–WGG` double points via
  `swarmV5_exists_generic_sphere_pushoff` (`01C`).
-/

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Filter Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section GenericOffsets

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Shared Clause-6 core-filling upgrade property at tolerances `(δ_pt, ε_d)`. -/
abbrev SwarmV5CoreFillUpgradeProp
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A)
    (δ_pt ε_d : ι → ℝ) (i j : ι) (p₁ p₂ q₁ q₂ : SphereS2) : Prop :=
  ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (ψ₁ ψ₂ : SphereS2 ≃ₜ SphereS2)
    (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
    (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
    ‖v₁.1‖ < ε_d i → ‖v₂.1‖ < ε_d j →
    dist u_g1 (B.B0.B11.CF.u₀ i) < δ_pt i → dist u_g2 (B.B0.B11.CF.u₀ j) < δ_pt j →
    ψ₁ u_g1 = u_g1 → ψ₂ u_g2 = u_g2 →
    dist (ψ₁ (swarmW10StereoAtInv u_g1 w₁)) p₁ < δ_pt i →
    dist (ψ₁ (swarmW10StereoAtInv u_g1 w₂)) p₂ < δ_pt i →
    dist (ψ₂ (swarmW10StereoAtInv u_g2 z₁)) q₁ < δ_pt j →
    dist (ψ₂ (swarmW10StereoAtInv u_g2 z₂)) q₂ < δ_pt j →
    (∀ y : SphereS2, y ≠ u_g1 → (A.G i).parallelPushoff v₁ y ∉ B.S3.pkg.bodyObstacle_v4) →
    (∀ y : SphereS2, y ≠ u_g2 → (A.G j).parallelPushoff v₂ y ∉ B.S3.pkg.bodyObstacle_v4) →
    (∀ t : Set.Icc (0 : ℝ) 1,
      f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
        (A.G i).parallelPushoff v₁ (ψ₁ (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
    (∀ t : Set.Icc (0 : ℝ) 1,
      g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
        (A.G j).parallelPushoff v₂ (ψ₂ (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
    ∃ D₁ : C(ClosedD2, M),
      (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
      Disjoint (Set.range D₁) B.S3.pkg.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D₁)

/-- **Packaged Generic Dual-Sphere Push-Offs (`SwarmV5GenericOffsets`)** for all `(k, sideB, isSym)`. -/
structure SwarmV5GenericOffsets
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (WGG : SwarmV5WGGData B) where
  raw : SwarmV5RawMerData B
  δ_pole : ι → ℝ
  δ_pt : ι → ℝ
  ε_d : ι → ℝ
  hδpole_pos : ∀ i, 0 < δ_pole i
  hδpt_pos : ∀ i, 0 < δ_pt i
  hεd_pos : ∀ i, 0 < ε_d i
  hεd_14 : ∀ i, ε_d i ≤ 1 / 4
  hδpt_le_p2 : ∀ i, δ_pt i ≤ δ_pole i / 2
  hεd_avoid : ∀ i (y : SphereS2) (w : ClosedD2), ‖w.1‖ ≤ ε_d i →
    (A.G i).framing (y, w) ∉
      (⋃ l : B.S3.S.κ, Set.range (B.S3.S.outerCollar l).collarMap) ∪
      (⋃ l : B.S3.S.κ, (B.slipChart l).chart.imgBall) ∪
      (⋃ l : {l : ι // l ≠ i}, Set.range (B.S3.S.F' l.1).core) ∪
      (⋃ l : B.S3.S.κ, (WGG.W l).framing '' {q : StandardHandle | (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖})
  off : B.S3.S.κ × Bool × Bool → ClosedD2
  hoff_ne0 : ∀ a, (off a).1 ≠ 0
  hoff_lt_half : ∀ a, ‖(off a).1‖ < ε_d (swarmV5TargetDisc B a) / 2
  hoff_inj : Function.Injective off
  g_push : B.S3.S.κ × Bool × Bool → CInfFramedSphere M K
  hgpush_core : ∀ a y, (g_push a).core y = (A.G (swarmV5TargetDisc B a)).parallelPushoff (off a) y
  hgpush_rng : ∀ a, Set.range (g_push a).framing ⊆ Set.range (A.G (swarmV5TargetDisc B a)).framing
  hgpush_sub_ε : ∀ a (y : SphereS2) (w : ClosedD2),
    ∃ w' : ClosedD2, ‖w'.1‖ < ε_d (swarmV5TargetDisc B a) ∧
      (g_push a).framing (y, w) = (A.G (swarmV5TargetDisc B a)).framing (y, w')
  hgpush_bij : ∀ a (y : SphereS2) (w : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((g_push a).framing (y, w)) ∘ sphereLocalFramedMap4D (g_push a) y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1)))
  x_end : B.S3.S.κ × Bool × Bool → ClosedD2
  u_g : B.S3.S.κ × Bool × Bool → SphereS2
  hxend_hit : ∀ a, (B.S3.S.F' (swarmV5TargetDisc B a)).core (x_end a) = (g_push a).core (u_g a)
  hxend_dx : ∀ a, dist (x_end a) (B.B0.B11.CF.x₀ (swarmV5TargetDisc B a)) < δ_pt (swarmV5TargetDisc B a)
  hxend_du : ∀ a, dist (u_g a) (B.B0.B11.CF.u₀ (swarmV5TargetDisc B a)) < δ_pt (swarmV5TargetDisc B a)
  hxend_open : ∀ a, (x_end a).1 ∈ OpenD2
  hxend_notDP : ∀ a, (x_end a).1 ∉ swarmW07SheetDP B.S3.S (swarmV5TargetDisc B a)
  hxend_notE : ∀ a (r_idx : Fin (raw.N_disc (swarmV5TargetDisc B a))), (x_end a).1 ∉ (raw.E_disc _ r_idx).disc
  hxend_notY : ∀ a₁ a₂, swarmV5TargetDisc B a₁ = swarmV5TargetDisc B a₂ → (x_end a₁).1 ≠ (raw.y_hit a₂).1
  hxend_tr : ∀ a, manifoldTransverseSign4D P.orient
    (discCoreMap4D (B.S3.S.F' (swarmV5TargetDisc B a)))
    (sphereLocalCoreMap4D (g_push a) (u_g a)) (x_end a).1 (sphereLocalCoord4D (u_g a)) ≠ 0
  hxend_uniq : ∀ a (x : ClosedD2) (u : SphereS2),
    (B.S3.S.F' (swarmV5TargetDisc B a)).core x = (g_push a).core u → x = x_end a ∧ u = u_g a
  hxend_pw : ∀ a₁ a₂, swarmV5TargetDisc B a₁ = swarmV5TargetDisc B a₂ → a₁ ≠ a₂ →
    (x_end a₁).1 ≠ (x_end a₂).1
  hgpush_W_transverse : ∀ a l (u : SphereS2) (x : ClosedD2),
    IsManifoldTransverseAt 4 (sphereLocalCoreMap4D (g_push a) u) (discCoreMap4D (WGG.W l))
      (sphereLocalCoord4D u) x.1
  hgpush_W_open : ∀ a l (u : SphereS2) (x : ClosedD2),
    (g_push a).core u = (WGG.W l).core x → ‖(x : Euc 2)‖ < 7 / 16
  hgpush_avoid_WW : ∀ a k l (u : SphereS2) (x y : ClosedD2),
    (k, x) ≠ (l, y) → (WGG.W k).core x = (WGG.W l).core y → (g_push a).core u ≠ (WGG.W k).core x
  hGG_dp_avoid_W : ∀ a₁ a₂ (u₁ u₂ : SphereS2) l (x : ClosedD2),
    (a₁, u₁) ≠ (a₂, u₂) → (g_push a₁).core u₁ = (g_push a₂).core u₂ →
    (g_push a₁).core u₁ ≠ (WGG.W l).core x
  hgpush_no_triple : ∀ a₁ a₂ a₃ (u₁ u₂ u₃ : SphereS2),
    (a₁, u₁) ≠ (a₂, u₂) → (a₁, u₁) ≠ (a₃, u₃) → (a₂, u₂) ≠ (a₃, u₃) →
    (g_push a₁).core u₁ = (g_push a₂).core u₂ → (g_push a₁).core u₁ ≠ (g_push a₃).core u₃
  hstab_ne : ∀ a₁ a₂, swarmV5TargetDisc B a₁ ≠ swarmV5TargetDisc B a₂ →
    let i := swarmV5TargetDisc B a₁
    let j := swarmV5TargetDisc B a₂
    ∃ e : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} ≃
        {q : SphereS2 × SphereS2 | (g_push a₁).core q.1 = (g_push a₂).core q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt j) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (g_push a₁) (e p).1.1) (sphereLocalCoreMap4D (g_push a₂) (e p).1.2)
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
          (sphereLocalCoreMap4D (A.G j) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  hstab_same_diff : ∀ a₁ a₂, swarmV5TargetDisc B a₁ = swarmV5TargetDisc B a₂ → a₁ ≠ a₂ →
    let i := swarmV5TargetDisc B a₁
    ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
        {q : SphereS2 × SphereS2 | (g_push a₁).core q.1 = (g_push a₂).core q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt i) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (g_push a₁) (e p).1.1) (sphereLocalCoreMap4D (g_push a₂) (e p).1.2)
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
          (sphereLocalCoreMap4D (A.G i) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  hstab_same_self : ∀ a,
    let i := swarmV5TargetDisc B a
    ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
        {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (g_push a).core q.1 = (g_push a).core q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt i) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (g_push a) (e p).1.1) (sphereLocalCoreMap4D (g_push a) (e p).1.2)
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
          (sphereLocalCoreMap4D (A.G i) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  hUp_ne : ∀ (i j : ι) (hij : i ≠ j)
      (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}),
      SwarmV5CoreFillUpgradeProp B δ_pt ε_d i j p.1.1 (B.B0.B11.CF.inv_ne i j hij p).1.1
        p.1.2 (B.B0.B11.CF.inv_ne i j hij p).1.2
  hUp_self : ∀ (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}),
      SwarmV5CoreFillUpgradeProp B δ_pt ε_d i i p.1.1 (B.B0.B11.CF.inv_self i p).1.1
        p.1.2 (B.B0.B11.CF.inv_self i p).1.2
  hPole_sep_ne : ∀ (i j : ι), i ≠ j →
      ∀ (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}),
      δ_pole i ≤ dist p.1.1 (B.B0.B11.CF.u₀ i) / 2 ∧ δ_pole j ≤ dist p.1.2 (B.B0.B11.CF.u₀ j) / 2
  hPole_sep_self : ∀ (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}),
      δ_pole i ≤ dist p.1.1 (B.B0.B11.CF.u₀ i) / 2 ∧ δ_pole i ≤ dist p.1.2 (B.B0.B11.CF.u₀ i) / 2

set_option maxHeartbeats 1600000 in
/-- **Unconditional Existence of Generic Dual-Sphere Push-Offs (`SwarmV5GenericOffsets`)**. -/
theorem swarmV5_exists_genericOffsets
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (WGG : SwarmV5WGGData B) :
    Nonempty (SwarmV5GenericOffsets B WGG) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  obtain ⟨raw⟩ := swarmV5_exists_rawMerData B
  have : Countable B.S3.S.κ := raw.hκ_cnt
  let S := B.S3.S
  let pkg := B.S3.pkg
  let CF := B.B0.B11.CF
  let Obs := pkg.bodyObstacle_v4
  -- Step 1: Closed global obstacles & dual-sphere clearances
  have hCol_cl : IsClosed (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) :=
    S.outerCollar_lf.isClosed_iUnion fun l => (isCompact_range (S.outerCollar l).isEmbedding.continuous).isClosed
  have hSlip_cl : IsClosed (⋃ l : S.κ, (B.slipChart l).chart.imgBall) :=
    B.hslip_lf.isClosed_iUnion fun l => (B.slipChart l).chart.isCompact_imgBall.isClosed
  have hW_cl : IsClosed (⋃ l : S.κ, Set.range (WGG.W l).core) :=
    (WGG.lf.subset fun l => (WGG.W l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (WGG.W l).core.continuous).isClosed
  have hBand_cl : IsClosed (⋃ l : S.κ, (WGG.W l).framing '' {q : StandardHandle | (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) :=
    (WGG.lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (WGG.W l).framing.continuous).isClosed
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
  have hG_disj_col : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l
    rw [B.hcol_eq l, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨q, hq⟩
    have hN : (A.G i).core u ∈ B.B0.col.N (B.hκ_eq ▸ l) := by
      rw [← hq, ← B.B0.col.collarExt_eq (B.hκ_eq ▸ l) q]
      exact interior_subset (B.B0.col.collarExt_sub_N _ ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
    exact Set.disjoint_left.mp (B.B0.col.N_avoid _) hN (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hG_disj_slip : ∀ i : ι, Disjoint (Set.range (A.G i).core) (⋃ l : S.κ, (B.slipChart l).chart.imgBall) := fun i =>
    Set.disjoint_iUnion_right.mpr fun l => (B.hslip_avoids_G l i).symm.mono_left (by rw [B.hG'_eq i])
  have hG_av_band : ∀ (i : ι) (u : SphereS2) (l : S.κ) (q : StandardHandle),
      (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → (A.G i).core u ≠ (WGG.W l).framing q := fun i u l q hq hEq => by
    rw [WGG.band_eq l q hq, B.hW_band_eq l q hq, B.B0.D₀_band_eq_collarExt _ q hq] at hEq
    have hmemN : (A.G i).core u ∈ B.B0.col.N (B.B0.hcol_D ▸ swarmV5ToF B l) := by
      rw [hEq]; exact interior_subset (B.B0.col.collarExt_sub_N _
        ⟨_, by
          refine ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith,
                  by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
                     linarith [norm_le_one_of_closedD2 q.1],
                  by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [norm_le_one_of_closedD2 q.2]⟩, rfl⟩)
    exact Set.disjoint_left.mp (B.B0.col.N_avoid _) hmemN (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hG_av_Obs : ∀ (i : ι) (y : SphereS2), y ≠ CF.u₀ i → (A.G i).core y ∉ Obs := fun i y hy hobs => by
    rcases hobs with (hSt | hCol) | hBP
    · rcases hSt with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨y, rfl⟩) hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨y, rfl⟩) hj
      · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs; rw [B.hF'_core_eq j] at hx
        by_cases hji : j = i
        · subst hji; exact hy (A.diag_unique j x (CF.x₀ j) y (CF.u₀ j) hx (CF.diag_eq j)).2
        · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨x, hx⟩ ⟨y, rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩ (mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hl⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      have hcor : (A.G i).core y ∈ (pkg.CC.chart l).chart.imgBall := pkg.body_and_puncture_subset_imgBall l hl
      have hslip : (A.G i).core y ∈ (B.slipChart l).chart.imgBall := by
        rw [B.hcorner_chart_eq l] at hcor; rw [B.hslip_chart_eq l]
        exact B.B0.corner_imgBall_sub_slip (swarmV5ToF B l) hcor
      exact Set.disjoint_left.mp (hG_disj_slip i) ⟨y, rfl⟩ (mem_iUnion.mpr ⟨l, hslip⟩)
  have hG_ne_tr : ∀ (i j : ι), i ≠ j → ∀ (y₁ y₂ : SphereS2), (A.G i).core y₁ = (A.G j).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G j) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i j hij y₁ y₂ hEq => by rcases (A.GG_ne_balanced i j hij).2.1 (y₁, y₂) hEq with h | h <;> simp [h]
  have hG_self_tr : ∀ (i : ι) (y₁ y₂ : SphereS2), y₁ ≠ y₂ → (A.G i).core y₁ = (A.G i).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G i) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i y₁ y₂ hne hEq => by rcases (A.GG_self_balanced i).2.1 (y₁, y₂) ⟨hne, hEq⟩ with h | h <;> simp [h]
  have hG_sm_fine : ∀ i : ι, HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (A.G i).framing) :=
    fun i => hasControlDiameter_mono_radius (swarmW12_casson_le_fine η_fill) (A.G_small i)
  -- Step 2: `CF` fine-filling upgrade margins, `H_G i` preimages, and `WGG`-avoidance radii
  have hUp_ne_raw := fun (i j : ι) (hij : i ≠ j)
      (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G j)
      (hG_sm_fine i) (hG_sm_fine j) (CF.u₀ i) (CF.u₀ j)
      p.1.1 (CF.inv_ne i j hij p).1.1 p.1.2 (CF.inv_ne i j hij p).1.2
      p.2 (CF.inv_ne i j hij p).2
      (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) p.2).1
      (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) (CF.inv_ne i j hij p).2).1
      (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) p.2).2
      (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) (CF.inv_ne i j hij p).2).2
      (hG_av_Obs i) (hG_av_Obs j)
      (CF.fill_ne i j hij p) (swarmV5_CF_fill_ne_bdy_eq_sphereSegLoop CF i j hij p)
      (B.hZfill_disj_bodyObs.mono_left (CF.fill_ne_sub_Z_fill i j hij p)) (CF.fill_ne_small i j hij p)
  choose δpt_ne δv_ne hδpt_ne_pos hδv_ne_pos hUp_ne_spec using hUp_ne_raw
  have hUp_self_raw := fun (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G i)
      (hG_sm_fine i) (hG_sm_fine i) (CF.u₀ i) (CF.u₀ i)
      p.1.1 (CF.inv_self i p).1.1 p.1.2 (CF.inv_self i p).1.2
      p.2.2 (CF.inv_self i p).2.2
      (CF.ne_u₀_of_G_inter i i _ _ (by simp [p.2.1]) p.2.2).1
      (CF.ne_u₀_of_G_inter i i _ _ (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).1
      (CF.ne_u₀_of_G_inter i i _ _ (by simp [p.2.1]) p.2.2).2
      (CF.ne_u₀_of_G_inter i i _ _ (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).2
      (hG_av_Obs i) (hG_av_Obs i)
      (CF.fill_self i p) (swarmV5_CF_fill_self_bdy_eq_sphereSegLoop CF i p)
      (B.hZfill_disj_bodyObs.mono_left (CF.fill_self_sub_Z_fill i p)) (CF.fill_self_small i p)
  choose δpt_self δv_self hδpt_self_pos hδv_self_pos hUp_self_spec using hUp_self_raw
  have hSne_fin : ∀ (i j : ι), i ≠ j → {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}.Finite :=
    fun i j hij => (swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij) zero_lt_one).1
  have hSself_fin : ∀ i : ι, {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}.Finite :=
    fun i => (swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) zero_lt_one).1
  let J_G : ι → Set ι := fun i =>
    {j : ι | j ≠ i ∧ (Set.range (A.G i).framing ∩ Set.range (A.G j).framing).Nonempty}
  have hJG_fin : ∀ i, (J_G i).Finite := fun i =>
    ((A.FG_lf.subset fun j => Set.subset_union_right).finite_nonempty_inter_compact
      (isCompact_range (A.G i).framing.continuous)).subset fun j hj => by
        change (Set.range (A.G j).framing ∩ Set.range (A.G i).framing).Nonempty
        rw [Set.inter_comm]; exact hj.2
  let H_G : ι → Set SphereS2 := fun i =>
    {u : SphereS2 | ∃ (j : ι) (v : SphereS2), (i, u) ≠ (j, v) ∧ (A.G i).core u = (A.G j).core v}
  have hHG_fin : ∀ i, (H_G i).Finite := fun i => by
    have hsub : H_G i ⊆
        (Prod.fst '' {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) ∪
        (⋃ j ∈ J_G i, Prod.fst '' {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) := by
      rintro u ⟨j, v, hne, hEq⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl ⟨(u, v), ⟨fun h => hne (Prod.ext rfl h), hEq⟩, rfl⟩
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨j, ⟨hji, (A.G i).core u,
          (A.G i).range_core_subset ⟨u, rfl⟩, (A.G j).range_core_subset ⟨v, hEq.symm⟩⟩, ⟨(u, v), hEq, rfl⟩⟩)
    exact (((hSself_fin i).image _).union ((hJG_fin i).biUnion fun j hj => (hSne_fin i j hj.1.symm).image _)).subset hsub
  have hHG_avW : ∀ (i : ι) (u : H_G i), ∃ ρ > 0, ∀ (u' : SphereS2) (v : ClosedD2),
      dist u' u.1 < ρ → ‖v.1‖ < ρ → (A.G i).parallelPushoff v u' ∉ (⋃ l : S.κ, Set.range (WGG.W l).core) := by
    intro i ⟨u, j, v, hne, hEq⟩
    have hnotW : (A.G i).framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ (⋃ l : S.κ, Set.range (WGG.W l).core) := by
      rintro h; obtain ⟨l, x, hx⟩ := mem_iUnion.mp h
      exact WGG.disj_GG l x ⟨i, j, u, v, hne, hx.symm, hEq.symm.trans hx.symm⟩
    have hopen : IsOpen ((A.G i).framing ⁻¹' (⋃ l : S.κ, Set.range (WGG.W l).core)ᶜ) :=
      hW_cl.isOpen_compl.preimage (A.G i).framing.continuous
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hopen (u, ⟨0, mem_closedBall_self zero_le_one⟩) hnotW
    refine ⟨ρ, hρ, fun u' v' hu' hv' => hρ_sub (Metric.mem_ball.mpr (max_lt hu' (by
      simpa [Subtype.dist_eq, dist_zero_right] using hv')))⟩
  -- Step 3: Pairwise bounds & per-disc uniform tolerances `(δ_pole i, δ_pt i, ε_d i)`
  have hPair_ne_ex : ∀ (i j : ι) (hij : i ≠ j),
      ∃ (δ_pt δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2},
          δ_pt ≤ δpt_ne i j hij p ∧ δ_v ≤ δv_ne i j hij p ∧
          δ_p ≤ dist p.1.1 (CF.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (CF.u₀ j) / 2) := by
    intro i j hij
    let _ : Fintype {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} := (hSne_fin i j hij).fintype
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := swarmV5_finset_fold_min_pos 1
      (fun p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} =>
        min (dist p.1.1 (CF.u₀ i) / 2) (dist p.1.2 (CF.u₀ j) / 2)) zero_lt_one
      (fun p => lt_min (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) p.2).1))
        (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) p.2).2)))
    obtain ⟨δ_pt, hδpt_pos, _, hδpt_le⟩ := swarmV5_finset_fold_min_pos (δ_p / 2) (δpt_ne i j hij)
      (half_pos hδp_pos) (hδpt_ne_pos i j hij)
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := swarmV5_finset_fold_min_pos 1 (δv_ne i j hij) zero_lt_one (hδv_ne_pos i j hij)
    exact ⟨δ_pt, δ_v, δ_p, hδpt_pos, hδv_pos, hδp_pos,
      fun p => ⟨hδpt_le p, hδv_le p, (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _)⟩⟩
  choose δpt_ij δv_ij δp_ij hδpt_ij hδv_ij hδp_ij hbd_ij using hPair_ne_ex
  have hPair_self_ex : ∀ i : ι,
      ∃ (δ_pt δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2},
          δ_pt ≤ δpt_self i p ∧ δ_v ≤ δv_self i p ∧
          δ_p ≤ dist p.1.1 (CF.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (CF.u₀ i) / 2) := by
    intro i
    let _ : Fintype {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} := (hSself_fin i).fintype
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := swarmV5_finset_fold_min_pos 1
      (fun p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} =>
        min (dist p.1.1 (CF.u₀ i) / 2) (dist p.1.2 (CF.u₀ i) / 2)) zero_lt_one
      (fun p => lt_min (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i i _ _ (by simp [p.2.1]) p.2.2).1))
        (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i i _ _ (by simp [p.2.1]) p.2.2).2)))
    obtain ⟨δ_pt, hδpt_pos, _, hδpt_le⟩ := swarmV5_finset_fold_min_pos (δ_p / 2) (δpt_self i)
      (half_pos hδp_pos) (hδpt_self_pos i)
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := swarmV5_finset_fold_min_pos 1 (δv_self i) zero_lt_one (hδv_self_pos i)
    exact ⟨δ_pt, δ_v, δ_p, hδpt_pos, hδv_pos, hδp_pos,
      fun p => ⟨hδpt_le p, hδv_le p, (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _)⟩⟩
  choose δpt_ii δv_ii δp_ii hδpt_ii hδv_ii hδp_ii hbd_ii using hPair_self_ex
  have hDisc_tol : ∀ i : ι, ∃ (δ_pole δ_pt ε_d : ℝ),
      0 < δ_pole ∧ 0 < δ_pt ∧ 0 < ε_d ∧ ε_d ≤ 1 / 4 ∧
      δ_pole ≤ δp_ii i ∧ δ_pt ≤ δpt_ii i ∧ δ_pt ≤ δ_pole / 2 ∧ ε_d ≤ δv_ii i ∧
      (∀ (j : ι) (hj : j ∈ J_G i),
        δ_pole ≤ min (δp_ij i j hj.1.symm) (δp_ij j i hj.1) ∧
        δ_pt ≤ min (δpt_ij i j hj.1.symm) (δpt_ij j i hj.1) ∧
        ε_d ≤ min (δv_ij i j hj.1.symm) (δv_ij j i hj.1)) ∧
      (∀ (y : SphereS2) (w : ClosedD2), ‖w.1‖ ≤ ε_d →
        (A.G i).framing (y, w) ∉
          (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
          (⋃ l : S.κ, (B.slipChart l).chart.imgBall) ∪
          (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core) ∪
          (⋃ l : S.κ, (WGG.W l).framing '' {q : StandardHandle | (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ε_d →
        ∃ (x_v : ClosedD2) (u_v : SphereS2),
          (S.F' i).core x_v = (A.G i).parallelPushoff v u_v ∧
          dist x_v (CF.x₀ i) < δ_pt ∧ dist u_v (CF.u₀ i) < δ_pt ∧
          x_v.1 ∈ OpenD2 ∧ x_v.1 ∉ swarmW07SheetDP S i ∧
          (∀ r_idx : Fin (raw.N_disc i), x_v.1 ∉ (raw.E_disc i r_idx).disc) ∧
          (∀ a : S.κ × Bool × Bool, swarmV5TargetDisc B a = i → x_v.1 ≠ (raw.y_hit a).1) ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
            (fun u => (A.G i).extMap (sphereLocalParam4D u_v u, v.1))
            x_v.1 (sphereLocalCoord4D u_v) ≠ 0 ∧
          (∀ x u, (S.F' i).core x = (A.G i).parallelPushoff v u → x = x_v ∧ u = u_v)) ∧
      (∀ (u₁ u₂ : SphereS2) (v₁ v₂ : ClosedD2),
        dist u₁ u₂ < 2 * δ_pt → ‖v₁.1‖ < ε_d → ‖v₂.1‖ < ε_d →
        (A.G i).parallelPushoff v₁ u₁ = (A.G i).parallelPushoff v₂ u₂ → u₁ = u₂ ∧ v₁ = v₂) ∧
      (∀ u₁ u₂ : H_G i, u₁ ≠ u₂ → 2 * δ_pt < dist u₁.1 u₂.1) ∧
      (∀ (u : H_G i) (u' : SphereS2) (v : ClosedD2), dist u' u.1 < δ_pt → ‖v.1‖ < ε_d →
        (A.G i).parallelPushoff v u' ∉ (⋃ l : S.κ, Set.range (WGG.W l).core)) := by
    intro i
    let _ : Fintype (J_G i) := (hJG_fin i).fintype
    let _ : Fintype (H_G i) := (hHG_fin i).fintype
    let _ : Fintype {a : S.κ × Bool × Bool | swarmV5TargetDisc B a = i} := (raw.hFib_fin i).fintype
    obtain ⟨δ_inj, ε_inj, hδinj_pos, hεinj_pos, _, hinj_G⟩ := sphere_framing_uniform_local_inj (A.G i)
    obtain ⟨δ_pole, hδp_pos, hδp_ii, hδp_J⟩ := swarmV5_finset_fold_min_pos (δp_ii i)
      (fun j : J_G i => min (δp_ij i j.1 j.2.1.symm) (δp_ij j.1 i j.2.1))
      (hδp_ii i) (fun j => lt_min (hδp_ij i j.1 j.2.1.symm) (hδp_ij j.1 i j.2.1))
    let sepHG : H_G i × H_G i → ℝ := fun p => if p.1 = p.2 then 1 else dist p.1.1 p.2.1 / 3
    obtain ⟨δ_sep, hδsep_pos, _, hδsep_le⟩ := swarmV5_finset_fold_min_pos 1 sepHG zero_lt_one fun p => by
      dsimp only [sepHG]; split_ifs with h
      · exact zero_lt_one
      · exact div_pos (dist_pos.mpr fun hEq => h (Subtype.ext hEq)) (by norm_num)
    choose ρW hρW_pos hρW_av using hHG_avW i
    obtain ⟨ρ_W0, hρW0_pos, _, hρW0_le⟩ := swarmV5_finset_fold_min_pos 1 ρW zero_lt_one hρW_pos
    have hx0_open : (CF.x₀ i).1 ∈ OpenD2 := by
      by_contra hnot
      exact Set.disjoint_left.mp (A.G_disj_bdy i i)
        ((A.G i).range_core_subset ⟨CF.u₀ i, (CF.diag_eq i).symm⟩)
        (swarmW03_core_mem_boundary_of_not_open (A.F i) (CF.x₀ i) hnot)
    have hx0_notDP : (CF.x₀ i).1 ∉ swarmW07SheetDP S i := by
      rintro ⟨hx_cl, l, y, hne, hEq⟩
      rw [B.hF'_core_eq i, B.hF'_core_eq l] at hEq
      have hsub : (⟨(CF.x₀ i).1, hx_cl⟩ : ClosedD2) = CF.x₀ i := rfl; rw [hsub] at hEq
      exact A.no_triple (Sum.inl (i, CF.x₀ i)) (Sum.inl (l, y)) (Sum.inr (i, CF.u₀ i))
        (fun h => hne (Sum.inl_injective h).symm) (by intro h; cases h) (by intro h; cases h) hEq (CF.diag_eq i)
    have hx0_notE : ∀ r_idx : Fin (raw.N_disc i), (CF.x₀ i).1 ∉ (raw.E_disc i r_idx).disc := by
      intro r_idx hmem
      obtain ⟨k', side, hidx, hrect⟩ := raw.hE_rect i r_idx
      have hraw := B.B0.hδ_s_avoid_dual k' side; rw [hidx] at hraw; exact hraw (hrect hmem)
    have hx0_notY : ∀ a : S.κ × Bool × Bool, swarmV5TargetDisc B a = i → (CF.x₀ i).1 ≠ (raw.y_hit a).1 := fun a ha hEq => by
      have hm : (A.G i).core (CF.u₀ i) ∈ (B.slipChart a.1).chart.imgBall := by
        rw [← CF.diag_eq i, ← B.hF'_core_eq i, show CF.x₀ i = raw.y_hit a from Subtype.ext hEq, ← ha, ← raw.hy_eq a]
        exact swarmV5RawMerDisc_subset_slipImgBall B a ((swarmV5RawMerDisc B a).range_core_subset ⟨_, rfl⟩)
      exact Set.disjoint_left.mp (B.hslip_avoids_G a.1 i) hm (by rw [B.hG'_eq i]; exact ⟨CF.u₀ i, rfl⟩)
    let badX : Set (Euc 2) :=
      swarmW07SheetDP S i ∪ (⋃ r_idx : Fin (raw.N_disc i), (raw.E_disc i r_idx).disc) ∪
        ((fun a => (raw.y_hit a).1) '' {a : S.κ × Bool × Bool | swarmV5TargetDisc B a = i})
    have hbadX_cl : IsClosed badX :=
      ((swarmW07_F'_doublePoints_finite S i).isClosed.union
        (isClosed_iUnion_of_finite fun r_idx =>
          ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
            ((raw.E_disc i r_idx).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed)).union
        ((raw.hFib_fin i).image _).isClosed
    have hx0_safe : (CF.x₀ i).1 ∈ OpenD2 ∩ badXᶜ :=
      ⟨hx0_open, fun h => by
        rcases h with (h | h) | ⟨a, ha, hEq⟩
        · exact hx0_notDP h
        · obtain ⟨r_idx, hr⟩ := mem_iUnion.mp h; exact hx0_notE r_idx hr
        · exact hx0_notY a ha hEq.symm⟩
    obtain ⟨δ_x, hδx_pos, hδx_sub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hbadX_cl.isOpen_compl) _ hx0_safe
    let δpt_base : ℝ := min (min (min (δpt_ii i) (δ_pole / 2)) (min (δ_inj / 2) δ_x)) (min δ_sep ρ_W0)
    have hδpt_b : 0 < δpt_base :=
      lt_min (lt_min (lt_min (hδpt_ii i) (half_pos hδp_pos)) (lt_min (half_pos hδinj_pos) hδx_pos))
        (lt_min hδsep_pos hρW0_pos)
    obtain ⟨δ_pt, hδpt_pos, hδpt_base, hδpt_J⟩ := swarmV5_finset_fold_min_pos δpt_base
      (fun j : J_G i => min (δpt_ij i j.1 j.2.1.symm) (δpt_ij j.1 i j.2.1))
      hδpt_b (fun j => lt_min (hδpt_ij i j.1 j.2.1.symm) (hδpt_ij j.1 i j.2.1))
    obtain ⟨ε_u, hεu_pos, _, hεu_spec⟩ :=
      swarmW12_disc_sphere_constPushoff_unique_near P.orient (S.F' i) (A.G i) (A.G_bij i)
        (A.G_disj_bdy i i) (by rw [B.hF'_core_eq i]; exact CF.diag_eq i)
        (fun x u h => A.diag_unique i x (CF.x₀ i) u (CF.u₀ i) (B.hF'_core_eq i ▸ h) (CF.diag_eq i))
        (by rw [B.hF'_coreMap_eq i]; exact A.FG_transv i i (CF.x₀ i) (CF.u₀ i) (CF.diag_eq i)) hδpt_pos
    let Z_av : Set M :=
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
      (⋃ l : S.κ, (B.slipChart l).chart.imgBall) ∪
      (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core) ∪
      (⋃ l : S.κ, (WGG.W l).framing '' {q : StandardHandle | (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖})
    have hZav_cl : IsClosed Z_av :=
      ((hCol_cl.union hSlip_cl).union
        (((S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
          Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (S.F' l.1).core.continuous).isClosed)).union
        hBand_cl
    have hZav_disj : ∀ y : SphereS2, y ∈ (Set.univ : Set SphereS2) → (A.G i).core y ∉ Z_av := fun y _ h => by
      rcases h with ((h | h) | h) | h
      · exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩ h
      · exact Set.disjoint_left.mp (hG_disj_slip i) ⟨y, rfl⟩ h
      · obtain ⟨⟨l, hli⟩, x, hx⟩ := mem_iUnion.mp h
        exact Set.disjoint_left.mp (A.off_diag l i hli) ⟨x, B.hF'_core_eq l ▸ hx⟩ ⟨y, rfl⟩
      · obtain ⟨l, q, hq, hEq⟩ := mem_iUnion.mp h; exact hG_av_band i y l q hq hEq.symm
    obtain ⟨ε_cl, hεcl_pos, _, hεcl_spec⟩ :=
      swarmW10_sphere_exists_thin_avoid (A.G i) isCompact_univ hZav_cl hZav_disj
    let ε_base : ℝ := min (min (min (1 / 4) (min ε_u ε_inj)) (min ε_cl (δv_ii i))) ρ_W0
    have hεb_pos : 0 < ε_base :=
      lt_min (lt_min (lt_min (by norm_num) (lt_min hεu_pos hεinj_pos)) (lt_min hεcl_pos (hδv_ii i))) hρW0_pos
    obtain ⟨ε_d, hεd_pos, hεd_b, hεd_J⟩ := swarmV5_finset_fold_min_pos ε_base
      (fun j : J_G i => min (δv_ij i j.1 j.2.1.symm) (δv_ij j.1 i j.2.1))
      hεb_pos (fun j => lt_min (hδv_ij i j.1 j.2.1.symm) (hδv_ij j.1 i j.2.1))
    have hεd_1 : ε_d ≤ min (min (1 / 4) (min ε_u ε_inj)) (min ε_cl (δv_ii i)) := hεd_b.trans (min_le_left _ _)
    have hδpt_1 : δ_pt ≤ min (min (δpt_ii i) (δ_pole / 2)) (min (δ_inj / 2) δ_x) := hδpt_base.trans (min_le_left _ _)
    refine ⟨δ_pole, δ_pt, ε_d, hδp_pos, hδpt_pos, hεd_pos,
      hεd_1.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδp_ii,
      hδpt_1.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδpt_1.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hεd_1.trans ((min_le_right _ _).trans (min_le_right _ _)),
      fun j hj => ⟨hδp_J ⟨j, hj⟩, hδpt_J ⟨j, hj⟩, hεd_J ⟨j, hj⟩⟩,
      fun y w hw => hεcl_spec y trivial w (hw.trans (hεd_1.trans ((min_le_right _ _).trans (min_le_left _ _)))),
      fun v hv => ?_, fun u₁ u₂ v₁ v₂ hu hv₁ hv₂ hEq => ?_, fun u₁ u₂ hne => ?_, fun u u' v hu hv => ?_⟩
    · obtain ⟨x_v, u_v, hhit, hdx, hdu, htr, huniq⟩ :=
        hεu_spec v (lt_of_lt_of_le hv (hεd_1.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hxs : x_v.1 ∈ OpenD2 ∩ badXᶜ := hδx_sub (Metric.mem_ball.mpr <|
        lt_of_lt_of_le (show dist x_v.1 (CF.x₀ i).1 < δ_pt from hdx)
          (hδpt_1.trans ((min_le_right _ _).trans (min_le_right _ _))))
      exact ⟨x_v, u_v, hhit, hdx, hdu, hxs.1, fun h => hxs.2 (Or.inl (Or.inl h)),
        fun r_idx h => hxs.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))),
        fun a ha h => hxs.2 (Or.inr ⟨a, ha, h.symm⟩), htr, huniq⟩
    · by_contra hnot
      have hne : u₁ ≠ u₂ ∨ v₁.1 ≠ v₂.1 := by
        by_cases h1 : u₁ = u₂
        · right; intro h2; exact hnot ⟨h1, Subtype.ext h2⟩
        · exact Or.inl h1
      have hlt_inj : ‖u₁.1 - u₂.1‖ < δ_inj := by
        rw [← dist_eq_norm]; change dist u₁ u₂ < δ_inj
        linarith [hδpt_1.trans ((min_le_right _ _).trans (min_le_left _ _))]
      exact hinj_G u₁ u₂ v₁.1 v₂.1 hlt_inj
        (lt_of_lt_of_le hv₁ (hεd_1.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le hv₂ (hεd_1.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        hne (by rw [(A.G i).extMap_eq u₁ v₁, (A.G i).extMap_eq u₂ v₂]; exact hEq)
    · have hsep := (hδpt_base.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hδsep_le (u₁, u₂))
      simp only [sepHG, hne, ↓reduceIte] at hsep
      have hpos : 0 < dist u₁.1 u₂.1 := dist_pos.mpr fun h => hne (Subtype.ext h)
      linarith
    · exact hρW_av u u' v
        (lt_of_lt_of_le hu ((hδpt_base.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hρW0_le u)))
        (lt_of_lt_of_le hv ((hεd_b.trans (min_le_right _ _)).trans (hρW0_le u)))
  choose δ_pole δ_pt ε_d hδpole_pos hδpt_pos hεd_pos hεd_14
    hδp_le_ii hδpt_le_ii hδpt_le_p2 hεd_le_vii
    hJ_bounds hεd_avoid hεd_uniq hεd_loc_inj hHG_sep hHG_W_av using hDisc_tol
  -- Step 4: Pairwise C¹ stability at exact `min (δ_pt i) (δ_pt j)` and shrunk `ε_f i ≤ ε_d i`
  have hStab_ne_shrunk : ∀ (i j : ι) (hij : i ≠ j), ∃ ε > 0,
      ∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε → ‖v₂.1‖ < ε →
        ∃ e : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} ≃
            {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G j).parallelPushoff v₂ q.2},
          (∀ p, dist (e p).1.1 p.1.1 < min (δ_pt i) (δ_pt j) ∧ dist (e p).1.2 p.1.2 < min (δ_pt i) (δ_pt j)) ∧
          (∀ p,
            manifoldTransverseSign4D P.orient
              (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => (A.G j).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
              (sphereLocalCoreMap4D (A.G j) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro i j hij
    obtain ⟨_, ε, hε, _, hst⟩ :=
      swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij)
        (lt_min (hδpt_pos i) (hδpt_pos j))
    exact ⟨ε, hε, hst⟩
  choose εsh_ij hεsh_ij hstab_sh_ij using hStab_ne_shrunk
  have hStab_self_shrunk : ∀ i : ι, ∃ ε > 0,
      (∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε → ‖v₂.1‖ < ε → v₁ ≠ v₂ →
        ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
            {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G i).parallelPushoff v₂ q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt i) ∧
          (∀ p,
            manifoldTransverseSign4D P.orient
              (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
              (sphereLocalCoreMap4D (A.G i) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ε →
        ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
            {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (A.G i).parallelPushoff v q.1 = (A.G i).parallelPushoff v q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt i) ∧
          (∀ p,
            manifoldTransverseSign4D P.orient
              (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v.1))
              (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
              (sphereLocalCoreMap4D (A.G i) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := by
    intro i
    obtain ⟨_, ε, hε, _, h1, h2⟩ :=
      swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) (hδpt_pos i)
    exact ⟨ε, hε, h1, h2⟩
  choose εsh_ii hεsh_ii hstab_sh_ii_diff hstab_sh_ii_same using hStab_self_shrunk
  have hε_fin_ex : ∀ i : ι, ∃ ε > 0, ε ≤ ε_d i ∧ ε ≤ εsh_ii i ∧
      ∀ (j : ι) (hj : j ∈ J_G i), ε ≤ min (εsh_ij i j hj.1.symm) (εsh_ij j i hj.1) := fun i => by
    let _ : Fintype (J_G i) := (hJG_fin i).fintype
    obtain ⟨ε, hε, hle, hJ⟩ := swarmV5_finset_fold_min_pos (min (ε_d i) (εsh_ii i))
      (fun j : J_G i => min (εsh_ij i j.1 j.2.1.symm) (εsh_ij j.1 i j.2.1))
      (lt_min (hεd_pos i) (hεsh_ii i)) (fun j => lt_min (hεsh_ij i j.1 j.2.1.symm) (hεsh_ij j.1 i j.2.1))
    exact ⟨ε, hε, hle.trans (min_le_left _ _), hle.trans (min_le_right _ _), fun j hj => hJ ⟨j, hj⟩⟩
  choose ε_f hεf_pos hεf_le_d hεf_le_ii hεf_J using hε_fin_ex
  -- Step 5: Countable `Z_WW` + `ℕ`-induction choosing generic `off a` via `01C`!
  let Z_WW : Set M :=
    ⋃ (k : S.κ) (l : S.κ), {m : M | ∃ x y : ClosedD2, (k, x) ≠ (l, y) ∧ (WGG.W k).core x = m ∧ (WGG.W l).core y = m}
  have hZWW_cnt : Z_WW.Countable := by
    refine Set.countable_iUnion fun k => Set.countable_iUnion fun l => ?_
    by_cases hkl : k = l
    · subst hkl
      refine ((WGG.finite_dp k).image fun p => (WGG.W k).core p.1).countable.mono ?_
      rintro m ⟨x, y, hne, hx, hy⟩
      exact ⟨(x, y), ⟨fun h => hne (Prod.ext rfl h), hx.trans hy.symm⟩, hx⟩
    · have hfin := finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (subset_univ _)
        ((WGG.W k).contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (subset_univ _)
        ((WGG.W l).contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
        (fun x hx y hy => WGG.transverse k l ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hkl (congrArg Prod.fst h)))
      refine (hfin.image fun p => discCoreMap4D (WGG.W k) p.1).countable.mono ?_
      rintro m ⟨x, y, _, hx, hy⟩
      refine ⟨(x.1, y.1), ⟨x.2, y.2, ?_⟩, ?_⟩
      · change discCoreMap4D (WGG.W k) x.1 = discCoreMap4D (WGG.W l) y.1
        rw [discCoreMap4D_eq_core (WGG.W k) x, discCoreMap4D_eq_core (WGG.W l) y]; exact hx.trans hy.symm
      · dsimp only; rw [discCoreMap4D_eq_core (WGG.W k) x]; exact hx
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat (S.κ × Bool × Bool)
  let OffSpec (a : S.κ × Bool × Bool) (v : ClosedD2) : Prop :=
    v.1 ≠ 0 ∧ ‖v.1‖ < ε_f (swarmV5TargetDisc B a) / 2 ∧
    (∀ (l : S.κ) (u : SphereS2) (y : Euc 2), y ∈ OpenD2 →
      IsManifoldTransverseAt 4 (fun w => (A.G (swarmV5TargetDisc B a)).extMap (sphereLocalParam4D u w, v.1))
        (discCoreMap4D (WGG.W l)) (sphereLocalCoord4D u) y) ∧
    (∀ u : SphereS2, (A.G (swarmV5TargetDisc B a)).parallelPushoff v u ∉ Z_WW)
  have hStep_off : ∀ (a : S.κ × Bool × Bool) (B_off : Set (Euc 2)), B_off.Countable →
      ∃ v : ClosedD2, OffSpec a v ∧ v.1 ∉ B_off := fun a B_off hB_cnt => by
    let i := swarmV5TargetDisc B a
    obtain ⟨v, hv0, hvn, hvB, htr, hav⟩ := swarmV5_exists_generic_sphere_pushoff (A.G i) (A.G_bij i)
      (V := fun _ : S.κ => OpenD2) (g := fun l => discCoreMap4D (WGG.W l))
      (fun _ => Metric.isOpen_ball)
      (fun l => ((WGG.W l).contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
      hZWW_cnt hB_cnt (half_pos (hεf_pos i)) (by linarith [hεf_le_d i, hεd_14 i])
    exact ⟨v, ⟨hv0, hvn, htr, hav⟩, hvB⟩
  let OptOff (n : ℕ) : Type := ∀ a : S.κ × Bool × Bool, enum a = n → {v : ClosedD2 // OffSpec a v}
  let optVal (n : ℕ) (f : OptOff n) : Set (Euc 2) :=
    ⋃ (a : S.κ × Bool × Bool) (h : enum a = n), {(f a h).1.1}
  have hopt_cnt : ∀ n f, (optVal n f).Countable := fun n f =>
    Set.countable_iUnion fun a => Set.countable_iUnion fun _ => Set.countable_singleton _
  let pref : ∀ n : ℕ, {seq : ∀ m < n, OptOff m //
      ∀ m₁ m₂ (h₁ : m₁ < n) (h₂ : m₂ < n), m₁ < m₂ →
        ∀ (a₂ : S.κ × Bool × Bool) (ha₂ : enum a₂ = m₂),
          (seq m₂ h₂ a₂ ha₂).1.1 ∉ optVal m₁ (seq m₁ h₁)} :=
    Nat.rec ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ fun n ih =>
      let B_prev : Set (Euc 2) := ⋃ m : Fin n, optVal m.1 (ih.1 m.1 m.2)
      have hBp_cnt : B_prev.Countable := Set.countable_iUnion fun m => hopt_cnt m.1 _
      let fn : OptOff n := fun a _ =>
        let h := hStep_off a B_prev hBp_cnt
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      have hfn_not : ∀ a ha, (fn a ha).1.1 ∉ B_prev := fun a _ => (Classical.choose_spec (hStep_off a B_prev hBp_cnt)).2
      ⟨fun m hm => if hmn : m < n then ih.1 m hmn else (show m = n by omega) ▸ fn,
       fun m₁ m₂ h₁ h₂ h12 a₂ ha₂ => by
         have hm1 : m₁ < n := by omega
         by_cases hm2 : m₂ < n
         · simp only [hm1, hm2, ↓reduceDIte]; exact ih.2 m₁ m₂ hm1 hm2 h12 a₂ ha₂
         · obtain rfl : m₂ = n := by omega
           simp only [hm1, hm2, ↓reduceDIte]
           exact fun h => hfn_not a₂ ha₂ (mem_iUnion.mpr ⟨⟨m₁, hm1⟩, h⟩)⟩
  have hpref_agree : ∀ n₁ n₂ (h : n₁ ≤ n₂) m (hm₁ : m < n₁),
      (pref n₂).1 m (lt_of_lt_of_le hm₁ h) = (pref n₁).1 m hm₁ := by
    intro n₁ n₂ h; induction h with
    | refl => intro _ _; rfl
    | @step k hk ih =>
      intro m hm₁; have hmk : m < k := lt_of_lt_of_le hm₁ hk
      change (if h : m < k then (pref k).1 m h else _) = _; simp only [hmk, ↓reduceDIte]; exact ih m hm₁
  let off : S.κ × Bool × Bool → ClosedD2 := fun a => ((pref (enum a + 1)).1 (enum a) (Nat.lt_succ_self _) a rfl).1
  have hoff_spec : ∀ a, OffSpec a (off a) := fun a => ((pref (enum a + 1)).1 (enum a) (Nat.lt_succ_self _) a rfl).2
  have hoff_inj : Function.Injective off := fun a₁ a₂ hEq => by
    by_contra hne
    have hene : enum a₁ ≠ enum a₂ := fun h => hne (henum_inj h)
    rcases lt_or_gt_of_ne hene with hlt | hgt
    · have h1 := (pref (enum a₂ + 1)).2 (enum a₁) (enum a₂) (by omega) (Nat.lt_succ_self _) hlt a₂ rfl
      have hag := hpref_agree (enum a₁ + 1) (enum a₂ + 1) (by omega) (enum a₁) (Nat.lt_succ_self _)
      apply h1; refine mem_iUnion.mpr ⟨a₁, mem_iUnion.mpr ⟨rfl, ?_⟩⟩
      rw [hag]; exact congrArg Subtype.val hEq.symm
    · have h1 := (pref (enum a₁ + 1)).2 (enum a₂) (enum a₁) (by omega) (Nat.lt_succ_self _) hgt a₁ rfl
      have hag := hpref_agree (enum a₂ + 1) (enum a₁ + 1) (by omega) (enum a₂) (Nat.lt_succ_self _)
      apply h1; refine mem_iUnion.mpr ⟨a₂, mem_iUnion.mpr ⟨rfl, ?_⟩⟩
      rw [hag]; exact congrArg Subtype.val hEq
  -- Step 6: Assemble `g_push`, `x_end`, `u_g`, C¹ stability, and zero triple points
  have hρ_sum : ∀ a, ‖(off a).1‖ + ε_f (swarmV5TargetDisc B a) / 4 ≤ 1 := fun a => by
    linarith [(hoff_spec a).2.1, hεf_le_d (swarmV5TargetDisc B a), hεd_14 (swarmV5TargetDisc B a)]
  have hρ_sum_lt : ∀ a, ‖(off a).1‖ + ε_f (swarmV5TargetDisc B a) / 4 < ε_f (swarmV5TargetDisc B a) := fun a => by
    linarith [(hoff_spec a).2.1, hεf_pos (swarmV5TargetDisc B a)]
  let g_push : S.κ × Bool × Bool → CInfFramedSphere M K := fun a =>
    swarmW12ConstPushoffSphere (A.G (swarmV5TargetDisc B a)) (off a)
      (by linarith [hεf_pos (swarmV5TargetDisc B a)]) (hρ_sum a)
  have hgpush_core : ∀ a y, (g_push a).core y = (A.G (swarmV5TargetDisc B a)).parallelPushoff (off a) y :=
    fun a y => swarmW12ConstPushoffSphere_core _ _ _ _ y
  have hgpush_sub_ε : ∀ a (y : SphereS2) (w : ClosedD2),
      ∃ w' : ClosedD2, ‖w'.1‖ < ε_f (swarmV5TargetDisc B a) ∧
        (g_push a).framing (y, w) = (A.G (swarmV5TargetDisc B a)).framing (y, w') := fun a y w => by
    obtain ⟨w', hle, heq⟩ := swarmW12ConstPushoffSphere_framing_mem
      (A.G (swarmV5TargetDisc B a)) (off a)
      (by linarith [hεf_pos (swarmV5TargetDisc B a)]) (hρ_sum a) y w
    exact ⟨w', lt_of_le_of_lt hle (hρ_sum_lt a), heq⟩
  have hoff_lt_εf : ∀ a, ‖(off a).1‖ < ε_f (swarmV5TargetDisc B a) := fun a => by
    linarith [(hoff_spec a).2.1, hεf_pos (swarmV5TargetDisc B a)]
  choose x_end u_g hxend_hit hxend_dx hxend_du hxend_open hxend_notDP hxend_notE hxend_notY
    hxend_tr hxend_uniq using fun a =>
      hεd_uniq (swarmV5TargetDisc B a) (off a) (lt_of_lt_of_le (hoff_lt_εf a) (hεf_le_d _))
  have hstab_ne_all : ∀ a₁ a₂, swarmV5TargetDisc B a₁ ≠ swarmV5TargetDisc B a₂ →
      let i := swarmV5TargetDisc B a₁; let j := swarmV5TargetDisc B a₂
      ∃ e : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} ≃
          {q : SphereS2 × SphereS2 | (g_push a₁).core q.1 = (g_push a₂).core q.2},
        (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt j) ∧
        (∀ p,
          manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D (g_push a₁) (e p).1.1) (sphereLocalCoreMap4D (g_push a₂) (e p).1.2)
            (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
          manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
            (sphereLocalCoreMap4D (A.G j) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro a₁ a₂ hne; set i := swarmV5TargetDisc B a₁; set j := swarmV5TargetDisc B a₂
    by_cases hj : j ∈ J_G i
    · have h1 : ‖(off a₁).1‖ < εsh_ij i j hne := lt_of_lt_of_le (hoff_lt_εf a₁) ((hεf_J i j hj).trans (min_le_left _ _))
      have h2 : ‖(off a₂).1‖ < εsh_ij i j hne := by
        have hi : i ∈ J_G j := ⟨hne, by rw [Set.inter_comm]; exact hj.2⟩
        exact lt_of_lt_of_le (hoff_lt_εf a₂) ((hεf_J j i hi).trans (min_le_right _ _))
      obtain ⟨e, hdist, hsign⟩ := hstab_sh_ij i j hne (off a₁) (off a₂) h1 h2
      let eqQ : {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff (off a₁) q.1 = (A.G j).parallelPushoff (off a₂) q.2} ≃
          {q : SphereS2 × SphereS2 | (g_push a₁).core q.1 = (g_push a₂).core q.2} :=
        Equiv.subtypeEquivRight fun q => by simp [hgpush_core, i, j]
      refine ⟨e.trans eqQ, fun p => ⟨(hdist p).1.trans_le (min_le_left _ _), (hdist p).2.trans_le (min_le_right _ _)⟩,
        fun p => by
          have hs := hsign p
          simpa [eqQ, swarmW12ConstPushoffSphere_localCoreMap, g_push, i, j] using hs⟩
    · have hdisj : Disjoint (Set.range (A.G i).framing) (Set.range (A.G j).framing) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp fun h => hj ⟨hne.symm, h⟩)
      have : IsEmpty {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} :=
        ⟨fun ⟨⟨u, v⟩, h⟩ => Set.disjoint_left.mp hdisj ((A.G i).range_core_subset ⟨u, rfl⟩)
          ((A.G j).range_core_subset ⟨v, h.symm⟩)⟩
      have : IsEmpty {q : SphereS2 × SphereS2 | (g_push a₁).core q.1 = (g_push a₂).core q.2} :=
        ⟨fun ⟨⟨u, v⟩, h⟩ => Set.disjoint_left.mp hdisj
          (swarmW12ConstPushoffSphere_range_subset _ _ _ _ ((g_push a₁).range_core_subset ⟨u, rfl⟩))
          (swarmW12ConstPushoffSphere_range_subset _ _ _ _ ((g_push a₂).range_core_subset ⟨v, h.symm⟩))⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  have hstab_sd : ∀ a₁ a₂, swarmV5TargetDisc B a₁ = swarmV5TargetDisc B a₂ → a₁ ≠ a₂ →
      let i := swarmV5TargetDisc B a₁
      ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
          {q : SphereS2 × SphereS2 | (g_push a₁).core q.1 = (g_push a₂).core q.2},
        (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt i) ∧
        (∀ p,
          manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D (g_push a₁) (e p).1.1) (sphereLocalCoreMap4D (g_push a₂) (e p).1.2)
            (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
          manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
            (sphereLocalCoreMap4D (A.G i) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro a₁ a₂ hi hne; set i := swarmV5TargetDisc B a₁
    obtain ⟨e, hdist, hsign⟩ := hstab_sh_ii_diff i (off a₁) (off a₂)
      (lt_of_lt_of_le (hoff_lt_εf a₁) (hεf_le_ii i)) (lt_of_lt_of_le (hi ▸ hoff_lt_εf a₂) (hεf_le_ii i))
      (fun h => hne (hoff_inj h))
    let eqQ : {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff (off a₁) q.1 = (A.G i).parallelPushoff (off a₂) q.2} ≃
        {q : SphereS2 × SphereS2 | (g_push a₁).core q.1 = (g_push a₂).core q.2} :=
      Equiv.subtypeEquivRight fun q => by simp only [hgpush_core, i, hi]
    refine ⟨e.trans eqQ, hdist, fun p => ?_⟩
    have hEqA2 : sphereLocalCoreMap4D (g_push a₂) (e p).1.2 =
        fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, (off a₂).1) := by
      rw [swarmW12ConstPushoffSphere_localCoreMap, ← hi]
    change manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (g_push a₁) (e p).1.1) (sphereLocalCoreMap4D (g_push a₂) (e p).1.2)
      (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) = _
    rw [swarmW12ConstPushoffSphere_localCoreMap, hEqA2]; exact hsign p
  have hstab_ss : ∀ a,
      let i := swarmV5TargetDisc B a
      ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
          {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (g_push a).core q.1 = (g_push a).core q.2},
        (∀ p, dist (e p).1.1 p.1.1 < δ_pt i ∧ dist (e p).1.2 p.1.2 < δ_pt i) ∧
        (∀ p,
          manifoldTransverseSign4D P.orient
            (sphereLocalCoreMap4D (g_push a) (e p).1.1) (sphereLocalCoreMap4D (g_push a) (e p).1.2)
            (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
          manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
            (sphereLocalCoreMap4D (A.G i) p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro a; set i := swarmV5TargetDisc B a
    obtain ⟨e, hdist, hsign⟩ := hstab_sh_ii_same i (off a) (lt_of_lt_of_le (hoff_lt_εf a) (hεf_le_ii i))
    let eqQ : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (A.G i).parallelPushoff (off a) q.1 = (A.G i).parallelPushoff (off a) q.2} ≃
        {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (g_push a).core q.1 = (g_push a).core q.2} :=
      Equiv.subtypeEquivRight fun q => by simp [hgpush_core, i]
    refine ⟨e.trans eqQ, hdist, fun p => by
      simpa [eqQ, swarmW12ConstPushoffSphere_localCoreMap, g_push, i] using hsign p⟩
  have hMatch_GG : ∀ a₁ a₂ (u₁ u₂ : SphereS2), (a₁, u₁) ≠ (a₂, u₂) →
      (g_push a₁).core u₁ = (g_push a₂).core u₂ →
      ∃ p₁ p₂ : SphereS2, (swarmV5TargetDisc B a₁, p₁) ≠ (swarmV5TargetDisc B a₂, p₂) ∧
        (A.G (swarmV5TargetDisc B a₁)).core p₁ = (A.G (swarmV5TargetDisc B a₂)).core p₂ ∧
        dist u₁ p₁ < δ_pt (swarmV5TargetDisc B a₁) ∧ dist u₂ p₂ < δ_pt (swarmV5TargetDisc B a₂) := by
    intro a₁ a₂ u₁ u₂ hne hEq
    by_cases hi : swarmV5TargetDisc B a₁ = swarmV5TargetDisc B a₂
    · by_cases ha : a₁ = a₂
      · subst ha
        obtain ⟨e, hdist, _⟩ := hstab_ss a₁
        have hu12 : u₁ ≠ u₂ := fun h => hne (Prod.ext rfl h)
        let p := e.symm ⟨(u₁, u₂), hu12, hEq⟩
        have heq := e.apply_symm_apply ⟨(u₁, u₂), hu12, hEq⟩
        have hd := hdist p; rw [heq] at hd
        exact ⟨p.1.1, p.1.2, fun h => p.2.1 (Prod.mk.inj h).2, p.2.2, hd.1, hd.2⟩
      · obtain ⟨e, hdist, _⟩ := hstab_sd a₁ a₂ hi ha
        let p := e.symm ⟨(u₁, u₂), hEq⟩
        have heq := e.apply_symm_apply ⟨(u₁, u₂), hEq⟩
        have hd := hdist p; rw [heq] at hd
        refine ⟨p.1.1, p.1.2, fun h => p.2.1 (Prod.mk.inj h).2, ?_, hd.1, hi ▸ hd.2⟩
        rw [← hi]; exact p.2.2
    · obtain ⟨e, hdist, _⟩ := hstab_ne_all a₁ a₂ hi
      let p := e.symm ⟨(u₁, u₂), hEq⟩
      have heq := e.apply_symm_apply ⟨(u₁, u₂), hEq⟩
      have hd := hdist p; rw [heq] at hd
      exact ⟨p.1.1, p.1.2, fun h => hi (congrArg Prod.fst h), p.2, hd.1, hd.2⟩
  refine ⟨⟨raw, δ_pole, δ_pt, ε_f, hδpole_pos, hδpt_pos, hεf_pos, fun i => (hεf_le_d i).trans (hεd_14 i), hδpt_le_p2,
    fun i y w hw => hεd_avoid i y w (hw.trans (hεf_le_d i)),
    off, fun a => (hoff_spec a).1, fun a => (hoff_spec a).2.1, hoff_inj,
    g_push, hgpush_core, fun a => swarmW12ConstPushoffSphere_range_subset _ _ _ _,
    hgpush_sub_ε, fun a => swarmW12ConstPushoffSphere_bij (A.G _) (A.G_bij _) _ _ _,
    x_end, u_g, fun a => (hxend_hit a).trans (hgpush_core a _).symm,
    hxend_dx, hxend_du, hxend_open, hxend_notDP, hxend_notE, fun a₁ a₂ h => hxend_notY a₁ a₂ h.symm,
    fun a => by rw [swarmW12ConstPushoffSphere_localCoreMap]; exact hxend_tr a,
    fun a x u h => hxend_uniq a x u (h.trans (hgpush_core a u)),
    fun a₁ a₂ hi hne hEq => by
      have h1 := hxend_hit a₁; have h2 := hxend_hit a₂; rw [← hi] at h2; rw [Subtype.ext hEq] at h1
      have hdist : dist (u_g a₁) (u_g a₂) < 2 * δ_pt (swarmV5TargetDisc B a₁) := by
        have ht := dist_triangle (u_g a₁) (CF.u₀ (swarmV5TargetDisc B a₁)) (u_g a₂)
        rw [dist_comm (CF.u₀ _) (u_g a₂)] at ht; linarith [hxend_du a₁, hi ▸ hxend_du a₂]
      exact hne (hoff_inj (hεd_loc_inj _ (u_g a₁) (u_g a₂) (off a₁) (off a₂) hdist
        (lt_of_lt_of_le (hoff_lt_εf a₁) (hεf_le_d _)) (lt_of_lt_of_le (hi ▸ hoff_lt_εf a₂) (hεf_le_d _))
        (h1.symm.trans h2)).2),
    ?_, ?_, ?_, ?_, ?_, hstab_ne_all, hstab_sd, hstab_ss, ?_, ?_, ?_, ?_⟩⟩
  · intro a l u x hEq
    have hxlt : ‖(x : Euc 2)‖ < 7 / 16 := by
      by_contra hge; push Not at hge
      have hcore : (A.G (swarmV5TargetDisc B a)).parallelPushoff (off a) u =
          (WGG.W l).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [← hgpush_core a u, ← swarmW04E_sphereLocalCoreMap4D_coord (g_push a) u, hEq, discCoreMap4D_eq_core]
        rfl
      exact hεd_avoid (swarmV5TargetDisc B a) u (off a) (lt_of_lt_of_le (hoff_lt_εf a) (hεf_le_d _)).le
        (Or.inr (mem_iUnion.mpr ⟨l, (x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hcore.symm⟩))
    have hxO : x.1 ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith)
    rw [swarmW12ConstPushoffSphere_localCoreMap] at hEq ⊢
    exact (hoff_spec a).2.2.1 l u x.1 hxO hEq
  · intro a l u x hEq
    by_contra hge; push Not at hge
    exact hεd_avoid (swarmV5TargetDisc B a) u (off a) (lt_of_lt_of_le (hoff_lt_εf a) (hεf_le_d _)).le
      (Or.inr (mem_iUnion.mpr ⟨l, (x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, (hgpush_core a u ▸ hEq).symm⟩))
  · intro a k l u x y hne hEq hHit
    exact (hoff_spec a).2.2.2 u (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨l, x, y, hne,
      (hgpush_core a u ▸ hHit).symm, hEq.symm.trans (hgpush_core a u ▸ hHit).symm⟩⟩)
  · intro a₁ a₂ u₁ u₂ l x hne hEq hW
    obtain ⟨p₁, p₂, hpne, hpEq, hd1, _⟩ := hMatch_GG a₁ a₂ u₁ u₂ hne hEq
    exact hHG_W_av (swarmV5TargetDisc B a₁) ⟨p₁, swarmV5TargetDisc B a₂, p₂, hpne, hpEq⟩ u₁ (off a₁) hd1
      (lt_of_lt_of_le (hoff_lt_εf a₁) (hεf_le_d _)) (mem_iUnion.mpr ⟨l, x, (hgpush_core a₁ u₁ ▸ hW).symm⟩)
  · intro a₁ a₂ a₃ u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13
    obtain ⟨p₁₂, q₁₂, hne12, hp12, hd12_1, hd12_2⟩ := hMatch_GG a₁ a₂ u₁ u₂ h12 hEq12
    obtain ⟨p₁₃, q₁₃, hne13, hp13, hd13_1, hd13_2⟩ := hMatch_GG a₁ a₃ u₁ u₃ h13 hEq13
    have hp_eq : p₁₂ = p₁₃ := by
      by_contra hpne
      have hlt : dist p₁₂ p₁₃ < 2 * δ_pt (swarmV5TargetDisc B a₁) := by
        have ht := dist_triangle p₁₂ u₁ p₁₃; rw [dist_comm p₁₂ u₁] at ht; linarith
      have hgt := hHG_sep (swarmV5TargetDisc B a₁)
        ⟨p₁₂, swarmV5TargetDisc B a₂, q₁₂, hne12, hp12⟩
        ⟨p₁₃, swarmV5TargetDisc B a₃, q₁₃, hne13, hp13⟩ (fun h => hpne (congrArg Subtype.val h))
      linarith
    subst hp_eq
    have hq_eq : (swarmV5TargetDisc B a₂, q₁₂) = (swarmV5TargetDisc B a₃, q₁₃) := by
      by_contra hqne
      exact A.no_triple (Sum.inr (swarmV5TargetDisc B a₁, p₁₂))
        (Sum.inr (swarmV5TargetDisc B a₂, q₁₂)) (Sum.inr (swarmV5TargetDisc B a₃, q₁₃))
        (fun h => hne12 (Sum.inr_injective h)) (fun h => hne13 (Sum.inr_injective h))
        (fun h => hqne (Sum.inr_injective h)) hp12 hp13
    have hi23 : swarmV5TargetDisc B a₂ = swarmV5TargetDisc B a₃ := congrArg Prod.fst hq_eq
    have hq23 : q₁₂ = q₁₃ := congrArg Prod.snd hq_eq; subst hq23
    have hdu23 : dist u₂ u₃ < 2 * δ_pt (swarmV5TargetDisc B a₂) := by
      have ht := dist_triangle u₂ q₁₂ u₃; rw [dist_comm q₁₂ u₃] at ht; linarith [hi23 ▸ hd13_2]
    have hEq23 : (A.G (swarmV5TargetDisc B a₂)).parallelPushoff (off a₂) u₂ =
        (A.G (swarmV5TargetDisc B a₂)).parallelPushoff (off a₃) u₃ := by
      rw [← hgpush_core a₂ u₂, hi23, ← hgpush_core a₃ u₃]; exact hEq12.symm.trans hEq13
    obtain ⟨hu23, hv23⟩ := hεd_loc_inj (swarmV5TargetDisc B a₂) u₂ u₃ (off a₂) (off a₃) hdu23
      (lt_of_lt_of_le (hoff_lt_εf a₂) (hεf_le_d _)) (lt_of_lt_of_le (hi23 ▸ hoff_lt_εf a₃) (hεf_le_d _)) hEq23
    exact h23 (Prod.ext (hoff_inj hv23) hu23)
  · intro i j hij p v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      hv1 hv2 hu1 hu2 hψ1 hψ2 hw1 hw2 hz1 hz2 hav1 hav2 hseg1 hseg2
    have hj : j ∈ J_G i := ⟨hij.symm, (A.G i).core p.1.1,
      (A.G i).range_core_subset ⟨p.1.1, rfl⟩, (A.G j).range_core_subset ⟨p.1.2, p.2.symm⟩⟩
    have hi : i ∈ J_G j := ⟨hij, by rw [Set.inter_comm]; exact hj.2⟩
    have hδi := ((hJ_bounds i j hj).2.1.trans (min_le_left _ _)).trans (hbd_ij i j hij p).1
    have hδj := ((hJ_bounds j i hi).2.1.trans (min_le_right _ _)).trans (hbd_ij i j hij p).1
    have hvi := ((hεf_le_d i).trans ((hJ_bounds i j hj).2.2.trans (min_le_left _ _))).trans (hbd_ij i j hij p).2.1
    have hvj := ((hεf_le_d j).trans ((hJ_bounds j i hi).2.2.trans (min_le_right _ _))).trans (hbd_ij i j hij p).2.1
    exact hUp_ne_spec i j hij p v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      (lt_of_lt_of_le hv1 hvi) (lt_of_lt_of_le hv2 hvj)
      (lt_of_lt_of_le hu1 hδi) (lt_of_lt_of_le hu2 hδj) hψ1 hψ2
      (lt_of_lt_of_le hw1 hδi) (lt_of_lt_of_le hw2 hδi) (lt_of_lt_of_le hz1 hδj) (lt_of_lt_of_le hz2 hδj)
      hav1 hav2 hseg1 hseg2
  · intro i p v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      hv1 hv2 hu1 hu2 hψ1 hψ2 hw1 hw2 hz1 hz2 hav1 hav2 hseg1 hseg2
    have hδi := (hδpt_le_ii i).trans (hbd_ii i p).1
    have hvi := ((hεf_le_d i).trans (hεd_le_vii i)).trans (hbd_ii i p).2.1
    exact hUp_self_spec i p v₁ v₂ u_g1 u_g2 ψ₁ ψ₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
      (lt_of_lt_of_le hv1 hvi) (lt_of_lt_of_le hv2 hvi)
      (lt_of_lt_of_le hu1 hδi) (lt_of_lt_of_le hu2 hδi) hψ1 hψ2
      (lt_of_lt_of_le hw1 hδi) (lt_of_lt_of_le hw2 hδi) (lt_of_lt_of_le hz1 hδi) (lt_of_lt_of_le hz2 hδi)
      hav1 hav2 hseg1 hseg2
  · intro i j hij p
    have hj : j ∈ J_G i := ⟨hij.symm, (A.G i).core p.1.1,
      (A.G i).range_core_subset ⟨p.1.1, rfl⟩, (A.G j).range_core_subset ⟨p.1.2, p.2.symm⟩⟩
    have hi : i ∈ J_G j := ⟨hij, by rw [Set.inter_comm]; exact hj.2⟩
    exact ⟨((hJ_bounds i j hj).1.trans (min_le_left _ _)).trans (hbd_ij i j hij p).2.2.1,
      ((hJ_bounds j i hi).1.trans (min_le_right _ _)).trans (hbd_ij i j hij p).2.2.2⟩
  · intro i p
    exact ⟨(hδp_le_ii i).trans (hbd_ii i p).2.2.1, (hδp_le_ii i).trans (hbd_ii i p).2.2.2⟩

end GenericOffsets

end Poincare4DModern.Core
