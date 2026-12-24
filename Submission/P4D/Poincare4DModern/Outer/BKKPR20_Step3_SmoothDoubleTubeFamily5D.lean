import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeNullhomotopy5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Prepared smooth double-tubed Clifford neck family

The smooth model corrects the old cap-seam derivative mismatch, uses a
simultaneous sphere and normal reflection, and matches on a bounded normal
neighborhood rather than all normal vectors. The family also allows immersed
partner caps, retaining finiteness, transversality and algebraic cancellation
of the two caps' self and mutual intersections. In contrast to the old family,
the partner sphere may intersect original attaching/belt spheres in the
excised caps (as geometrically transverse spheres do); the retained caps
and both necks avoid the obstacle union.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-- Smooth neck data, permitting immersed partner sphere pushoffs. -/
structure SmoothDoubleTubedCliffordNeckFamily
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
    (L : χ → AnnularCInfFramedSphere M ∅) where
  G : χ → AnnularCInfFramedSphere M ∅
  G_bij : ∀ (k : χ) (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G k).framing (x, v)) ∘ annularSphereLocalFramedMap4D (G k) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  G_disj_bdy : ∀ k l : χ, Disjoint (Set.range (G k).framing) (Set.range (C.b_int l).map)
  v₁ : χ → Euc 2
  v₂ : χ → Euc 2
  r₀ : χ → ℝ
  hr₀ : ∀ k, 0 < r₀ k
  hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1
  hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1
  -- Only the retained caps avoid the original sphere cores. The removed
  -- cap of a geometrically transverse partner is allowed to meet its sphere.
  gPos_retained_disj_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), -1 / 4 < w.1 2 →
    ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).framing (w, v) ∉ C.K_W
  gNeg_retained_disj_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), w.1 2 < 1 / 4 →
    (((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).framing (w, v) ∉ C.K_W
  N : ∀ k : χ, SmoothDoubleTubeNeckData (L k) (G k)
    (v₁ k) (v₂ k) (r₀ k) (hr₀ k) (hb₁ k) (hb₂ k)
  neck₁_disj_KW : ∀ (k : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 - 1 / 2| ≤ 1 / 8 →
    (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∉ C.K_W
  neck₂_disj_KW : ∀ (k : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 + 1 / 2| ≤ 1 / 8 →
    (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∉ C.K_W
  neck₁_disj_bdy : ∀ (k l : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 - 1 / 2| ≤ 1 / 8 →
    (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∉ Set.range (C.b_int l).map
  neck₂_disj_bdy : ∀ (k l : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 + 1 / 2| ≤ 1 / 8 →
    (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∉ Set.range (C.b_int l).map
  D_small : ∀ k : χ, HasControlDiameter r δ_det (Set.range (N k).toAnnularCInfFramedSphere.framing)
  lf_family : LocallyFinite (fun k : χ =>
    Set.range (discCInf k).framing ∪ Set.range (N k).toAnnularCInfFramedSphere.framing)
  -- Disc vs dual neck avoidance and opposite-sign pushoff cancellation:
  disc_avoid_neck₁ : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2), |w.1 2 - 1 / 2| ≤ 1 / 8 →
    (discCInf k₁).core u ≠ (N k₂).toAnnularCInfFramedSphere.core w
  disc_avoid_neck₂ : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2), |w.1 2 + 1 / 2| ≤ 1 / 8 →
    (discCInf k₁).core u ≠ (N k₂).toAnnularCInfFramedSphere.core w
  disc_gPos_north : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2),
    (discCInf k₁).core u = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w →
    -1 / 4 < w.1 2
  disc_gNeg_south : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2),
    (discCInf k₁).core u = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w →
    w.1 2 < 1 / 4
  disc_gPos_fin : ∀ k₁ k₂ : χ,
    {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  disc_gNeg_fin : ∀ k₁ k₂ : χ,
    {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite
  disc_gPos_tr : ∀ (k₁ k₂ : χ) (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (annularSphereLocalCoreMap4D ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_gNeg_tr : ∀ (k₁ k₂ : χ) (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (annularSphereLocalCoreMap4D (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
      q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_g_cancel : ∀ k₁ k₂ : χ,
    let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2} := (disc_gPos_fin k₁ k₂).fintype
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2} := (disc_gNeg_fin k₁ k₂).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0
  -- Clifford torus `L k₁` vs `G k₂` pushoffs (covers BOTH `dual_dual_sum` and `dual_self_sum`!):
  L_avoid_neck₁ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 - 1 / 2| ≤ 1 / 8 →
    (L k₁).core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  L_avoid_neck₂ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 + 1 / 2| ≤ 1 / 8 →
    (L k₁).core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  L_gPos_zone : ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
    (L k₁).core w₁ = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w₂ →
    |w₁.1 2| < 3 / 4 ∧ -1 / 4 < w₂.1 2
  L_gNeg_zone : ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
    (L k₁).core w₁ = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ →
    |w₁.1 2| < 3 / 4 ∧ w₂.1 2 < 1 / 4
  L_gPos_fin : ∀ k₁ k₂ : χ,
    {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  L_gNeg_fin : ∀ k₁ k₂ : χ,
    {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite
  L_gPos_tr : ∀ (k₁ k₂ : χ) (q : SphereS2 × SphereS2),
    (L k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1)
      (annularSphereLocalCoreMap4D ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  L_gNeg_tr : ∀ (k₁ k₂ : χ) (q : SphereS2 × SphereS2),
    (L k₁).core q.1 = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1)
      (annularSphereLocalCoreMap4D (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  L_g_cancel : ∀ k₁ k₂ : χ,
    let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2} := (L_gPos_fin k₁ k₂).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2} := (L_gNeg_fin k₁ k₂).fintype
    (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
        (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  -- Dual vs dual (`k₁ ≠ k₂`) neck avoidance and pushoff cancellation:
  dual_avoid_neck₁ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 - 1 / 2| ≤ 1 / 8 →
    (N k₁).toAnnularCInfFramedSphere.core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  dual_avoid_neck₂ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 + 1 / 2| ≤ 1 / 8 →
    (N k₁).toAnnularCInfFramedSphere.core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  dual_L_mid : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core w₁ = (L k₂).core w₂ → |w₂.1 2| < 3 / 4
  dual_gPos_north : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core w₁ =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w₂ → -1 / 4 < w₂.1 2
  dual_gNeg_south : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core w₁ =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ → w₂.1 2 < 1 / 4
  dual_gPos_fin : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ →
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  dual_gNeg_fin : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ →
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite
  dual_gPos_tr : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (q : SphereS2 × SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
      (annularSphereLocalCoreMap4D ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_gNeg_tr : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (q : SphereS2 × SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
      (annularSphereLocalCoreMap4D (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_g_cancel : ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂),
    let D1 := (N k₁).toAnnularCInfFramedSphere
    let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gP.core q.2} := (dual_gPos_fin k₁ k₂ hne).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gN.core q.2} := (dual_gNeg_fin k₁ k₂ hne).fintype
    (∑ q : {q : SphereS2 × SphereS2 | D1.core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1.1)
        (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | D1.core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  -- Neck embeddings and intersections of retained immersed caps within a single sphere.
  hNeck₁_inj : ∀ k : χ,
    Set.InjOn (fun w : SphereS2 => (N k).toAnnularCInfFramedSphere.core w) {w | |w.1 2 - 1 / 2| ≤ 1 / 8}
  hNeck₂_inj : ∀ k : χ,
    Set.InjOn (fun w : SphereS2 => (N k).toAnnularCInfFramedSphere.core w) {w | |w.1 2 + 1 / 2| ≤ 1 / 8}
  hNecks_disj : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 → |w₂.1 2 + 1 / 2| ≤ 1 / 8 →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂
  hNeck₁_avoid_rest : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂
  hNeck₂_avoid_rest : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂
  hPP_zone : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core w₁ = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core w₂ →
      -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2
  hNN_zone : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core w₁ = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core w₂ →
      w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4
  hPN_zone : ∀ k : χ,
    ∀ wP wN : SphereS2,
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core wP = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core wN →
      -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4
  hfin_PP : ∀ k : χ,
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2}.Finite
  hfin_NN : ∀ k : χ,
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2}.Finite
  hfin_PN : ∀ k : χ,
    {q : SphereS2 × SphereS2 | ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2}.Finite
  htr_PP : ∀ k : χ,
    ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1)
        (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_NN : ∀ k : χ,
    ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
      ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1)
        (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_PN : ∀ k : χ,
    ∀ q : SphereS2 × SphereS2,
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1)
        (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hsum_G : ∀ k : χ,
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2} := (hfin_PP k).fintype
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2} := (hfin_NN k).fintype
      letI : Fintype {q : SphereS2 × SphereS2 | ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2} := (hfin_PN k).fintype
      (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1.1)
          (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
      (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1.1)
          (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
      2 * (∑ q : {q : SphereS2 × SphereS2 | ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1.1)
          (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0

set_option maxHeartbeats 800000 in
/-- Consume the smooth neck family into nullhomotopic transverse framed spheres. -/
theorem buildSmoothDoubleTubedCliffordDuals_4d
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
    (H_L : χ → C(Metric.closedBall (0 : Euc 3) 1, M))
    (hL_inj : ∀ k, Function.Injective (L k).framing)
    (hL_bij : ∀ k (w : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hL_mid_KW : ∀ k (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W)
    (hL_disj_bdy : ∀ k l, Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map))
    (hL_pw : Pairwise (Disjoint on fun k => Set.range (L k).framing))
    (hL_disc_diag : ∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
      |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0)
    (hL_disc_off : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core))
    (hHL_bdy : ∀ k (w : SphereS2), H_L k ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = (L k).core w)
    (hfill_loop : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z)
    (F : SmoothDoubleTubedCliffordNeckFamily orient C discCInf L) :
    ∃ dualCInf : χ → CInfFramedSphere M C.K_W,
      (∀ k, HasControlDiameter r δ_det (Set.range (dualCInf k).framing)) ∧
      (∀ k₁ k₂, Disjoint (Set.range (dualCInf k₁).framing) (Set.range (C.b_int k₂).map)) ∧
      (∀ (k : χ) (x : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((dualCInf k).framing (x, v)) ∘ sphereLocalFramedMap4D (dualCInf k) x)
            (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      LocallyFinite (fun k : χ => Set.range (discCInf k).framing ∪ Set.range (dualCInf k).framing) ∧
      (∀ k₁ k₂, {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite) ∧
      (∀ k₁ k₂ (q : ClosedD2 × SphereS2), (discCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
          (sphereLocalCoreMap4D (dualCInf k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
      (∀ k, ∃ (hfin : {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2}.Finite),
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2} := hfin.fintype
        (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2},
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
            (sphereLocalCoreMap4D (dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → ∃ (hfin : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite),
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2} := hfin.fintype
        (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2},
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
            (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        ∃ (hfin : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite),
          (∀ q : SphereS2 × SphereS2, (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1)
              (sphereLocalCoreMap4D (dualCInf k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (letI : Fintype {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2} := hfin.fintype
           (∑ q : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2},
             manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1.1)
               (sphereLocalCoreMap4D (dualCInf k₂) q.1.2)
               (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) ∧
      (∀ k,
        ∃ (hfin : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2}.Finite),
          (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (dualCInf k).core q.1 = (dualCInf k).core q.2 →
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1)
              (sphereLocalCoreMap4D (dualCInf k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2} := hfin.fintype
           (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2},
             manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1.1)
               (sphereLocalCoreMap4D (dualCInf k) q.1.2)
               (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) := by
  classical
  let D : χ → AnnularCInfFramedSphere M ∅ := fun k => (F.N k).toAnnularCInfFramedSphere
  let gPos : χ → AnnularCInfFramedSphere M ∅ := fun k =>
    (F.G k).shiftFrame (F.v₁ k) (F.r₀ k) (F.hr₀ k) (F.hb₁ k)
  let gNeg : χ → AnnularCInfFramedSphere M ∅ := fun k =>
    ((F.G k).shiftFrame (F.v₂ k) (F.r₀ k) (F.hr₀ k) (F.hb₂ k)).reverseOrientZ4D
  have hunit_sph : ∀ w : SphereS2, unitVec3 w.1 = w.1 := fun w => by
    change ‖w.1‖⁻¹ • w.1 = w.1; rw [mem_sphere_zero_iff_norm.mp w.2, inv_one, one_smul]
  -- Step 1: Verify `D k` avoids `C.K_W` AND all `Set.range (C.b_int l).map` on ALL 5 zones!
  have hD_disj_KW : ∀ k, Disjoint (Set.range (D k).framing) C.K_W := fun k => by
    rw [Set.disjoint_left]; rintro _ ⟨⟨w, v⟩, rfl⟩ hK
    have hfr : (D k).framing (w, v) = (F.N k).extMapRaw (w.1, v.1) := ((D k).extMap_eq w v).symm
    rw [hfr] at hK
    unfold SmoothDoubleTubeNeckData.extMapRaw at hK; dsimp only at hK
    rw [hunit_sph w, doubleTubeSqV_eq_self (le_trans (mem_closedBall_zero_iff.mp v.2) (by norm_num))] at hK
    split_ifs at hK with h1 h2 h3 h4
    · have hm := (gPos k).extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (lt_trans (by norm_num) h1)⟩ v
      rw [hm] at hK
      exact F.gPos_retained_disj_KW k _ v (by
        change -1 / 4 < doubleCapLatNorth (w.1 2)
        have hmono := strictMono_doubleCapLatNorth h1
        rw [doubleCapLatNorth_of_le (by norm_num : (5 / 8 : ℝ) ≤ 11 / 16)] at hmono
        linarith) hK
    · exact F.neck₁_disj_KW k (w, v) (abs_le.mpr ⟨by linarith, by linarith⟩) hK
    · have hw_lt : |w.1 2| < 3 / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hm := (L k).extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (lt_trans hw_lt (by norm_num))⟩ v
      rw [hm] at hK
      have hmid : |doubleBeltMid w.1 2| ≤ 7 / 8 := by
        change |2 * w.1 2| ≤ 7 / 8; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      exact hL_mid_KW k _ v hmid hK
    · exact F.neck₂_disj_KW k (w, v) (abs_le.mpr ⟨by linarith, by linarith⟩) hK
    · have hm := (gNeg k).extMap_eq ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith)⟩ v
      rw [hm] at hK
      exact F.gNeg_retained_disj_KW k _ v (by
        change -(doubleCapLatNorth (-w.1 2)) < 1 / 4
        have hmono := strictMono_doubleCapLatNorth (show (5 / 8 : ℝ) < -w.1 2 by linarith)
        rw [doubleCapLatNorth_of_le (by norm_num : (5 / 8 : ℝ) ≤ 11 / 16)] at hmono
        linarith) hK
  have hD_disj_bdy : ∀ k l, Disjoint (Set.range (D k).framing) (Set.range (C.b_int l).map) := fun k l => by
    rw [Set.disjoint_left]; rintro _ ⟨⟨w, v⟩, rfl⟩ hb
    have hfr : (D k).framing (w, v) = (F.N k).extMapRaw (w.1, v.1) := ((D k).extMap_eq w v).symm
    rw [hfr] at hb
    unfold SmoothDoubleTubeNeckData.extMapRaw at hb; dsimp only at hb
    rw [hunit_sph w, doubleTubeSqV_eq_self (le_trans (mem_closedBall_zero_iff.mp v.2) (by norm_num))] at hb
    split_ifs at hb with h1 h2 h3 h4
    · have hm := (gPos k).extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (lt_trans (by norm_num) h1)⟩ v
      rw [hm] at hb
      have hsub := (F.G k).shiftFrame_range_subset (F.v₁ k) (F.r₀ k) (F.hr₀ k) (F.hb₁ k)
      exact Set.disjoint_left.mp (F.G_disj_bdy k l) (hsub ⟨_, rfl⟩) hb
    · exact F.neck₁_disj_bdy k l (w, v) (abs_le.mpr ⟨by linarith, by linarith⟩) hb
    · have hw_lt : |w.1 2| < 3 / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hm := (L k).extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (lt_trans hw_lt (by norm_num))⟩ v
      rw [hm] at hb
      exact Set.disjoint_left.mp (hL_disj_bdy k l) ⟨_, rfl⟩ hb
    · exact F.neck₂_disj_bdy k l (w, v) (abs_le.mpr ⟨by linarith, by linarith⟩) hb
    · have hm := (gNeg k).extMap_eq ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith)⟩ v
      rw [hm] at hb
      have hsub1 := ((F.G k).shiftFrame (F.v₂ k) (F.r₀ k) (F.hr₀ k) (F.hb₂ k)).reverseOrientZ4D_range_framing
      have hsub2 := (F.G k).shiftFrame_range_subset (F.v₂ k) (F.r₀ k) (F.hr₀ k) (F.hb₂ k)
      exact Set.disjoint_left.mp (F.G_disj_bdy k l) (hsub2 (hsub1 ▸ ⟨_, rfl⟩)) hb
  -- Step 2: Upgrade each `D k` to a genuine nullhomotopic `g₀ k : CInfFramedSphere M C.K_W` via `smoothDoubleTube_to_cinfFramedSphere_4d`!
  have hg₀_ex : ∀ k : χ, ∃ g : CInfFramedSphere M C.K_W,
      g.framing = (D k).framing ∧
      (∀ w : SphereS2, sphereLocalCoreMap4D g w = annularSphereLocalCoreMap4D (D k) w) ∧
      (∀ (x : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ sphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) := fun k => by
    obtain ⟨g_raw, hfr, _hcore, hcore, hframed⟩ :=
      smoothDoubleTube_to_cinfFramedSphere_4d (F.N k) (H_L k) (hHL_bdy k) hfill_loop
    have hbij : ∀ (x : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (g_raw.framing (x, v)) ∘ sphereLocalFramedMap4D g_raw x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := fun x v => by
      rw [hfr, hframed x]
      exact (F.N k).bijective_fderiv (hL_bij k) (F.G_bij k) x v
    refine ⟨cinfFramedSphere_restrict_K g_raw (by rw [hfr]; exact hD_disj_KW k), hfr, hcore, hbij⟩
  choose g₀ hg₀_fr hg₀_loc hg₀_bij using hg₀_ex
  have hg₀_core : ∀ k w, (g₀ k).core w = (D k).core w := fun k w => by
    change (g₀ k).framing (w, _) = (D k).framing (w, _); rw [hg₀_fr k]
  -- Step 3: Disc–dual intersection algebra for `g₀` (diag sum = `±1`, off-diag sum = `0`)!
  have hdisc_D : ∀ k₁ k₂ : χ,
      ∃ (hfin : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2}.Finite),
        (∀ q : ClosedD2 × SphereS2, (discCInf k₁).core q.1 = (D k₂).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
            (annularSphereLocalCoreMap4D (D k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2} := hfin.fintype
         let s := ∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
             (annularSphereLocalCoreMap4D (D k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)
         (k₁ = k₂ → s = 1 ∨ s = -1) ∧ (k₁ ≠ k₂ → s = 0)) := by
    intro k₁ k₂
    by_cases hkk : k₁ = k₂
    · subst hkk
      obtain ⟨u₀, w₀, hw₀_mid, huniq, htr₀⟩ := hL_disc_diag k₁
      have hsetL : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₁).core q.2} = {(u₀, w₀)} := by
        ext ⟨u, w⟩; simpa only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq] using huniq u w
      have hfinL : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₁).core q.2}.Finite := by
        rw [hsetL]; exact Set.finite_singleton _
      obtain ⟨hfinD, htrD, hsumD⟩ := smoothDoubleTube_algebraic_duality_4d orient (F.N k₁)
        (X := ClosedD2) (fun u => (discCInf k₁).core u) (fun _ => discCoreMap4D (discCInf k₁)) (fun u => u.1)
        (fun u => (discCInf k₁).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩))
        (F.disc_avoid_neck₁ k₁ k₁) (F.disc_avoid_neck₂ k₁ k₁)
        (fun u w h => by obtain ⟨_, rfl⟩ := (huniq u w).mp h; exact hw₀_mid)
        (F.disc_gPos_north k₁ k₁) (F.disc_gNeg_south k₁ k₁)
        hfinL (F.disc_gPos_fin k₁ k₁) (F.disc_gNeg_fin k₁ k₁)
      refine ⟨hfinD, fun q hq => ?_, ?_, fun hne => False.elim (hne rfl)⟩
      · rcases htrD q hq with ⟨w, hL, hsg⟩ | ⟨w, hP, hsg⟩ | ⟨w, hN, hsg⟩
        · rw [hsg]; obtain ⟨rfl, rfl⟩ := (huniq q.1 w).mp hL; exact htr₀
        · rw [hsg]; exact F.disc_gPos_tr k₁ k₁ (q.1, w) hP
        · rw [hsg]; exact F.disc_gNeg_tr k₁ k₁ (q.1, w) hN
      · intro _
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₁).core q.2} := hfinD.fintype
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₁).core q.2} := hfinL.fintype
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (gPos k₁).core q.2} := (F.disc_gPos_fin k₁ k₁).fintype
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (gNeg k₁).core q.2} := (F.disc_gNeg_fin k₁ k₁).fintype
        have hsumL : (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₁).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (annularSphereLocalCoreMap4D (L k₁) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (annularSphereLocalCoreMap4D (L k₁) w₀) u₀.1 (sphereLocalCoord4D w₀) := by
          let q0 : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₁).core q.2} :=
            ⟨(u₀, w₀), (huniq u₀ w₀).mpr ⟨rfl, rfl⟩⟩
          have huniv : (Finset.univ : Finset {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₁).core q.2}) = {q0} := by
            ext ⟨⟨u, w⟩, h⟩
            simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq, true_iff, q0]
            exact (huniq u w).mp h
          rw [huniv, Finset.sum_singleton]
        have hcancel := F.disc_g_cancel k₁ k₁
        have hsum_eq : (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₁).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (annularSphereLocalCoreMap4D (D k₁) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (annularSphereLocalCoreMap4D (L k₁) w₀) u₀.1 (sphereLocalCoord4D w₀) := by
          linarith [hsumD, hsumL, hcancel]
        rw [hsum_eq]
        exact manifoldTransverseSign4D_eq_pm_one_s3b orient htr₀
    · have hsetL : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₂).core q.2} = ∅ := by
        ext ⟨u, w⟩; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro h; exact Set.disjoint_left.mp (hL_disc_off k₁ k₂ hkk) ⟨u, rfl⟩ ⟨w, h.symm⟩
      have hfinL : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₂).core q.2}.Finite := by
        rw [hsetL]; exact Set.finite_empty
      obtain ⟨hfinD, htrD, hsumD⟩ := smoothDoubleTube_algebraic_duality_4d orient (F.N k₂)
        (X := ClosedD2) (fun u => (discCInf k₁).core u) (fun _ => discCoreMap4D (discCInf k₁)) (fun u => u.1)
        (fun u => (discCInf k₁).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩))
        (F.disc_avoid_neck₁ k₁ k₂) (F.disc_avoid_neck₂ k₁ k₂)
        (fun u w h => False.elim (Set.disjoint_left.mp (hL_disc_off k₁ k₂ hkk) ⟨u, rfl⟩ ⟨w, h.symm⟩))
        (F.disc_gPos_north k₁ k₂) (F.disc_gNeg_south k₁ k₂)
        hfinL (F.disc_gPos_fin k₁ k₂) (F.disc_gNeg_fin k₁ k₂)
      refine ⟨hfinD, fun q hq => ?_, fun heq => False.elim (hkk heq), fun _ => ?_⟩
      · rcases htrD q hq with ⟨w, hL, _⟩ | ⟨w, hP, hsg⟩ | ⟨w, hN, hsg⟩
        · exact False.elim (Set.disjoint_left.mp (hL_disc_off k₁ k₂ hkk) ⟨q.1, rfl⟩ ⟨w, hL.symm⟩)
        · rw [hsg]; exact F.disc_gPos_tr k₁ k₂ (q.1, w) hP
        · rw [hsg]; exact F.disc_gNeg_tr k₁ k₂ (q.1, w) hN
      · letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2} := hfinD.fintype
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₂).core q.2} := hfinL.fintype
        have hsumL : (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₂).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (annularSphereLocalCoreMap4D (L k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0 := by
          have hempty : IsEmpty {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (L k₂).core q.2} :=
            ⟨fun q => by have : q.1 ∈ (∅ : Set _) := hsetL ▸ q.2; exact this⟩
          exact Finset.sum_eq_zero fun q _ => (hempty.false q).elim
        linarith [hsumD, hsumL, F.disc_g_cancel k₁ k₂]
  -- Step 4: Dual–dual intersection algebra (`k₁ ≠ k₂`): double application of `smoothDoubleTube_algebraic_duality_4d`!
  have hD_D : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      ∃ (hfin : {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (D k₂).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, (D k₁).core q.1 = (D k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k₁) q.1)
            (annularSphereLocalCoreMap4D (D k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (D k₂).core q.2} := hfin.fintype
         (∑ q : {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (D k₂).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k₁) q.1.1)
             (annularSphereLocalCoreMap4D (D k₂) q.1.2)
             (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
    intro k₁ k₂ hne
    -- First: `L k₂ ∩ D k₁` is finite, transverse, and sums to 0!
    have hsetLL : {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (L k₁).core q.2} = ∅ := by
      ext ⟨w₁, w₂⟩; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h; exact Set.disjoint_left.mp (hL_pw hne.symm)
        ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), h.symm⟩
    have hfinLL : {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (L k₁).core q.2}.Finite := by
      rw [hsetLL]; exact Set.finite_empty
    obtain ⟨hfinL2D1, htrL2D1, hsumL2D1⟩ := smoothDoubleTube_algebraic_duality_4d orient (F.N k₁)
      (X := SphereS2) (fun w => (L k₂).core w) (fun w => annularSphereLocalCoreMap4D (L k₂) w) sphereLocalCoord4D
      (fun w => annularSphereLocalCoreMap4D_apply_coord (L k₂) w)
      (F.L_avoid_neck₁ k₂ k₁ hne.symm) (F.L_avoid_neck₂ k₂ k₁ hne.symm)
      (fun w₁ w₂ h => False.elim (by have : (w₁, w₂) ∈ (∅ : Set _) := hsetLL ▸ h; exact this))
      (fun w₁ w₂ h => (F.L_gPos_zone k₂ k₁ w₁ w₂ h).2)
      (fun w₁ w₂ h => (F.L_gNeg_zone k₂ k₁ w₁ w₂ h).2)
      hfinLL (F.L_gPos_fin k₂ k₁) (F.L_gNeg_fin k₂ k₁)
    -- Swap to get `D k₁ ∩ L k₂` finite, transverse, and sum = 0!
    let eSw : {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (L k₂).core q.2} ≃
        {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (D k₁).core q.2} :=
      { toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        invFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfinD1L2 : {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (L k₂).core q.2}.Finite := by
      haveI : Finite {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (D k₁).core q.2} := hfinL2D1.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ eSw.symm)
    have htrD1L2 : ∀ q : SphereS2 × SphereS2, (D k₁).core q.1 = (L k₂).core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k₁) q.1)
          (annularSphereLocalCoreMap4D (L k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
      intro q hq
      rw [← manifoldTransverseSign4D_swap_s3b orient
        (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq)]
      rcases htrL2D1 (q.2, q.1) hq.symm with ⟨w, hL, _⟩ | ⟨w, hP, hsg⟩ | ⟨w, hN, hsg⟩
      · exact False.elim (by have : (q.2, w) ∈ (∅ : Set _) := hsetLL ▸ hL; exact this)
      · rw [hsg]; exact F.L_gPos_tr k₂ k₁ (q.2, w) hP
      · rw [hsg]; exact F.L_gNeg_tr k₂ k₁ (q.2, w) hN
    have hsumD1L2 :
        letI : Fintype {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (L k₂).core q.2} := hfinD1L2.fintype
        (∑ q : {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (L k₂).core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k₁) q.1.1)
            (annularSphereLocalCoreMap4D (L k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0 := by
      letI : Fintype {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (L k₂).core q.2} := hfinD1L2.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (D k₁).core q.2} := hfinL2D1.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (L k₁).core q.2} := hfinLL.fintype
      have hsw_sum := Fintype.sum_equiv eSw
        (fun q => manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k₁) q.1.1)
          (annularSphereLocalCoreMap4D (L k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
        (fun q => manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₂) q.1.1)
          (annularSphereLocalCoreMap4D (D k₁) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
        (fun q => (manifoldTransverseSign4D_swap_s3b orient
          (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact q.2)).symm)
      have hsumLL : (∑ q : {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (L k₁).core q.2},
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₂) q.1.1)
            (annularSphereLocalCoreMap4D (L k₁) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0 := by
        have hempty : IsEmpty {q : SphereS2 × SphereS2 | (L k₂).core q.1 = (L k₁).core q.2} :=
          ⟨fun q => by have : q.1 ∈ (∅ : Set _) := hsetLL ▸ q.2; exact this⟩
        exact Finset.sum_eq_zero fun q _ => (hempty.false q).elim
      linarith [hsw_sum, hsumL2D1, hsumLL, F.L_g_cancel k₂ k₁]
    -- Second: apply `smoothDoubleTube_algebraic_duality_4d` with `α = (D k₁).core` and target `N k₂`!
    obtain ⟨hfinDD, htrDD, hsumDD⟩ := smoothDoubleTube_algebraic_duality_4d orient (F.N k₂)
      (X := SphereS2) (fun w => (D k₁).core w) (fun w => annularSphereLocalCoreMap4D (D k₁) w) sphereLocalCoord4D
      (fun w => annularSphereLocalCoreMap4D_apply_coord (D k₁) w)
      (F.dual_avoid_neck₁ k₁ k₂ hne) (F.dual_avoid_neck₂ k₁ k₂ hne)
      (F.dual_L_mid k₁ k₂ hne) (F.dual_gPos_north k₁ k₂ hne) (F.dual_gNeg_south k₁ k₂ hne)
      hfinD1L2 (F.dual_gPos_fin k₁ k₂ hne) (F.dual_gNeg_fin k₁ k₂ hne)
    refine ⟨hfinDD, fun q hq => ?_, ?_⟩
    · rcases htrDD q hq with ⟨w, hL, hsg⟩ | ⟨w, hP, hsg⟩ | ⟨w, hN, hsg⟩
      · rw [hsg]; exact htrD1L2 (q.1, w) hL
      · rw [hsg]; exact F.dual_gPos_tr k₁ k₂ hne (q.1, w) hP
      · rw [hsg]; exact F.dual_gNeg_tr k₁ k₂ hne (q.1, w) hN
    · linarith [hsumDD, hsumD1L2, F.dual_g_cancel k₁ k₂ hne]
  -- Step 5: Self-intersection cancellation for each `D k`!
  have hD_self : ∀ k : χ,
      ∃ (hfin : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (D k).core q.1 = (D k).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (D k).core q.1 = (D k).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k) q.1)
            (annularSphereLocalCoreMap4D (D k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (D k).core q.1 = (D k).core q.2} := hfin.fintype
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (D k).core q.1 = (D k).core q.2},
           manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k) q.1.1)
             (annularSphereLocalCoreMap4D (D k) q.1.2)
             (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := fun k =>
    smoothDoubleTube_immersed_self_intersection_zero_4d orient (F.N k)
      (fun a b h => congrArg Prod.fst (hL_inj k h))
      (F.hNeck₁_inj k) (F.hNeck₂_inj k) (F.hNecks_disj k)
      (F.hNeck₁_avoid_rest k) (F.hNeck₂_avoid_rest k)
      (F.L_gPos_zone k k) (F.L_gNeg_zone k k)
      (F.hPP_zone k) (F.hNN_zone k) (F.hPN_zone k)
      (F.L_gPos_fin k k) (F.L_gNeg_fin k k)
      (F.hfin_PP k) (F.hfin_NN k) (F.hfin_PN k)
      (F.L_gPos_tr k k) (F.L_gNeg_tr k k)
      (F.htr_PP k) (F.htr_NN k) (F.htr_PN k)
      (F.L_g_cancel k k) (F.hsum_G k)
  -- Step 6: Conditional orientation normalization (`reverseOrient` whenever diagonal sum is `-1`)!
  let flip : χ → Bool := fun k =>
    let hfin := (hdisc_D k k).choose
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (D k).core q.2} := hfin.fintype
    decide ((∑ q : {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (D k).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (annularSphereLocalCoreMap4D (D k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = -1)
  let dualCInf : χ → CInfFramedSphere M C.K_W := fun k =>
    if flip k then (g₀ k).reverseOrient else g₀ k
  let rotOf : χ → SphereS2 ≃ₜ SphereS2 := fun k =>
    if flip k then reflectX0SphereS2 else Homeomorph.refl SphereS2
  let sgnOf : χ → ℤ := fun k => if flip k then -1 else 1
  have hdual_range : ∀ k, Set.range (dualCInf k).framing = Set.range (D k).framing := fun k => by
    dsimp only [dualCInf]; split_ifs
    · rw [(g₀ k).reverseOrient_range_framing, hg₀_fr k]
    · rw [hg₀_fr k]
  have hdual_core : ∀ k w, (dualCInf k).core w = (D k).core (rotOf k w) := fun k w => by
    dsimp only [dualCInf, rotOf]; split_ifs
    · exact hg₀_core k (reflectX0SphereS2 w)
    · exact hg₀_core k w
  have hdual_sign_right : ∀ (k : χ) (α : Euc 2 → M) (a : Euc 2) (w : SphereS2),
      manifoldTransverseSign4D orient α (sphereLocalCoreMap4D (dualCInf k) w) a (sphereLocalCoord4D w) =
      sgnOf k * manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D (D k) (rotOf k w))
        a (sphereLocalCoord4D (rotOf k w)) := fun k α a w => by
    dsimp only [dualCInf, rotOf, sgnOf]; split_ifs
    · rw [manifoldTransverseSign4D_reverseOrient_right orient (g₀ k) α a w, hg₀_loc k]; ring
    · rw [hg₀_loc k, one_mul]; rfl
  have hdual_sign_both : ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
      (dualCInf k₁).core w₁ = (dualCInf k₂).core w₂ →
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) w₁)
        (sphereLocalCoreMap4D (dualCInf k₂) w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) =
      (sgnOf k₁ * sgnOf k₂) * manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (D k₁) (rotOf k₁ w₁))
        (annularSphereLocalCoreMap4D (D k₂) (rotOf k₂ w₂))
        (sphereLocalCoord4D (rotOf k₁ w₁)) (sphereLocalCoord4D (rotOf k₂ w₂)) := fun k₁ k₂ w₁ w₂ hEq => by
    rw [hdual_sign_right k₂]
    have hpt : sphereLocalCoreMap4D (dualCInf k₁) w₁ (sphereLocalCoord4D w₁) =
        annularSphereLocalCoreMap4D (D k₂) (rotOf k₂ w₂) (sphereLocalCoord4D (rotOf k₂ w₂)) := by
      rw [sphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord, hEq, hdual_core k₂]
    rw [← manifoldTransverseSign4D_swap_s3b orient hpt, hdual_sign_right k₁]
    have hpt2 : annularSphereLocalCoreMap4D (D k₂) (rotOf k₂ w₂) (sphereLocalCoord4D (rotOf k₂ w₂)) =
        annularSphereLocalCoreMap4D (D k₁) (rotOf k₁ w₁) (sphereLocalCoord4D (rotOf k₁ w₁)) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
      rw [← hdual_core k₁, ← hdual_core k₂, hEq]
    rw [← manifoldTransverseSign4D_swap_s3b orient hpt2]; ring
  have hsgn_ne : ∀ k, sgnOf k ≠ 0 := fun k => by dsimp only [sgnOf]; split_ifs <;> norm_num
  -- Now verify every single conclusion for `dualCInf`!
  have hdisc_dual_all : ∀ k₁ k₂ : χ,
      ∃ (hfin : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite),
        (∀ q : ClosedD2 × SphereS2, (discCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
            (sphereLocalCoreMap4D (dualCInf k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2} := hfin.fintype
         let s := ∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2},
           manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
             (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)
         (k₁ = k₂ → s = 1) ∧ (k₁ ≠ k₂ → s = 0)) := by
    intro k₁ k₂
    let hfin0 := (hdisc_D k₁ k₂).choose
    have hspec0 := (hdisc_D k₁ k₂).choose_spec
    let eR : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2} ≃
        {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2} :=
      { toFun := fun q => ⟨(q.1.1, rotOf k₂ q.1.2), q.2.trans (hdual_core k₂ q.1.2)⟩
        invFun := fun q => ⟨(q.1.1, (rotOf k₂).symm q.1.2), q.2.trans (by rw [hdual_core k₂, (rotOf k₂).apply_symm_apply])⟩
        left_inv := fun q => Subtype.ext (Prod.ext rfl ((rotOf k₂).left_inv q.1.2))
        right_inv := fun q => Subtype.ext (Prod.ext rfl ((rotOf k₂).right_inv q.1.2)) }
    have hfin1 : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite := by
      letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2} := hfin0.fintype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ eR.symm)
    refine ⟨hfin1, fun q hq => ?_, ?_, ?_⟩
    · rw [hdual_sign_right k₂]
      exact mul_ne_zero (hsgn_ne k₂) (hspec0.1 (q.1, rotOf k₂ q.2) (hq.trans (hdual_core k₂ q.2)))
    · intro hkk; subst hkk
      letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₁).core q.2} := hfin1.fintype
      letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₁).core q.2} := hfin0.fintype
      have hsum_rel : (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₁).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (sphereLocalCoreMap4D (dualCInf k₁) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
          sgnOf k₁ * (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₁).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (annularSphereLocalCoreMap4D (D k₁) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv eR _ _ fun q => hdual_sign_right k₁ _ _ _
      rw [hsum_rel]
      rcases hspec0.2.1 rfl with hpos | hneg
      · have hfl : flip k₁ = false := by dsimp only [flip]; simp [hpos]
        simp only [sgnOf, hfl, Bool.false_eq_true, ↓reduceIte, hpos, mul_one]
      · have hfl : flip k₁ = true := by dsimp only [flip]; simp [hneg]
        simp only [sgnOf, hfl, ↓reduceIte, hneg]; norm_num
    · intro hne
      letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2} := hfin1.fintype
      letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2} := hfin0.fintype
      have hsum_rel : (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
          sgnOf k₂ * (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (D k₂).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
              (annularSphereLocalCoreMap4D (D k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv eR _ _ fun q => hdual_sign_right k₂ _ _ _
      rw [hsum_rel, hspec0.2.2 hne, mul_zero]
  refine ⟨dualCInf, fun k => by rw [hdual_range k]; exact F.D_small k,
    fun k₁ k₂ => by rw [hdual_range k₁]; exact hD_disj_bdy k₁ k₂,
    fun k x v => by
      dsimp only [dualCInf]; split_ifs
      · exact cinfFramedSphere_reverseOrient_bijective_fderiv (g₀ k) (hg₀_bij k) x v
      · exact hg₀_bij k x v,
    by
      have hEq : (fun k : χ => Set.range (discCInf k).framing ∪ Set.range (dualCInf k).framing) =
          fun k : χ => Set.range (discCInf k).framing ∪ Set.range (D k).framing :=
        funext fun k => by rw [hdual_range k]
      rw [hEq]; exact F.lf_family,
    fun k₁ k₂ => (hdisc_dual_all k₁ k₂).choose,
    fun k₁ k₂ => (hdisc_dual_all k₁ k₂).choose_spec.1,
    fun k => ⟨(hdisc_dual_all k k).choose, (hdisc_dual_all k k).choose_spec.2.1 rfl⟩,
    fun k₁ k₂ hne => ⟨(hdisc_dual_all k₁ k₂).choose, (hdisc_dual_all k₁ k₂).choose_spec.2.2 hne⟩,
    ?_, ?_⟩
  · -- `dual_dual` (`k₁ ≠ k₂`)
    intro k₁ k₂ hne
    obtain ⟨hfin0, htr0, hsum0⟩ := hD_D k₁ k₂ hne
    let eR : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2} ≃
        {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (D k₂).core q.2} :=
      { toFun := fun q => ⟨(rotOf k₁ q.1.1, rotOf k₂ q.1.2), by
          show (D k₁).core (rotOf k₁ q.1.1) = (D k₂).core (rotOf k₂ q.1.2)
          rw [← hdual_core k₁, ← hdual_core k₂]; exact q.2⟩
        invFun := fun q => ⟨((rotOf k₁).symm q.1.1, (rotOf k₂).symm q.1.2), by
          show (dualCInf k₁).core ((rotOf k₁).symm q.1.1) = (dualCInf k₂).core ((rotOf k₂).symm q.1.2)
          rw [hdual_core k₁, hdual_core k₂, (rotOf k₁).apply_symm_apply, (rotOf k₂).apply_symm_apply]; exact q.2⟩
        left_inv := fun q => Subtype.ext (Prod.ext ((rotOf k₁).left_inv q.1.1) ((rotOf k₂).left_inv q.1.2))
        right_inv := fun q => Subtype.ext (Prod.ext ((rotOf k₁).right_inv q.1.1) ((rotOf k₂).right_inv q.1.2)) }
    have hfin1 : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite := by
      letI : Fintype {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (D k₂).core q.2} := hfin0.fintype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ eR.symm)
    refine ⟨hfin1, fun q hq => ?_, ?_⟩
    · rw [hdual_sign_both k₁ k₂ q.1 q.2 hq]
      exact mul_ne_zero (mul_ne_zero (hsgn_ne k₁) (hsgn_ne k₂))
        (htr0 (rotOf k₁ q.1, rotOf k₂ q.2) (by rw [← hdual_core k₁, ← hdual_core k₂]; exact hq))
    · letI : Fintype {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2} := hfin1.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (D k₂).core q.2} := hfin0.fintype
      have hrel : (∑ q : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2},
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1.1)
              (sphereLocalCoreMap4D (dualCInf k₂) q.1.2)
              (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
          (sgnOf k₁ * sgnOf k₂) * (∑ q : {q : SphereS2 × SphereS2 | (D k₁).core q.1 = (D k₂).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k₁) q.1.1)
              (annularSphereLocalCoreMap4D (D k₂) q.1.2)
              (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv eR _ _ fun q => hdual_sign_both k₁ k₂ q.1.1 q.1.2 q.2
      rw [hrel, hsum0, mul_zero]
  · -- `dual_self`
    intro k
    obtain ⟨hfin0, htr0, hsum0⟩ := hD_self k
    let eR : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2} ≃
        {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (D k).core q.1 = (D k).core q.2} :=
      { toFun := fun q => ⟨(rotOf k q.1.1, rotOf k q.1.2),
          fun h => q.2.1 ((rotOf k).injective h), by rw [← hdual_core k, ← hdual_core k]; exact q.2.2⟩
        invFun := fun q => ⟨((rotOf k).symm q.1.1, (rotOf k).symm q.1.2),
          fun h => q.2.1 ((rotOf k).symm.injective h), by
            rw [hdual_core k, hdual_core k, (rotOf k).apply_symm_apply, (rotOf k).apply_symm_apply]; exact q.2.2⟩
        left_inv := fun q => Subtype.ext (Prod.ext ((rotOf k).left_inv q.1.1) ((rotOf k).left_inv q.1.2))
        right_inv := fun q => Subtype.ext (Prod.ext ((rotOf k).right_inv q.1.1) ((rotOf k).right_inv q.1.2)) }
    have hfin1 : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2}.Finite := by
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (D k).core q.1 = (D k).core q.2} := hfin0.fintype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ eR.symm)
    refine ⟨hfin1, fun q hne hq => ?_, ?_⟩
    · rw [hdual_sign_both k k q.1 q.2 hq]
      exact mul_ne_zero (mul_ne_zero (hsgn_ne k) (hsgn_ne k))
        (htr0 (rotOf k q.1, rotOf k q.2) (fun h => hne ((rotOf k).injective h))
          (by rw [← hdual_core k, ← hdual_core k]; exact hq))
    · letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2} := hfin1.fintype
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (D k).core q.1 = (D k).core q.2} := hfin0.fintype
      have hrel : (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2},
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1.1)
              (sphereLocalCoreMap4D (dualCInf k) q.1.2)
              (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
          (sgnOf k * sgnOf k) * (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (D k).core q.1 = (D k).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D k) q.1.1)
              (annularSphereLocalCoreMap4D (D k) q.1.2)
              (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv eR _ _ fun q => hdual_sign_both k k q.1.1 q.1.2 q.2.2
      rw [hrel, hsum0, mul_zero]


end Poincare4DModern.Outer
