/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H1_BranchGeometryFromLocalWallCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Root Integration Module 05 (`SwRootWire_05`): Fiber-Image Real-Wall & Convex-Exit Adapter (`GPT-V3B-38`)

Operationalizes the `GPT-V3B-38` (`FiberImageAudit.lean`) relaxation together with `Sub24Seal_03`
convex ray-exit directly into compiled `SwRootWire_04` → `Poincare4DModern.Core.hP1A_v3`:

1. **`swRootWire_ball_minus_convex_joinedIn`**: for any `0 ≤ d < D` and any convex bad set
   `W ⊆ closedBall c d`, `ball c D \ W` is path-connected (`JoinedIn`), removing all manual
   `hLocal`/`hExit` obligations.
2. **`swRootWire_signed_scaled_normal_parameter`**: shows `(s * (ε * v.1 0), ε * v.1 1) ∈ ClosedD2`
   for `s ∈ {1, -1}` and `0 ≤ ε ≤ 1`, letting `SwBBPush_03` / `SwFPatch_01` / `SwAlphaBody_04`
   preserve normal scaling and reflection with zero parameter realignment.
3. **`swRootWire_stagePaths_of_signed_fiber_images`** & **`swRootWire_stagePaths_of_convex_signed_fiber_images`**:
   derive all 4 fields of `CdxAstraV3BStagePaths st (v6StepDKbB Qv)` from pointwise fiber-image
   inclusion `∀ v : ClosedD2, ∃ n : ClosedD2, st.baseMap (u, v) = swCaseAAltRealWallChart ... n`
   (no `n = v` required, and with `hConvex` no `hLocal`/`hExit` required!).
4. **`swRootWire_hP1A_v3_of_convexFiberImageSupply`**: wires `SwRootWireConvexFiberImageSupply`
   directly into compiled `SwRootWire_04.swRootWire_hP1A_v3_of_enriched_v3b_supply` → untouched
   frozen `Poincare4DModern.Core.hP1A_v3`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ConvexComplementPath

/-- Every point `z ∈ ball c D` with `a ≤ ‖z - c‖` (`0 < a < D`) connects radially inside
`{w | a ≤ ‖w - c‖ ∧ ‖w - c‖ < D}` to a point on `sphere c a`. -/
private lemma swRootWire_radial_to_sphere
    (c : Euc 2) {a D : ℝ} (ha0 : 0 < a) (haD : a < D)
    {z : Euc 2} (hzD : ‖z - c‖ < D) (hza : a ≤ ‖z - c‖) :
    ∃ z' ∈ sphere c a, JoinedIn {w : Euc 2 | a ≤ ‖w - c‖ ∧ ‖w - c‖ < D} z z' := by
  let w : Euc 2 := z - c
  have hw0 : 0 < ‖w‖ := ha0.trans_le hza
  let k : ℝ := a / ‖w‖
  have hk0 : 0 < k := div_pos ha0 hw0
  have hka : k * ‖w‖ = a := div_mul_cancel₀ a hw0.ne'
  let z' : Euc 2 := c + k • w
  have hz's : z' ∈ sphere c a := by
    rw [mem_sphere, dist_eq_norm]
    change ‖c + k • w - c‖ = a
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk0.le, hka]
  let α : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) * k
  have hα_cont : Continuous α :=
    (continuous_const.sub continuous_subtype_val).add (continuous_subtype_val.mul continuous_const)
  let f : unitInterval → Euc 2 := fun t => c + α t • w
  have hf_cont : Continuous f := continuous_const.add (hα_cont.smul continuous_const)
  have hf0 : f 0 = z := by
    change c + ((1 - (0 : ℝ)) + (0 : ℝ) * k) • (z - c) = z
    simp
  have hf1 : f 1 = z' := by
    change c + ((1 - (1 : ℝ)) + (1 : ℝ) * k) • w = c + k • w
    simp
  refine ⟨z', hz's, ⟨⟨⟨f, hf_cont⟩, hf0, hf1⟩, fun t => ?_⟩⟩
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hα_pos : 0 < α t := by
    dsimp only [α]
    rcases eq_or_lt_of_le ht1 with ht | ht
    · rw [ht]; linarith
    · linarith [mul_nonneg ht0 hk0.le]
  have hnorm : ‖f t - c‖ = (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * a := by
    change ‖c + α t • w - c‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le]
    dsimp only [α]
    rw [add_mul, mul_assoc, hka]
  constructor
  · change a ≤ ‖f t - c‖
    rw [hnorm]; nlinarith
  · change ‖f t - c‖ < D
    rw [hnorm]
    by_cases h1 : (t : ℝ) = 1
    · rw [h1]; linarith
    · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne ht1 h1
      have hpos : 0 < (1 - (t : ℝ)) * (D - ‖w‖) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hzD)
      have hnonneg : 0 ≤ (t : ℝ) * (D - a) := mul_nonneg ht0 (sub_nonneg.mpr haD.le)
      linarith

/-- For any `0 ≤ d < D` and any convex `W ⊆ closedBall c d`, the complement `ball c D \ W` is
path-connected (`JoinedIn`). Works for any `d ≥ 0`, including `d = 0` and `W = ∅`. -/
theorem swRootWire_ball_minus_convex_joinedIn
    (c : Euc 2) {d D : ℝ} (hd : 0 ≤ d) (hD : d < D)
    {W : Set (Euc 2)} (hW_sub : W ⊆ closedBall c d) (hW_conv : Convex ℝ W)
    {x y : Euc 2} (hx : x ∈ ball c D \ W) (hy : y ∈ ball c D \ W) :
    JoinedIn (ball c D \ W) x y := by
  let a : ℝ := (d + D) / 2
  let R : ℝ := (a + D) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have hda : d < a := by dsimp only [a]; linarith
  have haR : a < R := by dsimp only [R, a]; linarith
  have hRD : R < D := by dsimp only [R, a]; linarith
  have haD : a < D := haR.trans hRD
  have hRing_sub : {w : Euc 2 | a ≤ ‖w - c‖ ∧ ‖w - c‖ < D} ⊆ ball c D \ W := by
    rintro w ⟨hwa, hwD⟩
    refine ⟨mem_ball.mpr (by rwa [dist_eq_norm]), fun hwW => ?_⟩
    have hwd : ‖w - c‖ ≤ d := by simpa [mem_closedBall, dist_eq_norm] using hW_sub hwW
    linarith
  have toSphere : ∀ z ∈ ball c D \ W, ∃ z' ∈ sphere c a, JoinedIn (ball c D \ W) z z' := by
    intro z hz
    have hzD : ‖z - c‖ < D := by simpa [mem_ball, dist_eq_norm] using hz.1
    by_cases hza : a ≤ ‖z - c‖
    · obtain ⟨z', hz's, hJ⟩ := swRootWire_radial_to_sphere c ha0 haD hzD hza
      exact ⟨z', hz's, hJ.mono hRing_sub⟩
    · have hz_in : z ∈ closedBall c a :=
        mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)
      obtain ⟨z_ex, γ, hγ0, hγ1, hgt, hleR, hγok⟩ :=
        sub24Seal_convexPatch_rayExit ha0 haR hW_conv hz_in hz.2
      have hJ1 : JoinedIn (ball c D \ W) z z_ex :=
        ⟨⟨γ, hγ0, hγ1⟩, fun t =>
          ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact (hγok t).1.trans_lt hRD), (hγok t).2⟩⟩
      obtain ⟨z', hz's, hJ2⟩ :=
        swRootWire_radial_to_sphere c ha0 haD (hleR.trans_lt hRD) hgt.le
      exact ⟨z', hz's, hJ1.trans (hJ2.mono hRing_sub)⟩
  obtain ⟨x', hx', hJx⟩ := toSphere x hx
  obtain ⟨y', hy', hJy⟩ := toSphere y hy
  have hRank : 1 < Module.rank ℝ (Euc 2) := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc 2), finrank_euclideanSpace_fin]
    norm_num
  have hMid : JoinedIn (sphere c a) x' y' :=
    (isPathConnected_sphere hRank c ha0.le).joinedIn x' hx' y' hy'
  have hSphere_sub : sphere c a ⊆ ball c D \ W := fun w hw => by
    have hwa : ‖w - c‖ = a := by simpa [mem_sphere, dist_eq_norm] using hw
    exact hRing_sub ⟨hwa.ge, hwa.trans_lt haD⟩
  exact (hJx.trans (hMid.mono hSphere_sub)).trans hJy.symm

/-- Normal-parameter witness for signed/scaled normal reparametrizations `(s * (ε * v₀), ε * v₁)`
(`GPT-V3B-38` `FiberImageAudit.lean:125`, matching `SwBBPush_03` with zero parameter realignment). -/
theorem swRootWire_signed_scaled_normal_parameter
    (v : ClosedD2) (s ε : ℝ) (hs : s = 1 ∨ s = -1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ n : ClosedD2, n.1 0 = s * (ε * v.1 0) ∧ n.1 1 = ε * v.1 1 := by
  let n : Euc 2 := WithLp.toLp 2 ![s * (ε * v.1 0), ε * v.1 1]
  have hsq : ‖n‖ ^ 2 = (ε * ‖v.1‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rcases hs with rfl | rfl <;> simp [n] <;> ring
  have hn : ‖n‖ = ε * ‖v.1‖ := by
    nlinarith [norm_nonneg n, mul_nonneg hε0 (norm_nonneg v.1)]
  have hle : ‖n‖ ≤ 1 := by
    rw [hn]
    calc ε * ‖v.1‖ ≤ 1 * 1 :=
          mul_le_mul hε1 (mem_closedBall_zero_iff.mp v.2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨⟨n, mem_closedBall_zero_iff.mpr hle⟩, rfl, rfl⟩

end ConvexComplementPath

section FiberImageStagePaths

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **`GPT-V3B-38` Fiber-Image Real-Wall `CdxAstraV3BStagePaths` Adapter**:
Only requires each physical normal fiber point `v : ClosedD2` to map into the same base-point
signed-wall chart fiber (`∃ n : ClosedD2`, NO `n = v` required!), preserving the original stage `st`
and full-width `v6StepDKbB Qv`. -/
theorem swRootWire_stagePaths_of_signed_fiber_images
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    {L : Set M} {b : FramedDiskBoundary M L} (st : SmoothModelSurfaceStage4D b)
    {m : ℕ} (c : Fin m → Euc 2) (d D : Fin m → ℝ) (W : Fin m → Set (Euc 2))
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hWall : ∀ i, W i ⊆ closedBall (c i) (d i))
    (hInner : ∀ i, ∀ u ∈ W i, ‖u‖ < (3 / 4 : ℝ))
    (hLocal : ∀ i, ∀ x ∈ ball (c i) (D i) \ W i, ∀ y ∈ ball (c i) (D i) \ W i,
      JoinedIn (ball (c i) (D i) \ W i) x y)
    (hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (l : Fin m → Qv.Q.S.κ) (θ θ₀ e : Fin m → ℝ) (ru w : Fin m → Euc 2 → ℝ)
    (hθ : ∀ i, |θ i| ≤ 3 / 4) (he : ∀ i, |e i| ≤ 1 / 4)
    (hBounds : ∀ i u, u ∈ closedBall (c i) (d i) →
      0 < ru i u ∧ ru i u ≤ 3 / 2 ∧ |w i u| ≤ 2)
    (hFoot : ∀ i u, u ∈ closedBall (c i) (d i) →
      (u ∈ W i ↔ ru i u = 1 ∧ w i u ^ 2 + Real.sin (θ i) ^ 2 ≤ 1))
    (hImage : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) = swCaseAAltRealWallChart Qv (l i)
        (θ i) (θ₀ i) (e i) (WithLp.toLp 2 ![ru i u, w i u, n.1 0, n.1 1]))
    (hOutside : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
      (∀ i, u ∉ closedBall (c i) (d i)) → ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  classical
  apply cdxAstraV3B_stagePaths_of_local_wall_charts st c d D W hd hD hRoom hSep hWall hInner hLocal hTor
  intro u hu hp v
  have onPatch (i : Fin m) (hi : u ∈ closedBall (c i) (d i)) :
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔ u ∈ W i := by
    obtain ⟨n, hn⟩ := hImage i u hi v
    obtain ⟨hr, hr', hw⟩ := hBounds i u hi
    rw [hn]
    exact (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner (l i)
      (hθ i) (he i) hr hr' hw n).trans (hFoot i u hi).symm
  constructor
  · intro h
    by_cases hin : ∃ i, u ∈ closedBall (c i) (d i)
    · obtain ⟨i, hi⟩ := hin
      exact mem_iUnion.mpr ⟨i, (onPatch i hi).mp h⟩
    · exact False.elim (hOutside u hu hp (fun i hi => hin ⟨i, hi⟩) v h)
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact (onPatch i (hWall i hi)).mpr hi

/-- **Convex Fiber-Image Real-Wall `CdxAstraV3BStagePaths` Adapter**:
Eliminates BOTH `n = v` normal alignment (`GPT-V3B-38`) AND manual `hLocal`/`hExit` construction
(via `swRootWire_ball_minus_convex_joinedIn`). -/
theorem swRootWire_stagePaths_of_convex_signed_fiber_images
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    {L : Set M} {b : FramedDiskBoundary M L} (st : SmoothModelSurfaceStage4D b)
    {m : ℕ} (c : Fin m → Euc 2) (d D : Fin m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hInner : ∀ i u, u ∈ closedBall (c i) (d i) → ‖u‖ < (3 / 4 : ℝ))
    (hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (l : Fin m → Qv.Q.S.κ) (θ θ₀ e : Fin m → ℝ) (ru w : Fin m → Euc 2 → ℝ)
    (hθ : ∀ i, |θ i| ≤ 3 / 4) (he : ∀ i, |e i| ≤ 1 / 4)
    (hBounds : ∀ i u, u ∈ closedBall (c i) (d i) →
      0 < ru i u ∧ ru i u ≤ 3 / 2 ∧ |w i u| ≤ 2)
    (hConvex : ∀ i, Convex ℝ
      {u : Euc 2 | u ∈ closedBall (c i) (d i) ∧ ru i u = 1 ∧ w i u ^ 2 + Real.sin (θ i) ^ 2 ≤ 1})
    (hImage : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) = swCaseAAltRealWallChart Qv (l i)
        (θ i) (θ₀ i) (e i) (WithLp.toLp 2 ![ru i u, w i u, n.1 0, n.1 1]))
    (hOutside : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
      (∀ i, u ∉ closedBall (c i) (d i)) → ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  let W : Fin m → Set (Euc 2) := fun i =>
    {u : Euc 2 | u ∈ closedBall (c i) (d i) ∧ ru i u = 1 ∧ w i u ^ 2 + Real.sin (θ i) ^ 2 ≤ 1}
  exact swRootWire_stagePaths_of_signed_fiber_images Qv hLift hCorner st c d D W hd hD hRoom hSep
    (fun _ _ hu => hu.1) (fun i u hu => hInner i u hu.1)
    (fun i _ hx _ hy => swRootWire_ball_minus_convex_joinedIn (c i) (hd i) (hD i)
      (by exact fun _ hu => hu.1) (hConvex i) hx hy)
    hTor l θ θ₀ e ru w hθ he hBounds (fun i u hu => ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩)
    hImage hOutside

/-- Bundled per-stage certificate for `swRootWire_stagePaths_of_convex_signed_fiber_images`. -/
structure SwRootWireConvexFiberImagePatches
    (Qv : P1APreparedStage3Output_v5 η P) {L : Set M} {b : FramedDiskBoundary M L}
    (st : SmoothModelSurfaceStage4D b) where
  m : ℕ
  c : Fin m → Euc 2
  d : Fin m → ℝ
  D : Fin m → ℝ
  hd : ∀ i, 0 ≤ d i
  hD : ∀ i, d i < D i
  hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus
  hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j))
  hInner : ∀ i u, u ∈ closedBall (c i) (d i) → ‖u‖ < (3 / 4 : ℝ)
  hTor : ∀ j, Disjoint (st.torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv)
  l : Fin m → Qv.Q.S.κ
  θ : Fin m → ℝ
  θ₀ : Fin m → ℝ
  e : Fin m → ℝ
  ru : Fin m → Euc 2 → ℝ
  w : Fin m → Euc 2 → ℝ
  hθ : ∀ i, |θ i| ≤ 3 / 4
  he : ∀ i, |e i| ≤ 1 / 4
  hBounds : ∀ i u, u ∈ closedBall (c i) (d i) → 0 < ru i u ∧ ru i u ≤ 3 / 2 ∧ |w i u| ≤ 2
  hConvex : ∀ i, Convex ℝ
    {u : Euc 2 | u ∈ closedBall (c i) (d i) ∧ ru i u = 1 ∧ w i u ^ 2 + Real.sin (θ i) ^ 2 ≤ 1}
  hImage : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2, ∃ n : ClosedD2,
    st.baseMap (euc2ProdToEuc4 (u, v.1)) = swCaseAAltRealWallChart Qv (l i)
      (θ i) (θ₀ i) (e i) (WithLp.toLp 2 ![ru i u, w i u, n.1 0, n.1 1])
  hOutside : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
    (∀ i, u ∉ closedBall (c i) (d i)) → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv

end FiberImageStagePaths

/-- Enriched convex fiber-image supply (weakest real-wall contract: neither `n = v` nor manual
`hLocal`/`hExit` required, and `SwM1DonorSepExtra sep` provided unconditionally). -/
def SwRootWireConvexFiberImageSupply : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        SwM1DonorSepExtra sep →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) ∧
          ∀ x : CdxAstraV3B.Label S1,
            Nonempty (SwRootWireConvexFiberImagePatches Qv (CdxAstraV3B.grope S2_r1 x).stage)

/-- Direct reduction of `SwRootWireConvexFiberImageSupply` to `SwRootWireEnrichedV3BControlledSupply`. -/
theorem swRootWire_enriched_v3b_supply_of_convexFiberImageSupply
    (hSupply : SwRootWireConvexFiberImageSupply) :
    SwRootWireEnrichedV3BControlledSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra
  obtain ⟨S2, hW, hPatch⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
  refine ⟨S2, hW, fun x => ?_⟩
  obtain ⟨J⟩ := hPatch x
  exact swRootWire_stagePaths_of_convex_signed_fiber_images Qv hLift
    hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (CdxAstraV3B.grope S2 x).stage
    J.c J.d J.D J.hd J.hD J.hRoom J.hSep J.hInner J.hTor J.l J.θ J.θ₀ J.e J.ru J.w
    J.hθ J.he J.hBounds J.hConvex J.hImage J.hOutside

/-- **Direct Endgame Root Bridge (`swRootWire_hP1A_v3_of_convexFiberImageSupply`)**:
Closes untouched frozen `Poincare4DModern.Core.hP1A_v3` from `SwRootWireConvexFiberImageSupply`. -/
theorem swRootWire_hP1A_v3_of_convexFiberImageSupply
    (hSupply : SwRootWireConvexFiberImageSupply) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply
    (swRootWire_enriched_v3b_supply_of_convexFiberImageSupply hSupply)

#print axioms swRootWire_ball_minus_convex_joinedIn
#print axioms swRootWire_signed_scaled_normal_parameter
#print axioms swRootWire_stagePaths_of_signed_fiber_images
#print axioms swRootWire_stagePaths_of_convex_signed_fiber_images
#print axioms swRootWire_enriched_v3b_supply_of_convexFiberImageSupply
#print axioms swRootWire_hP1A_v3_of_convexFiberImageSupply

end Poincare4DModern.Core
