import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03_CloseEnrichedV3BSupplyToHP1A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H1_BranchGeometryFromLocalWallCharts4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01B_GuardedExitPathClear4D

/-!
# Signed fiber image certificates

A sufficient real-wall certificate need not identify the original full normal
parameter with the chart parameter. Inclusion in the indicated signed chart
fiber is enough for the full-width obstacle equivalence, including when the
physical framing has been thinned or sign-reversed. Only the bad footprint
must lie inside the inner collar. This relaxation uses the source-local
chart membership test, not a global ambient postcomposition.

The independent read-only FiberImageAudit identified the image-inclusion
relaxation; here convex footprints discharge local path existence as well.
This remains a conditional Stage-2 certificate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ConvexRoom

/-- A convex obstacle enclosed strictly inside an open disk does not
disconnect that disk. The proof chooses an intermediate circle enclosing
both points and the obstacle, then uses two ray exits and a circular arc. -/
theorem cdxSolUltra_convexRoom_joinedIn
    {c : Euc 2} {d D : ℝ} {W : Set (Euc 2)}
    (hd : 0 ≤ d) (hD : d < D) (hconv : Convex ℝ W)
    (hsub : W ⊆ closedBall c d)
    {x y : Euc 2} (hx : x ∈ ball c D \ W) (hy : y ∈ ball c D \ W) :
    JoinedIn (ball c D \ W) x y := by
  let R : ℝ := (max d (max (dist x c) (dist y c)) + D) / 2
  have hmax : max d (max (dist x c) (dist y c)) < D :=
    max_lt hD (max_lt (mem_ball.mp hx.1) (mem_ball.mp hy.1))
  have hdr : d < R := by
    dsimp only [R]
    linarith [le_max_left d (max (dist x c) (dist y c))]
  have hrD : R < D := by dsimp only [R]; linarith
  have hxR : x ∈ ball c R := by
    apply mem_ball.mpr
    dsimp only [R]
    linarith [le_max_left (dist x c) (dist y c),
      le_max_right d (max (dist x c) (dist y c))]
  have hyR : y ∈ ball c R := by
    apply mem_ball.mpr
    dsimp only [R]
    linarith [le_max_right (dist x c) (dist y c),
      le_max_right d (max (dist x c) (dist y c))]
  obtain ⟨a, ha, hxa⟩ := swMultiGlue_convex_ray_exit c hconv hxR hx.2
  obtain ⟨b, hb, hyb⟩ := swMultiGlue_convex_ray_exit c hconv hyR hy.2
  have hsphere : sphere c R ⊆ ball c D \ W := by
    intro z hz
    refine ⟨(closedBall_subset_ball hrD) (sphere_subset_closedBall hz), ?_⟩
    intro h
    have hle := mem_closedBall.mp (hsub h)
    rw [mem_sphere.mp hz] at hle
    exact (not_le_of_gt hdr) hle
  have hroom : closedBall c R \ W ⊆ ball c D \ W :=
    fun _ hz => ⟨closedBall_subset_ball hrD hz.1, hz.2⟩
  exact ((hxa.mono hroom).trans
    ((swMultiGlue_sphere_arc_joinedIn c (lt_of_le_of_lt hd hdr) ha hb).mono hsphere)).trans
    (hyb.mono hroom).symm

end ConvexRoom

section Images

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {K' : Set M} {b : FramedDiskBoundary M K'}

/-- Full-width image certificate with convex bad footprints. -/
structure CdxSolUltraSignedFiberImages
    (Qv : P1APreparedStage3Output_v5 η P) (st : SmoothModelSurfaceStage4D b) where
  n : ℕ
  c : Fin n → Euc 2
  d : Fin n → ℝ
  D : Fin n → ℝ
  hd : ∀ i, 0 ≤ d i
  hD : ∀ i, d i < D i
  hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus
  hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j))
  hTor_clear : ∀ j : Fin st.toThickened.genus,
    Disjoint (st.torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv)
  hOutside_full : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
    (∀ i, u ∉ closedBall (c i) (d i)) →
    ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv
  l_of : Fin n → Qv.Q.S.κ
  θ_of : Fin n → ℝ
  θ₀_of : Fin n → ℝ
  e_of : Fin n → ℝ
  hθ_of : ∀ i, |θ_of i| ≤ 3 / 4
  he_of : ∀ i, |e_of i| ≤ 1 / 4
  ru_of : Fin n → Euc 2 → ℝ
  w_of : Fin n → Euc 2 → ℝ
  hru_pos : ∀ i u, u ∈ closedBall (c i) (d i) → 0 < ru_of i u
  hru_le : ∀ i u, u ∈ closedBall (c i) (d i) → ru_of i u ≤ 3 / 2
  hw_le : ∀ i u, u ∈ closedBall (c i) (d i) → |w_of i u| ≤ 2
  hPatch_image : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2, ∃ z : ClosedD2,
    st.baseMap (euc2ProdToEuc4 (u, v.1)) =
      swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
        (WithLp.toLp 2 ![ru_of i u, w_of i u, z.1 0, z.1 1])
  hConvex : ∀ i, Convex ℝ
    {u | u ∈ closedBall (c i) (d i) ∧
      ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}

  hInner : ∀ i u, u ∈ closedBall (c i) (d i) →
    (ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1) → ‖u‖ < (3 / 4 : ℝ)

/-- The prior rigid certificate is a special case. -/
def cdxSolUltra_signedFiberImages_of_exact
    {st : SmoothModelSurfaceStage4D b}
    (J : CdxSolUltraConvexRealPatches Qv st) : CdxSolUltraSignedFiberImages Qv st where
  n := J.n
  c := J.c
  d := J.d
  D := J.D
  hd := J.hd
  hD := J.hD
  hRoom := J.hRoom
  hSep := J.hSep
  hTor_clear := J.hTor_clear
  hOutside_full := J.hOutside_full
  l_of := J.l_of
  θ_of := J.θ_of
  θ₀_of := J.θ₀_of
  e_of := J.e_of
  hθ_of := J.hθ_of
  he_of := J.he_of
  ru_of := J.ru_of
  w_of := J.w_of
  hru_pos := J.hru_pos
  hru_le := J.hru_le
  hw_le := J.hw_le
  hPatch_image := fun i u hu v => ⟨v, J.hPatch_realChart i u hu v⟩
  hConvex := J.hConvex
  hInner := fun i u hu _ => J.hIn34 i u hu

/-- The sign and contraction of a normal disk used by local re-framing
still lands in the very same model closed disk. -/
theorem cdxSolUltra_signed_scaled_normal_parameter (v : ClosedD2) (s ε : ℝ)
    (hs : s = 1 ∨ s = -1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ z : ClosedD2, z.1 0 = s * (ε * v.1 0) ∧ z.1 1 = ε * v.1 1 := by
  let z : Euc 2 := WithLp.toLp 2 ![s * (ε * v.1 0), ε * v.1 1]
  have hsq : ‖z‖ ^ 2 = (ε * ‖v.1‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rcases hs with rfl | rfl <;> simp [z] <;> ring
  have hz : ‖z‖ = ε * ‖v.1‖ := by
    nlinarith [norm_nonneg z, mul_nonneg hε0 (norm_nonneg v.1)]
  have hle : ‖z‖ ≤ 1 := by
    rw [hz]
    calc ε * ‖v.1‖ ≤ 1 * 1 :=
      mul_le_mul hε1 (mem_closedBall_zero_iff.mp v.2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨⟨z, mem_closedBall_zero_iff.mpr hle⟩, rfl, rfl⟩

/-- When a local normal re-frame uses a signed contraction, its full
physical closed fiber satisfies the signed chart image test. This
specialization is independent of continuity or injectivity of the
normal-coordinate witness; regularity belongs to the actual stage. -/
theorem cdxSolUltra_signedFiberImages_wall_iff_of_scaled
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {st : SmoothModelSurfaceStage4D b} (u : Euc 2) (l : Qv.Q.S.κ)
    {θ θ₀ e ru w s ε : ℝ} (hθ : |θ| ≤ 3 / 4) (he : |e| ≤ 1 / 4)
    (hr : 0 < ru) (hrle : ru ≤ 3 / 2) (hw : |w| ≤ 2)
    (hs : s = 1 ∨ s = -1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hPatch : ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) =
      swCaseAAltRealWallChart Qv l θ θ₀ e
        (WithLp.toLp 2 ![ru, w, s * (ε * v.1 0), ε * v.1 1]))
    (v : ClosedD2) :
    st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
      ru = 1 ∧ w ^ 2 + Real.sin θ ^ 2 ≤ 1 := by
  obtain ⟨z, hz0, hz1⟩ := cdxSolUltra_signed_scaled_normal_parameter v s ε hs hε0 hε1
  rw [hPatch v, ← hz0, ← hz1]
  exact swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff
    Qv hLift hCorner_pw l hθ he hr hrle hw z

/-- Full closed-disk membership is uniform over every physical fiber,
even though the chart-coordinate normal parameter can depend on both
the base point and the original normal parameter. -/
theorem cdxSolUltra_signedFiberImages_wall_iff
    {st : SmoothModelSurfaceStage4D b}
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (J : CdxSolUltraSignedFiberImages Qv st)
    (u : Euc 2) (hu : ‖u‖ < 1)
    (hp : ∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖)
    (v : ClosedD2) :
    st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
      u ∈ ⋃ i : Fin J.n, {w | w ∈ closedBall (J.c i) (J.d i) ∧
        J.ru_of i w = 1 ∧ J.w_of i w ^ 2 + Real.sin (J.θ_of i) ^ 2 ≤ 1} := by
  have onPatch (i : Fin J.n) (hi : u ∈ closedBall (J.c i) (J.d i)) :
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        J.ru_of i u = 1 ∧ J.w_of i u ^ 2 + Real.sin (J.θ_of i) ^ 2 ≤ 1 := by
    obtain ⟨z, hz⟩ := J.hPatch_image i u hi v
    rw [hz]
    exact swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff
      Qv hLift hCorner_pw (J.l_of i) (J.hθ_of i) (J.he_of i)
      (J.hru_pos i u hi) (J.hru_le i u hi) (J.hw_le i u hi) z
  constructor
  · intro h
    by_cases hin : ∃ i, u ∈ closedBall (J.c i) (J.d i)
    · obtain ⟨i, hi⟩ := hin
      exact mem_iUnion.mpr ⟨i, hi, (onPatch i hi).mp h⟩
    · exact False.elim (J.hOutside_full u hu hp (fun i hi => hin ⟨i, hi⟩) v h)
  · intro h
    obtain ⟨i, hi, hbad⟩ := mem_iUnion.mp h
    exact (onPatch i hi).mpr hbad

/-- All four StagePaths conditions follow on the actual Stage-2 branch,
using convex room connectivity, without any exit-path premise. -/
theorem cdxSolUltra_stagePaths_of_signedFiberImages
    {st : SmoothModelSurfaceStage4D b}
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (J : CdxSolUltraSignedFiberImages Qv st) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) := by
  let W : Fin J.n → Set (Euc 2) := fun i =>
    {u | u ∈ closedBall (J.c i) (J.d i) ∧
      J.ru_of i u = 1 ∧ J.w_of i u ^ 2 + Real.sin (J.θ_of i) ^ 2 ≤ 1}
  refine cdxAstraV3B_stagePaths_of_local_wall_charts st J.c J.d J.D W
    J.hd J.hD J.hRoom J.hSep (fun i _ h => h.1)
    (fun i u h => J.hInner i u h.1 h.2) ?_ J.hTor_clear ?_
  · intro i x hx y hy
    exact cdxSolUltra_convexRoom_joinedIn (J.hd i) (J.hD i) (J.hConvex i)
      (fun _ h => h.1) hx hy
  · exact cdxSolUltra_signedFiberImages_wall_iff hLift hCorner_pw J

end Images

/-- A precise remaining sufficient supply: actual Stage-2 handoffs
carrying both the round-one witness and the real-patch data. This
statement does not assert that such handoffs have been constructed. -/
def CdxSolUltraSignedFiberImageSupply : Prop :=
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
            Nonempty (CdxSolUltraSignedFiberImages Qv (CdxAstraV3B.grope S2_r1 x).stage)

/-- Any provider of the previous literal patches is a provider of the
relaxed signed-fiber certificates, on the very same witness and stages. -/
theorem cdxSolUltra_signedFiberImageSupply_of_exact
    (hSupply : CdxSolUltraConvexRealPatchSupply) :
    CdxSolUltraSignedFiberImageSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra
  obtain ⟨S2, hW, hPatch⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
  refine ⟨S2, hW, ?_⟩
  intro x
  obtain ⟨J⟩ := hPatch x
  exact ⟨cdxSolUltra_signedFiberImages_of_exact J⟩

theorem cdxSolUltra_enriched_v3b_supply_of_signedFiberImageSupply
    (hSupply : CdxSolUltraSignedFiberImageSupply) :
    SwRootWireEnrichedV3BControlledSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra
  obtain ⟨S2, hW, hPatch⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
  refine ⟨S2, hW, ?_⟩
  intro x
  obtain ⟨J⟩ := hPatch x
  exact cdxSolUltra_stagePaths_of_signedFiberImages hLift
    hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint J

theorem cdxSolUltra_hP1A_v3_of_signedFiberImageSupply
    (hSupply : CdxSolUltraSignedFiberImageSupply) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply
    (cdxSolUltra_enriched_v3b_supply_of_signedFiberImageSupply hSupply)

#print axioms cdxSolUltra_convexRoom_joinedIn
#print axioms cdxSolUltra_signedFiberImages_of_exact
#print axioms cdxSolUltra_signed_scaled_normal_parameter
#print axioms cdxSolUltra_signedFiberImages_wall_iff_of_scaled
#print axioms cdxSolUltra_signedFiberImages_wall_iff
#print axioms cdxSolUltra_signedFiberImageSupply_of_exact
#print axioms cdxSolUltra_stagePaths_of_signedFiberImages
#print axioms cdxSolUltra_enriched_v3b_supply_of_signedFiberImageSupply
#print axioms cdxSolUltra_hP1A_v3_of_signedFiberImageSupply

end Poincare4DModern.Core
