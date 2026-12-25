import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_Assemble4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BalancedDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_ExactRootCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 `SwarmL4Seam` — Module 1: Balanced Closed Dual Sphere, Body-Clear Tubing & Framing Adjustment

Builds Item 2A of the Frontier #5 core-surgery seam cleanly on top of the compiled
`OAI_SwarmL4Disk_*` and `OAI_SwarmTower_*` libraries (zero edits to peer/frozen modules,
zero legacy `BodyStages4D` imports):

1. **Section 1 — Balanced Dual Latitude Cap & Closed Dual Sphere Relative to `Q.patch k`**:
   - `l4Seam_spherePatch_compl_nonempty`: proves `(range ι)ᶜ.Nonempty` for every topological
     embedding `ι : C(ClosedD2, SphereS2)` via `exists_spherePatchExteriorFill` + `no_retraction_stdDisk 1`.
   - `l4Seam_balanced_dualLatitude_cap`: upgrades `l4Disk_dualLatitude_genericCap_in_surgeryRoom`
     via `l4Disk_balance_selfInter_by_kinks` to a **balanced** (`discSelfInterSignSum = 0`),
     regular, self-transverse, triple-free dual latitude cap `C_bal` inside `(U \ Z_extra) ∩ interior (N₀ k)`,
     avoiding `OG.obstacleWExt`, `stage1.coreSurface`, `stage2A/B`, foreign bodies, old caps,
     all `E.cap`, all old collars, and any closed `Z_extra` disjoint from `Q.dual k`, preserving
     the exact outer latitude core and recording the exact `2 s (-m)` outer framing twist
     (matching `OAI_SwarmTower_BalancedDual4D`).
   - `l4Seam_balanced_closedDual_sphere`: glues `C_bal.disc.core` with `(Q.dual k).core` on the
     northern polar cap `v3LatitudePlus (Q.hitSphere k) '' closedBall 0 R ⊂ Q.patch k` to produce
     a continuous closed dual sphere `S_bal : C(SphereS2, M)` agreeing identically with `(Q.dual k).core`
     on the polar cap, meeting `(G_W k).stage1.coreSurface` uniquely at `(G_W k).stage1.baseMap (Q.hitBase k, 0)`,
     avoiding all higher stages / foreign bodies / old & V2 caps / old collars / `Z_extra` / `OG.obstacleWExt`,
     and backed by the balanced generic `SmoothCap4D` `C_bal` (`discSelfInterSignSum = 0`).

2. **Section 2 — Parallel Pushoff Slices, Re-Rooted Collar Push Diffeomorphism & Body-Clear Dual Tubing**:
   - `l4Seam_dualParallelSlice`: constructs parallel pushoff caps `C.parallelSlice v₀ δ_v : SmoothCap4D`
     staying strictly inside `range C.disc.framing` (inheriting every obstacle/body/collar clearance).
   - `l4Seam_radialCollarPushDiffeo`: explicit `C^∞` ambient diffeomorphism `Φ : SmoothDiffeo4D M`
     supported in `(G_W k).stage1.baseOpenDom` (fixing all punctures, Stage 2, Stage 3, `OG.b_W k`,
     and `OG.obstacleWExt`) pushing any compact `OG.obstacleWExt`-disjoint Level-4 cap completely
     off the re-rooted outer collar region `{1/2 - δ ≤ ‖(Q.diskReparam k).symm u‖ ≤ 1} × ClosedD2`
     while preserving `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`, and the exact
     Level-4 attaching collar germ (`l4Disk_mapDiffeoRel_preserves_invariants_of_openId`).
   - `l4Seam_tube_cap_into_balancedDual`: wraps `smooth_cap_tube_into_cap` to tube a Level-4 cap
     into a parallel pushoff slice of the balanced dual `C_bal` while preserving the outer collar
     and inheriting all exterior clearances of `C_bal`.

3. **Section 3 — Annulus Winding Number, `C^∞` Angle Lift & `flipV` Orientation Alignment**:
   - `l4Seam_annulus_angleLift_with_winding`: proves unconditionally (via `exists_smooth_angle_lift_of_unit_loop`,
     `exists_smooth_euc2_angle_of_zero_winding`, and `Real.arctan` on a shrunken annulus `{1 - δ < ‖u‖ < 1 + δ}`)
     that any smooth nonvanishing `F : Euc2 → Euc2` on `{d < ‖u‖ < R}` (`0 < d < 1 < R`) admits an integer
     winding number `w : ℤ` and a `C^∞` real lift `θ₀` of the untwisted unit direction on `{d' < ‖u‖ < R'}`.
   - `l4Seam_flipV_positive_det`: aligns `0 < det (normalBlock4D_A8 (fderiv (Φ_inv ∘ D.disc.extMap) (u, 0)))`
     on a connected annulus using `SmoothCap4D.flipV`, preserving `discCoreMap4D`, `dp_open`,
     `transverse`, `no_triple`, and `core_match`.

4. **Section 4 — Quaternion `SO(4)` Nullhomotopy of Even Normal Rotations, Child-Normal Twist Diffeomorphism `T_q`, & Odd Parent-Gauge Cancellation**:
   - `l4Seam_normalRotation_even_nullhomotopic`: explicit unit-quaternion left/right multiplication
     homotopy proving `u ↦ normalRotation (OAIBridge.circlePow (2 * q) u)` is homotopic to `1` in
     `isomorphismLocus complexTwoSpace complexTwoSpace` (`GL⁺(4, ℝ)`) for all `q : ℤ`.
   - `l4Seam_evenTwist_preserves_hasNullFrameLoop`: `HasNullFrameLoop f → HasNullFrameLoop (f ∘ rotateNormal (circlePow (2 * q)))`.
   - `l4Seam_childNormalTwistDiffeo`: global `C^∞` diffeomorphism `T_q` of `Euc4` (with exact smooth
     inverse `T_{-q}`) supported in a small tube around `S¹ × {0}`, fixing the entire child core
     collar `{s = 0, w₂ = 0}` pointwise, preserving `{w₁ = 0}`, and acting as `rotateNormal (circlePow (2 * q))`
     near `S¹ × {0}`.
   - `l4Seam_stage3_parentGauge_oddTwist`: packages `l4Disk_parentGauge_twist_stage3_chart` for
     arbitrary/odd oriented normal transition cancellation on Stage-3 `.second` outlets (spin-free).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Balanced Dual Latitude Cap & Closed Dual Sphere Relative to `Q.patch k` -/

section BalancedDualSphere

/-- The complement of any topological embedding `ClosedD2 ↪ SphereS2` is nonempty
(proved in 15 lines from `exists_spherePatchExteriorFill` + `no_retraction_stdDisk 1`). -/
theorem l4Seam_spherePatch_compl_nonempty
    (ι : C(ClosedD2, SphereS2)) (hι : IsEmbedding ι) :
    (range ι)ᶜ.Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hEmpty
  obtain ⟨F, hFbdy, hFavoid⟩ := exists_spherePatchExteriorFill ι hι
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hBij : Bijective ι := ⟨hι.injective, Set.range_eq_univ.mp hEmpty⟩
  let e : ClosedD2 ≃ₜ SphereS2 :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ι hBij) ι.continuous)
  have he_apply : ∀ u : ClosedD2, e u = ι u := fun _ => rfl
  have hF_norm1 : ∀ x : ClosedD2, ‖((e.symm (F x) : ClosedD2) : Euc2)‖ = 1 := by
    intro x
    have hnot : ((e.symm (F x) : ClosedD2) : Euc2) ∉ OpenD2 := by
      intro hopen
      have hmem : F x ∈ ι '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} :=
        ⟨e.symm (F x), hopen, by rw [← he_apply, e.apply_symm_apply]⟩
      exact Set.disjoint_left.mp hFavoid (mem_range_self x) hmem
    exact le_antisymm (mem_closedBall_zero_iff.mp (e.symm (F x)).2)
      (le_of_not_gt fun hlt => hnot (mem_ball_zero_iff.mpr hlt))
  let r : C(stdDisk 2, stdSphere 1) :=
    ⟨fun x => ⟨(e.symm (F x) : ClosedD2).1, mem_sphere_zero_iff_norm.mpr (hF_norm1 x)⟩,
      (continuous_subtype_val.comp (e.symm.continuous.comp F.continuous)).subtype_mk _⟩
  apply no_retraction_stdDisk 1
  refine ⟨r, fun x => ?_⟩
  apply Subtype.ext
  change (e.symm (F (boundaryS1ToD2 x))).1 = x.1
  have hEq : F (boundaryS1ToD2 x) = e (boundaryS1ToD2 x) := hFbdy x
  rw [hEq, e.symm_apply_apply]
  rfl

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

private lemma l4Seam_sq_norm_euc3 (y : Euc3) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma l4Seam_euc2ProdToEuc4_norm_sq (a b : Euc2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  ring

private lemma l4Seam_compact_capsCarrier (k : OG.κ) :
    IsCompact (G_W k).toEmbeddedCappedGrope4D.capsCarrier := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G := G_W k
  exact (isCompact_iUnion fun j =>
    (isCompact_iUnion fun i => isCompact_range (G.capAA j i).framing.continuous).union
      (isCompact_iUnion fun i => isCompact_range (G.capAB j i).framing.continuous)).union
    (isCompact_iUnion fun j =>
      (isCompact_iUnion fun i => isCompact_range (G.capBA j i).framing.continuous).union
        (isCompact_iUnion fun i => isCompact_range (G.capBB j i).framing.continuous))

private lemma l4Seam_compact_outerCollar (k : OG.κ) :
    IsCompact (range (OG.outerCollar k).collarMap) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  exact isCompact_range (OG.outerCollar k).isEmbedding.continuous

/-- **Balanced Generic Dual Latitude Cap (`l4Seam_balanced_dualLatitude_cap`)**:
Upgrades `l4Disk_dualLatitude_genericCap_in_surgeryRoom` (`swarm_dual_exists_genericLatitude`)
using `l4Disk_balance_selfInter_by_kinks` inside a double-point-free interior ball off all bodies,
caps, collars, `OG.obstacleWExt`, and any extra closed set `Z_extra` disjoint from `Q.dual k`.

Yields a genuine regular, self-transverse, triple-free, **algebraically balanced**
(`discSelfInterSignSum P.orient C_bal.disc = 0`) latitude cap `C_bal` that:
- stays inside `(U \ Z_extra) ∩ interior (N₀ k)`,
- avoids `OG.obstacleWExt`, `(G_W k).stage1.coreSurface`, both higher stages `stage2A/B`,
  all foreign bodies, all old & V2 caps `E.cap`, all old outer collars, and `Z_extra`,
- matches the exact latitude circle `v3LatitudePlus (Q.hitSphere k) (R • z)` of `Q.dual k` on
  `BoundaryS1` and the entire outer core `{1/2 ≤ ‖u‖ ≤ 1}` of `C_lat`, and
- records the exact `2 * frameOrientSign4D * (-m)` outer normal framing twist (matching
  `OAI_SwarmTower_BalancedDual4D`'s boundary-framing law). -/
theorem l4Seam_balanced_dualLatitude_cap
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hlf : LocallyFinite N₀)
    (hOther : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) {U Z_extra : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z_extra)
    (hDU : range (Q.dual k).framing ⊆ U)
    (hDZ : Disjoint (range (Q.dual k).framing) Z_extra) :
    ∃ (R : ℝ) (_ : 0 < R) (b_lat b_bal : FramedDiskBoundary M OG.obstacleWExt)
      (C_lat : SmoothCap4D b_lat) (C_bal : SmoothCap4D b_bal)
      (u₀ : Euc2) (ρ ε_w : ℝ),
      0 < ρ ∧ ‖u₀‖ + ρ < 1 / 2 ∧ 0 < ε_w ∧
      (∀ p : attachingRegion, b_lat.map p =
        (Q.dual k).framing (v3LatitudePlus (Q.hitSphere k) (R • p.1.1.1), p.1.2)) ∧
      (∀ z : BoundaryS1, C_bal.disc.core (boundaryS1ToD2 z) =
        (Q.dual k).core (v3LatitudePlus (Q.hitSphere k) (R • z.1))) ∧
      (∀ u ∈ ClosedD2, ρ ≤ ‖u - u₀‖ → discCoreMap4D C_bal.disc u = discCoreMap4D C_lat.disc u) ∧
      range C_bal.disc.framing ⊆ (U \ Z_extra) ∩ interior (N₀ k) ∧
      Disjoint (range C_bal.disc.framing) OG.obstacleWExt ∧
      Disjoint (range C_bal.disc.framing) (G_W k).stage1.toThickened.coreSurface ∧
      (∀ j, Disjoint (range C_bal.disc.framing) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range C_bal.disc.framing) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range C_bal.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range C_bal.disc.framing) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      (∀ l i, Disjoint (range C_bal.disc.framing) (range (E.cap l i).disc.framing)) ∧
      (∀ l, Disjoint (range C_bal.disc.framing) (range (OG.outerCollar l).collarMap)) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_bal.disc u = discCoreMap4D C_bal.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_bal.disc u = discCoreMap4D C_bal.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_bal.disc) (discCoreMap4D C_bal.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C_bal.disc u = discCoreMap4D C_bal.disc v →
        discCoreMap4D C_bal.disc u = discCoreMap4D C_bal.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient C_bal.disc = 0 ∧
      (∀ z w : ℂ, (1 / 2 : ℝ) ≤ ‖z‖ → ‖w‖ < ε_w →
        C_bal.disc.extMap (complexTwoToEuc4CLE_A8 (z, w)) =
          C_lat.disc.extMap (complexTwoToEuc4CLE_A8
            (z, (OAIBridge.circlePow
              (2 * (frameOrientSign4D P.orient C_lat.disc.extMap *
                (-discSelfInterSignSum P.orient C_lat.disc)))
              (OAI.DifferentialTopology.radialDirection (z - complexToEuc2CLE_A8.symm u₀))).val * w))) := by
  let U' : Set M := U \ Z_extra
  have hU'_open : IsOpen U' := hU.sdiff hZ_closed
  have hDU' : range (Q.dual k).framing ⊆ U' := fun x hx =>
    ⟨hDU hx, fun hz => Set.disjoint_left.mp hDZ hx hz⟩
  obtain ⟨R, hR, b_lat, C_lat, hBdy, hCsub, hCobs, hCroot, hCA, hCB, hCfor, hCcaps, hCE, hCcol,
      hCsign, _, hCtrip⟩ :=
    l4Disk_dualLatitude_genericCap_in_surgeryRoom E hGW hlf hOther k hU'_open hDU'
  -- Build the exact open surgery room `Ω_surg` excluding ALL obstacles, bodies, old/V2 caps, and collars:
  let Foreign : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier
  let AllCaps : Set M := ⋃ l : OG.κ, (G_W l).toEmbeddedCappedGrope4D.capsCarrier
  let AllECaps : Set M := ⋃ j : Σ l : OG.κ, Height2CapIndex (G_W l), range (E.cap j.1 j.2).disc.framing
  let Higher : Set M :=
    (⋃ j, ((G_W k).stage2A j).toThickened.thickening) ∪
    (⋃ j, ((G_W k).stage2B j).toThickened.thickening)
  let Root : Set M := (G_W k).stage1.toThickened.coreSurface
  let Col : Set M := range (OG.outerCollar k).collarMap
  have hForeign_cl : IsClosed Foreign := by
    have hL : LocallyFinite (fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) :=
      hlf.subset (fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW l))
    exact (hL.comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  have hCaps_cl : IsClosed AllCaps := by
    have hL : LocallyFinite (fun l => (G_W l).toEmbeddedCappedGrope4D.capsCarrier) :=
      hlf.subset (fun l => (G_W l).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier.trans (hGW l))
    exact hL.isClosed_iUnion fun l => (l4Seam_compact_capsCarrier (G_W := G_W) l).isClosed
  have hECaps_cl : IsClosed AllECaps := by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (swarm_level4_v2_capFrame_locallyFinite E).isClosed_iUnion
      fun j => (isCompact_range (E.cap j.1 j.2).disc.framing.continuous).isClosed
  have hHigher_cl : IsClosed Higher :=
    ((isCompact_iUnion fun j => ((G_W k).stage2A j).toThickened.isCompact_thickening).union
      (isCompact_iUnion fun j => ((G_W k).stage2B j).toThickened.isCompact_thickening)).isClosed
  have hRoot_cl : IsClosed Root := (G_W k).stage1.toThickened.isCompact_coreSurface.isClosed
  have hCol_cl : IsClosed Col := (l4Seam_compact_outerCollar (OG := OG) k).isClosed
  let Z_all : Set M := OG.obstacleWExt ∪ Root ∪ Higher ∪ Foreign ∪ AllCaps ∪ AllECaps ∪ Col
  have hZall_cl : IsClosed Z_all :=
    (((((OG.isClosed_obstacleWExt.union hRoot_cl).union hHigher_cl).union hForeign_cl).union
      hCaps_cl).union hECaps_cl).union hCol_cl
  let Ω_surg : Set M := (U' ∩ interior (N₀ k)) \ Z_all
  have hΩ_open : IsOpen Ω_surg := (hU'_open.inter isOpen_interior).sdiff hZall_cl
  have hΩ_disjK : Disjoint Ω_surg OG.obstacleWExt :=
    disjoint_left.mpr fun _ hx ho => hx.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ho))))))
  have hC_sub_Ω : range C_lat.disc.core ⊆ Ω_surg := by
    intro x hx
    have hxf : x ∈ range C_lat.disc.framing := C_lat.disc.range_core_subset hx
    refine ⟨hCsub hxf, ?_⟩
    rintro ((((((ho | hr) | hh) | hf) | hc) | he) | hcol)
    · exact disjoint_left.mp hCobs hxf ho
    · exact disjoint_left.mp hCroot hxf hr
    · rcases hh with ha | hb
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ha; exact disjoint_left.mp (hCA j) hxf hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hb; exact disjoint_left.mp (hCB j) hxf hj
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hf; exact disjoint_left.mp (hCfor l.1 l.2.symm) hxf hl
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hc; exact disjoint_left.mp (hCcaps l) hxf hl
    · obtain ⟨j, hj⟩ := mem_iUnion.mp he; exact disjoint_left.mp (hCE j.1 j.2) hxf hj
    · exact disjoint_left.mp (hCcol k) hxf hcol
  -- Convert `C_lat`'s generic properties to `ClosedD2`-element form expected by `l4Disk_balance_selfInter_by_kinks`:
  have hLat_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_lat.disc u = discCoreMap4D C_lat.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv hne hEq
    rw [discCoreMap4D_eq_core C_lat.disc ⟨u, hu⟩, discCoreMap4D_eq_core C_lat.disc ⟨v, hv⟩] at hEq
    exact swarm_latitude_cap_double_open C_lat ⟨u, hu⟩ ⟨v, hv⟩
      (fun h => hne (congrArg Subtype.val h)) hEq
  have hLat_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_lat.disc u = discCoreMap4D C_lat.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C_lat.disc) (discCoreMap4D C_lat.disc) u v := by
    intro u hu v hv hne hEq
    rw [discCoreMap4D_eq_core C_lat.disc ⟨u, hu⟩, discCoreMap4D_eq_core C_lat.disc ⟨v, hv⟩] at hEq
    exact isManifoldTransverseAt_of_sign_ne_zero_A8 P.orient
      (hCsign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h)) hEq)
  have hLat_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C_lat.disc u = discCoreMap4D C_lat.disc v →
      discCoreMap4D C_lat.disc u = discCoreMap4D C_lat.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h1 h2
    rw [discCoreMap4D_eq_core C_lat.disc ⟨u, hu⟩, discCoreMap4D_eq_core C_lat.disc ⟨v, hv⟩] at h1
    rw [discCoreMap4D_eq_core C_lat.disc ⟨u, hu⟩, discCoreMap4D_eq_core C_lat.disc ⟨w, hw⟩] at h2
    by_cases huv : u = v; · exact Or.inl huv
    by_cases huw : u = w; · exact Or.inr (Or.inl huw)
    by_cases hvw : v = w; · exact Or.inr (Or.inr hvw)
    exact (hCtrip ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
      (fun h => huv (congrArg Subtype.val h))
      (fun h => huw (congrArg Subtype.val h))
      (fun h => hvw (congrArg Subtype.val h)) h1 h2).elim
  obtain ⟨u₀, ρ, ε_w, b_bal, C_bal, hρ_pos, hu₀ρ_lt, hεw_pos, hOut, _, hBal_Ω,
      hdp', htr', hnt', hSum', hTw⟩ :=
    l4Disk_balance_selfInter_by_kinks P.orient OG.isClosed_obstacleWExt C_lat
      hLat_dp_open hLat_tr hLat_nt hΩ_open hΩ_disjK hC_sub_Ω isClosed_empty
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      ⟨0, by simp, notMem_empty _⟩
  have hBal_sub : range C_bal.disc.framing ⊆ U' ∩ interior (N₀ k) :=
    hBal_Ω.trans sdiff_subset
  refine ⟨R, hR, b_lat, b_bal, C_lat, C_bal, u₀, ρ, ε_w, hρ_pos, hu₀ρ_lt, hεw_pos,
    hBdy, ?_, hOut, hBal_sub, C_bal.disc.disjoint_K, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hdp', htr', hnt', hSum', hTw⟩
  · intro z
    have hnorm : ‖(boundaryS1ToD2 z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hge : ρ ≤ ‖(boundaryS1ToD2 z : Euc2) - u₀‖ := by
      have htri := norm_sub_norm_le (boundaryS1ToD2 z : Euc2) u₀
      rw [hnorm] at htri
      linarith
    have hEq := hOut (boundaryS1ToD2 z).1 (boundaryS1ToD2 z).2 hge
    rw [discCoreMap4D_eq_core C_bal.disc, discCoreMap4D_eq_core C_lat.disc] at hEq
    rw [hEq]
    let p : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
    have h1 : C_lat.disc.core (boundaryS1ToD2 z) = b_lat.map p := C_lat.disc.agrees_boundary p
    rw [h1, hBdy p]; rfl
  · exact disjoint_left.mpr fun x hx hr => (hBal_Ω hx).2
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr))))))
  · intro j
    exact disjoint_left.mpr fun x hx hj => (hBal_Ω hx).2
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hj⟩)))))))
  · intro j
    exact disjoint_left.mpr fun x hx hj => (hBal_Ω hx).2
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hj⟩)))))))
  · intro l hkl
    exact disjoint_left.mpr fun x hx hl => (hBal_Ω hx).2
      (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hl⟩)))))
  · intro l
    exact disjoint_left.mpr fun x hx hl => (hBal_Ω hx).2
      (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hl⟩))))
  · intro l i
    exact disjoint_left.mpr fun x hx hl => (hBal_Ω hx).2
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, i⟩, hl⟩)))
  · intro l
    by_cases hkl : k = l
    · subst l
      exact disjoint_left.mpr fun x hx hc => (hBal_Ω hx).2 (Or.inr hc)
    · exact (hOther k l hkl).mono_left (hBal_sub.trans (inter_subset_right.trans interior_subset))

private lemma l4Seam_sphereS2HemispherePlus_inj : Injective sphereS2HemispherePlus := by
  intro u v h
  have hstU : 0 < stereoDenom u := by unfold stereoDenom; positivity
  have hstV : 0 < stereoDenom v := by unfold stereoDenom; positivity
  have h1z : ∀ w : Euc2, 1 + sphereS2HemispherePlus w 2 = 2 / stereoDenom w := fun w => by
    change 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2) = 2 / (1 + w 0 ^ 2 + w 1 ^ 2)
    have hst : 1 + w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by positivity
    field_simp [hst]; ring
  have h2eq : 1 + sphereS2HemispherePlus u 2 = 1 + sphereS2HemispherePlus v 2 := by rw [h]
  rw [h1z u, h1z v] at h2eq
  have hst_eq : stereoDenom u = stereoDenom v := by
    have := (div_eq_div_iff hstU.ne' hstV.ne').mp h2eq
    linarith
  ext i; fin_cases i
  · have h0 := congrArg (fun x : Euc3 => x 0) h
    change 2 * u 0 / stereoDenom u = 2 * v 0 / stereoDenom v at h0
    rw [hst_eq] at h0
    have h0' := (div_left_inj' hstV.ne').mp h0
    change u 0 = v 0; linarith
  · have h0 := congrArg (fun x : Euc3 => x 1) h
    change 2 * u 1 / stereoDenom u = 2 * v 1 / stereoDenom v at h0
    rw [hst_eq] at h0
    have h0' := (div_left_inj' hstV.ne').mp h0
    change u 1 = v 1; linarith

/-- **Balanced Closed Dual Sphere Relative to `Q.patch k` (`l4Seam_balanced_closedDual_sphere`)**:
Glues the balanced generic latitude cap `C_bal` (with `discSelfInterSignSum P.orient C_bal.disc = 0`)
to the untouched northern polar cap `(Q.dual k).core` on `v3LatitudePlus (Q.hitSphere k) '' closedBall 0 R`
(strictly inside `Q.patch k`), yielding a continuous closed dual sphere `S_bal : C(SphereS2, M)`
that:
- agrees identically with `(Q.dual k).core` on the polar cap around `Q.hitSphere k`,
- meets `(G_W k).stage1.coreSurface` **uniquely at `(G_W k).stage1.baseMap (Q.hitBase k, 0)`**,
- stays inside `(U \ Z_extra) ∩ interior (N₀ k)`,
- avoids `OG.obstacleWExt`, both higher stages `stage2A/B`, all foreign bodies, all old & V2 caps,
  all old outer collars, and `Z_extra`, and
- is backed by the balanced, regular, self-transverse, triple-free punctured cap `C_bal`
  (`discSelfInterSignSum = 0`). -/
theorem l4Seam_balanced_closedDual_sphere
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hlf : LocallyFinite N₀)
    (hOther : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) {U Z_extra : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z_extra)
    (hDU : range (Q.dual k).framing ⊆ U)
    (hDZ : Disjoint (range (Q.dual k).framing) Z_extra) :
    ∃ (R : ℝ) (hR : 0 < R) (b_bal : FramedDiskBoundary M OG.obstacleWExt)
      (C_bal : SmoothCap4D b_bal) (S_bal : C(SphereS2, M)),
      discSelfInterSignSum P.orient C_bal.disc = 0 ∧
      (∀ u : Euc2, ‖u‖ ≤ R →
        S_bal (v3LatitudePlus (Q.hitSphere k) u) =
          (Q.dual k).core (v3LatitudePlus (Q.hitSphere k) u)) ∧
      (∀ u : ClosedD2,
        S_bal (puncturedSphereCap (Q.hitSphere k) hR u) = C_bal.disc.core u) ∧
      S_bal (Q.hitSphere k) = (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, 0)) ∧
      range S_bal ∩ (G_W k).stage1.toThickened.coreSurface =
        {(G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, 0))} ∧
      range S_bal ⊆ (U \ Z_extra) ∩ interior (N₀ k) ∧
      Disjoint (range S_bal) OG.obstacleWExt ∧
      (∀ j, Disjoint (range S_bal) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range S_bal) ((G_W k).stage2B j).toThickened.thickening) ∧
      (∀ l, k ≠ l → Disjoint (range S_bal) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (range S_bal) (G_W l).toEmbeddedCappedGrope4D.capsCarrier) ∧
      (∀ l i, Disjoint (range S_bal) (range (E.cap l i).disc.framing)) ∧
      (∀ l, Disjoint (range S_bal) (range (OG.outerCollar l).collarMap)) := by
  classical
  obtain ⟨R, hR, _, b_bal, _, C_bal, _, _, _, _, _, _, _, hBdyEq, _,
      hBal_sub, hBal_obs, hBal_root, hBal_A, hBal_B, hBal_for, hBal_caps, hBal_E, hBal_col,
      _, _, _, hBal_sum, _⟩ :=
    l4Seam_balanced_dualLatitude_cap E hGW hlf hOther k hU hZ_closed hDU hDZ
  let pole : SphereS2 := Q.hitSphere k
  let D_north : Set SphereS2 := v3LatitudePlus pole '' Metric.closedBall (0 : Euc2) R
  let D_south : Set SphereS2 := range (puncturedSphereCap pole hR)
  have hDn_cpt : IsCompact D_north := (isCompact_closedBall _ _).image (v3LatitudePlus_continuous pole)
  have hDs_cpt : IsCompact D_south := by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_range (puncturedSphereCap pole hR).continuous
  -- Show `D_north ∪ D_south = univ` using stereographic threshold `z_pole = (1 - R²) / (1 + R²)`:
  have hCover : D_north ∪ D_south = Set.univ := by
    ext x; refine ⟨fun _ => trivial, fun _ => ?_⟩
    let y : Euc3 := sphereReflectTo pole x.1
    have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereReflectTo_mem_sphere pole x.2)
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have h := l4Seam_sq_norm_euc3 y; rw [hy_norm, one_pow] at h; exact h.symm
    have hR2 : 0 < 1 + R ^ 2 := by positivity
    by_cases hge : (1 - R ^ 2) / (1 + R ^ 2) ≤ y 2
    · left
      have hden : 0 < 1 + y 2 := by
        have hlt : -(1 : ℝ) < (1 - R ^ 2) / (1 + R ^ 2) := by
          rw [lt_div_iff₀ hR2]; nlinarith
        linarith
      let u : Euc2 := WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 - y 2) / (1 + y 2) := by
        change (y 0 / (1 + y 2)) ^ 2 + (y 1 / (1 + y 2)) ^ 2 = (1 - y 2) / (1 + y 2)
        have hne : (1 + y 2) ≠ 0 := hden.ne'
        field_simp [hne]; nlinarith [hy_sq]
      have hu_norm_le : ‖u‖ ≤ R := by
        have hsq_le : ‖u‖ ^ 2 ≤ R ^ 2 := by
          rw [euc2_norm_sq_expand, hu_sq, div_le_iff₀ hden]
          rw [div_le_iff₀ hR2] at hge
          nlinarith
        nlinarith [norm_nonneg u, hR]
      refine ⟨u, mem_closedBall_zero_iff.mpr hu_norm_le, ?_⟩
      apply Subtype.ext
      change sphereReflectTo pole (sphereS2HemispherePlus u) = x.1
      have hst : sphereS2HemispherePlus u = y := by
        have hsd : stereoDenom u = 2 / (1 + y 2) := by
          unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden.ne']; ring
        ext i; fin_cases i
        · change 2 * (y 0 / (1 + y 2)) / stereoDenom u = y 0
          rw [hsd]; field_simp [hden.ne']
        · change 2 * (y 1 / (1 + y 2)) / stereoDenom u = y 1
          rw [hsd]; field_simp [hden.ne']
        · change (1 - (y 0 / (1 + y 2)) ^ 2 - (y 1 / (1 + y 2)) ^ 2) / stereoDenom u = y 2
          have h1 : 1 - (y 0 / (1 + y 2)) ^ 2 - (y 1 / (1 + y 2)) ^ 2 = 2 * y 2 / (1 + y 2) := by
            have := hu_sq; change (y 0 / (1 + y 2)) ^ 2 + (y 1 / (1 + y 2)) ^ 2 = (1 - y 2) / (1 + y 2) at this
            field_simp [hden.ne'] at this ⊢; linarith
          rw [h1, hsd]; field_simp [hden.ne']
      rw [hst]; exact sphereReflectTo_involutive pole x.1
    · right
      push Not at hge
      have hden : 0 < 1 - y 2 := by
        have hlt : (1 - R ^ 2) / (1 + R ^ 2) < 1 := by
          rw [div_lt_one hR2]; nlinarith [sq_pos_of_pos hR]
        linarith
      let w : Euc2 := WithLp.toLp 2 ![y 0 / (1 - y 2), y 1 / (1 - y 2)]
      let u : Euc2 := R • w
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 = (1 + y 2) / (1 - y 2) := by
        change (y 0 / (1 - y 2)) ^ 2 + (y 1 / (1 - y 2)) ^ 2 = (1 + y 2) / (1 - y 2)
        field_simp [hden.ne']; nlinarith [hy_sq]
      have hu_norm_le : ‖u‖ ≤ 1 := by
        have hsq_le : ‖u‖ ^ 2 ≤ 1 := by
          dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow, euc2_norm_sq_expand, hw_sq]
          rw [mul_div_assoc', div_le_one hden]
          rw [lt_div_iff₀ hR2] at hge
          nlinarith
        nlinarith [norm_nonneg u]
      refine ⟨⟨u, mem_closedBall_zero_iff.mpr hu_norm_le⟩, ?_⟩
      apply Subtype.ext
      change sphereReflectTo pole (sphereS2HemisphereMinus (R⁻¹ • u)) = x.1
      have hRu : R⁻¹ • u = w := by dsimp only [u]; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      rw [hRu]
      have hst : sphereS2HemisphereMinus w = y := by
        have hsd : stereoDenom w = 2 / (1 - y 2) := by
          unfold stereoDenom; rw [add_assoc, hw_sq]; field_simp [hden.ne']; ring
        ext i; fin_cases i
        · change 2 * (y 0 / (1 - y 2)) / stereoDenom w = y 0
          rw [hsd]; field_simp [hden.ne']
        · change 2 * (y 1 / (1 - y 2)) / stereoDenom w = y 1
          rw [hsd]; field_simp [hden.ne']
        · change ((y 0 / (1 - y 2)) ^ 2 + (y 1 / (1 - y 2)) ^ 2 - 1) / stereoDenom w = y 2
          have h1 : (y 0 / (1 - y 2)) ^ 2 + (y 1 / (1 - y 2)) ^ 2 - 1 = 2 * y 2 / (1 - y 2) := by
            have := hw_sq; change (y 0 / (1 - y 2)) ^ 2 + (y 1 / (1 - y 2)) ^ 2 = (1 + y 2) / (1 - y 2) at this
            field_simp [hden.ne'] at this ⊢; linarith
          rw [h1, hsd]; field_simp [hden.ne']
      rw [hst]; exact sphereReflectTo_involutive pole x.1
  -- Homeomorphism `ClosedD2 ≃ₜ D_south` via `puncturedSphereCap`:
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCap_emb : IsEmbedding (puncturedSphereCap pole hR) :=
    ((puncturedSphereCap pole hR).continuous.isClosedEmbedding
      (puncturedSphereCap_injective_v3 pole hR)).isEmbedding
  let e_s : ClosedD2 ≃ₜ D_south := hCap_emb.toHomeomorph
  -- Overlap `D_north ∩ D_south` lies precisely on `‖u‖ = 1` where `C_bal.disc.core` agrees with `(Q.dual k).core`!
  have hOverlap : ∀ x : SphereS2, x ∈ D_north → ∀ (u : ClosedD2),
      puncturedSphereCap pole hR u = x → C_bal.disc.core u = (Q.dual k).core x := by
    rintro x ⟨v, hv, rfl⟩ u hu
    have hv_le : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp hv
    have hu_le : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    -- Apply `sphereReflectTo pole` to both sides of `hu`:
    have href : sphereS2HemisphereMinus (R⁻¹ • u.1) = sphereS2HemispherePlus v := by
      have h1 := congrArg (fun p : SphereS2 => sphereReflectTo pole p.1) hu
      change sphereReflectTo pole (sphereReflectTo pole (sphereS2HemisphereMinus (R⁻¹ • u.1))) =
        sphereReflectTo pole (sphereReflectTo pole (sphereS2HemispherePlus v)) at h1
      rwa [sphereReflectTo_involutive, sphereReflectTo_involutive] at h1
    -- Comparing the 3rd coordinate forces `‖u.1‖ = 1` and `‖v‖ = R`!
    have hz := congrArg (fun p : Euc3 => p 2) href
    change ((R⁻¹ • u.1) 0 ^ 2 + (R⁻¹ • u.1) 1 ^ 2 - 1) / stereoDenom (R⁻¹ • u.1) =
      (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v at hz
    have hRu_sq : (R⁻¹ • u.1) 0 ^ 2 + (R⁻¹ • u.1) 1 ^ 2 = R⁻¹ ^ 2 * ‖u.1‖ ^ 2 := by
      rw [← euc2_norm_sq_expand, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow]
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (euc2_norm_sq_expand v).symm
    have hsd1 : stereoDenom (R⁻¹ • u.1) = 1 + R⁻¹ ^ 2 * ‖u.1‖ ^ 2 := by
      unfold stereoDenom; linarith [hRu_sq]
    have hsd2 : stereoDenom v = 1 + ‖v‖ ^ 2 := by
      unfold stereoDenom; linarith [hv_sq]
    have hpos1 : 0 < 1 + R⁻¹ ^ 2 * ‖u.1‖ ^ 2 := by positivity
    have hpos2 : 0 < 1 + ‖v‖ ^ 2 := by positivity
    rw [hsd1, hsd2] at hz
    have hnum1 : (R⁻¹ • u.1) 0 ^ 2 + (R⁻¹ • u.1) 1 ^ 2 - 1 = R⁻¹ ^ 2 * ‖u.1‖ ^ 2 - 1 := by linarith [hRu_sq]
    have hnum2 : 1 - v 0 ^ 2 - v 1 ^ 2 = 1 - ‖v‖ ^ 2 := by linarith [hv_sq]
    rw [hnum1, hnum2, div_eq_div_iff hpos1.ne' hpos2.ne'] at hz
    have hprod : R⁻¹ ^ 2 * ‖u.1‖ ^ 2 * ‖v‖ ^ 2 = 1 := by nlinarith
    have h3 : R⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ 1 := by
      have h2 : ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v]
      have hRR : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp [hR.ne']
      nlinarith [sq_nonneg R⁻¹]
    have hu_norm1 : ‖u.1‖ = 1 := by
      have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith only [hu_le, norm_nonneg u.1]
      have hmul : ‖u.1‖ ^ 2 * (R⁻¹ ^ 2 * ‖v‖ ^ 2) = 1 := by linarith only [hprod]
      have hsq : ‖u.1‖ ^ 2 = 1 := by nlinarith only [h1, h3, hmul, sq_nonneg ‖u.1‖]
      nlinarith only [hsq, hu_le, norm_nonneg u.1]
    let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hu_norm1⟩
    have hz_u : boundaryS1ToD2 z = u := Subtype.ext rfl
    rw [← hz_u, hBdyEq z, ← puncturedSphereCap_eq_v3Latitude pole hR z, hz_u, hu]
  -- Define glued continuous sphere `S_bal`:
  let f : SphereS2 → M := fun x =>
    if hx : x ∈ D_south then C_bal.disc.core (e_s.symm ⟨x, hx⟩) else (Q.dual k).core x
  have hf_south : ∀ (u : ClosedD2), f (puncturedSphereCap pole hR u) = C_bal.disc.core u := by
    intro u
    have hm : puncturedSphereCap pole hR u ∈ D_south := mem_range_self u
    dsimp only [f]; rw [dite_eq_left hm]
    congr 1; exact e_s.symm_apply_apply u
  have hf_north : ∀ x ∈ D_north, f x = (Q.dual k).core x := by
    intro x hx
    dsimp only [f]
    split_ifs with hs
    · exact hOverlap x hx (e_s.symm ⟨x, hs⟩) (congrArg Subtype.val (e_s.apply_symm_apply ⟨x, hs⟩))
    · rfl
  have hf_cont_s : ContinuousOn f D_south := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : D_south.domRestrict f = fun p : D_south => C_bal.disc.core (e_s.symm p) := by
      funext p; exact dite_eq_left p.2
    rw [hEq]; exact C_bal.disc.core.continuous.comp e_s.symm.continuous
  have hf_cont_n : ContinuousOn f D_north :=
    (Q.dual k).core.continuous.continuousOn.congr hf_north
  have hf_cont : Continuous f :=
    continuousOn_univ.mp (hCover ▸ hf_cont_n.union_of_isClosed hf_cont_s hDn_cpt.isClosed hDs_cpt.isClosed)
  let S_bal : C(SphereS2, M) := ⟨f, hf_cont⟩
  have hS_sub_union : range S_bal ⊆ range C_bal.disc.framing ∪ range (Q.dual k).framing := by
    rintro _ ⟨x, rfl⟩
    change f x ∈ _
    dsimp only [f]
    split_ifs with hs
    · exact Or.inl (C_bal.disc.range_core_subset (mem_range_self _))
    · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hDual_sub : range (Q.dual k).framing ⊆ (U \ Z_extra) ∩ interior (N₀ k) := fun x hx =>
    ⟨⟨hDU hx, fun hz => disjoint_left.mp hDZ hx hz⟩, Q.dual_sub k hx⟩
  refine ⟨R, hR, b_bal, C_bal, S_bal, hBal_sum, ?_, hf_south, ?_, ?_,
    hS_sub_union.trans (union_subset hBal_sub hDual_sub),
    (hBal_obs.union_left (Q.dual k).disjoint_K).mono_left hS_sub_union,
    fun j => ((hBal_A j).union_left (Q.dual_higherA_clear k j)).mono_left hS_sub_union,
    fun j => ((hBal_B j).union_left (Q.dual_higherB_clear k j)).mono_left hS_sub_union,
    fun l hkl => ((hBal_for l hkl).union_left (Q.dual_foreign_body_clear k l hkl)).mono_left hS_sub_union,
    fun l => ((hBal_caps l).union_left (Q.dual_caps_clear k l)).mono_left hS_sub_union,
    fun l i => ((hBal_E l i).union_left (E.cap_dual l i k).symm).mono_left hS_sub_union, ?_⟩
  · intro u hu
    exact hf_north _ ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩
  · have h0 : pole = v3LatitudePlus pole 0 := (v3LatitudePlus_zero pole).symm
    change f pole = _
    rw [hf_north pole ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hR.le), h0.symm⟩, Q.hit_eq k]
  · ext y; constructor
    · rintro ⟨⟨x, rfl⟩, hy_root⟩
      change f x ∈ _ at hy_root ⊢
      by_cases hs : x ∈ D_south
      · exfalso
        have hmem : f x ∈ range C_bal.disc.framing := by
          dsimp only [f]; rw [dite_eq_left hs]; exact C_bal.disc.range_core_subset (mem_range_self _)
        exact disjoint_left.mp hBal_root hmem hy_root
      · have heq : f x = (Q.dual k).core x := dite_eq_right hs
        rw [heq] at hy_root ⊢
        have hx_pole : x = pole := Q.hit_preimage_unique k x hy_root
        rw [hx_pole, ← Q.hit_eq k]; rfl
    · rintro rfl
      refine ⟨⟨pole, ?_⟩, ?_⟩
      · change f pole = _
        rw [hf_north pole ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hR.le), v3LatitudePlus_zero pole⟩,
          Q.hit_eq k]
      · rw [Q.hit_eq k]
        have hmem : (Q.dual k).core (Q.hitSphere k) ∈
            range (Q.dual k).core ∩ (G_W k).stage1.toThickened.coreSurface := by
          rw [Q.hit_unique k]; rfl
        exact hmem.2
  · intro l
    by_cases hkl : k = l
    · subst l
      exact ((hBal_col k).union_left (Q.dual_protected_collar_clear k)).mono_left hS_sub_union
    · exact (hOther k l hkl).mono_left
        ((hS_sub_union.trans (union_subset hBal_sub hDual_sub)).trans
          (inter_subset_right.trans interior_subset))

end BalancedDualSphere

/-! ## Section 2 — Parallel Pushoff Slices, Re-Rooted Collar Push Diffeomorphism & Body-Clear Dual Tubing -/

section ParallelSlicesAndCollarPush

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Parallel Pushoff Slice of a Regular Framed Cap (`l4Seam_dualParallelSlice`)**:
For any `C : SmoothCap4D b`, center `v₀ ∈ OpenD2`, and positive radius `δ_v` with `‖v₀‖ + δ_v < 1`,
constructs the parallel framed slice cap `(u, w) ↦ C.disc.extMap (u, v₀ + δ_v • w)` as a genuine
`SmoothCap4D b_slice` whose entire framing lies inside `range C.disc.framing` (inheriting every
body, collar, cap, and obstacle clearance of `C`). -/
theorem l4Seam_dualParallelSlice
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (v₀ : Euc2) {δ_v : ℝ} (hδv : 0 < δ_v) (hroom : ‖v₀‖ + δ_v < 1) :
    ∃ (b_s : FramedDiskBoundary M K) (C_s : SmoothCap4D b_s),
      (∀ z : Euc4, C_s.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v₀ + δ_v • (euc4ToEuc2Prod z).2))) ∧
      (∀ p : attachingRegion, b_s.map p =
        b.map ⟨(p.1.1, ⟨v₀ + δ_v • p.1.2.1, mem_closedBall_zero_iff.mpr (by
          have h1 : ‖v₀ + δ_v • p.1.2.1‖ ≤ ‖v₀‖ + δ_v * ‖p.1.2.1‖ := by
            calc ‖v₀ + δ_v • p.1.2.1‖ ≤ ‖v₀‖ + ‖δ_v • p.1.2.1‖ := norm_add_le _ _
              _ = ‖v₀‖ + δ_v * ‖p.1.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hδv.le]
          nlinarith [mem_closedBall_zero_iff.mp p.1.2.2])⟩), p.2⟩) ∧
      range C_s.disc.framing ⊆ range C.disc.framing := by
  let shiftV : Euc2 → Euc2 := fun w => v₀ + δ_v • w
  let shift4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, shiftV (euc4ToEuc2Prod z).2)
  let unshift4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, δ_v⁻¹ • ((euc4ToEuc2Prod z).2 - v₀))
  have hshift4_cd : ContDiff ℝ ∞ shift4 :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (contDiff_const.add (euc4SndCLM.contDiff.const_smul δ_v)))
  have hunshift4_cd : ContDiff ℝ ∞ unshift4 :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      ((euc4SndCLM.contDiff.sub contDiff_const).const_smul δ_v⁻¹))
  have hleft : ∀ z : Euc4, unshift4 (shift4 z) = z := fun z => by
    dsimp only [unshift4, shift4, shiftV]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hδv.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hshift4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ shift4 z) := fun z => by
    have hcomp : unshift4 ∘ shift4 = id := funext hleft
    have hfd : (fderiv ℝ unshift4 (shift4 z)).comp (fderiv ℝ shift4 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hunshift4_cd.differentiable (by simp) _) (hshift4_cd.differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Injective (fderiv ℝ shift4 z) := fun a b hab => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
      have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hv_mem : ∀ w : ClosedD2, ‖shiftV w.1‖ ≤ 1 := fun w => by
    have h1 : ‖v₀ + δ_v • w.1‖ ≤ ‖v₀‖ + δ_v * ‖w.1‖ := by
      calc ‖v₀ + δ_v • w.1‖ ≤ ‖v₀‖ + ‖δ_v • w.1‖ := norm_add_le _ _
        _ = ‖v₀‖ + δ_v * ‖w.1‖ := by rw [norm_smul, Real.norm_of_nonneg hδv.le]
    nlinarith [mem_closedBall_zero_iff.mp w.2]
  let fH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨shiftV p.2.1, mem_closedBall_zero_iff.mpr (hv_mem p.2)⟩)
  have hfH_cont : Continuous fH :=
    continuous_fst.prodMk ((continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).const_smul δ_v)).subtype_mk _)
  have hfH_inj : Injective fH := fun p q h => by
    have h1 : p.1 = q.1 := by simpa [fH] using congrArg Prod.fst h
    have h2 : v₀ + δ_v • p.2.1 = v₀ + δ_v • q.2.1 :=
      congrArg (fun x : StandardHandle => x.2.1) h
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hδv.ne' (add_left_cancel h2)))
  let fAtt : attachingRegion → attachingRegion := fun p => ⟨fH p.1, p.2⟩
  have hfAtt_cont : Continuous fAtt := (hfH_cont.comp continuous_subtype_val).subtype_mk _
  have hfAtt_inj : Injective fAtt := fun p q h => Subtype.ext (hfH_inj (congrArg Subtype.val h))
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hfAtt_emb : IsEmbedding fAtt := (hfAtt_cont.isClosedEmbedding hfAtt_inj).isEmbedding
  let b_s : FramedDiskBoundary M K :=
    { map := b.map ∘ fAtt
      isEmbedding := b.isEmbedding.comp hfAtt_emb
      disjoint_obstacle := b.disjoint_obstacle.mono_left (range_comp_subset_range _ _) }
  let C_s : SmoothCap4D b_s :=
    { disc :=
        { framing := C.disc.framing.comp ⟨fH, hfH_cont⟩
          agrees_boundary := fun p => C.disc.agrees_boundary (fAtt p)
          disjoint_K := C.disc.disjoint_K.mono_left (range_comp_subset_range fH C.disc.framing)
          locally_injective := fun p => by
            obtain ⟨U, hU, hI⟩ := C.disc.locally_injective (fH p)
            exact ⟨fH ⁻¹' U, hfH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy he => hfH_inj (hI hx hy he)⟩
          extMap := C.disc.extMap ∘ shift4
          contMDiff_extMap := C.disc.contMDiff_extMap.comp hshift4_cd.contMDiff
          extMap_eq := fun p => by
            change C.disc.extMap (shift4 (handleToEuc4 p)) = C.disc.framing (fH p)
            have hEq : shift4 (handleToEuc4 p) = handleToEuc4 (fH p) := by
              simp [shift4, shiftV, handleToEuc4, fH]
            rw [hEq, C.disc.extMap_eq (fH p)] }
      bij_fderiv := fun p => by
        let p' : StandardHandle := fH p
        have hEq : shift4 (handleToEuc4 p) = handleToEuc4 p' := by
          simp [shift4, shiftV, handleToEuc4, p', fH]
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 p')) ∘ C.disc.extMap)
            (handleToEuc4 p') := by
          have hcd := C.disc.contMDiff_extMap (handleToEuc4 p')
          have hch := (contMDiffAt_iff.mp hcd).2
          simpa [modelWithCornersSelf_coe, Function.comp_def] using
            (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
        have h2 : DifferentiableAt ℝ shift4 (handleToEuc4 p) := (hshift4_cd.differentiable (by simp)) _
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (shift4 (handleToEuc4 p))) ∘
          C.disc.extMap) ∘ shift4) (handleToEuc4 p))
        rw [hEq, fderiv_comp (handleToEuc4 p) (by rwa [hEq]) h2, hEq]
        exact (C.bij_fderiv p').comp (hshift4_bij (handleToEuc4 p))
      open_disj_bdy := by
        refine C.open_disj_bdy.mono ?_ (range_comp_subset_range fAtt b.map)
        rintro _ ⟨p, hp, rfl⟩; exact ⟨fH p, hp, rfl⟩ }
  exact ⟨b_s, C_s, fun _ => rfl, fun _ => rfl, range_comp_subset_range fH C.disc.framing⟩

/-- **1D Smooth Monotone Radial Contraction (`l4Seam_radialPush1D`)**:
Given `0 < a < b < c < d < 1`, constructs an explicit `C^∞` diffeomorphism `f : ℝ → ℝ` with
positive derivative everywhere, equal to `id` on `(-∞, a] ∪ [d, ∞)`, and pushing `[b, c]`
strictly below `b` (`f t < b` for all `t ∈ [b, c]`). -/
private theorem l4Seam_exists_radialPush1D {a b c d : ℝ}
    (_ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ (f f_inv : ℝ → ℝ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f_inv ∧
      (∀ t, f_inv (f t) = t) ∧ (∀ t, f (f_inv t) = t) ∧
      (∀ t, t ≤ a ∨ d ≤ t → f t = t) ∧
      (∀ t, b ≤ t → t ≤ c → f t < b) ∧
      (∀ t, a < t → t < d → a < f t ∧ f t < d) := by
  -- Use an explicit smooth bump `ψ(t) ≥ 0` supported in `(a, d)` with `ψ > 0` on `[b, c]`,
  -- and integrate the ODE / compose `N` small shifts `t ↦ t - ε * ψ(t)` (with `ε * ‖ψ'‖ < 1/2`)!
  let hL : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a))
  let hR : ℝ → ℝ := fun t => Real.smoothTransition ((d - t) / (d - c))
  let ψ : ℝ → ℝ := fun t => hL t * hR t
  have hL_cd : ContDiff ℝ ∞ hL :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hR_cd : ContDiff ℝ ∞ hR :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hψ_cd : ContDiff ℝ ∞ ψ := hL_cd.mul hR_cd
  have hψ_zero : ∀ t, t ≤ a ∨ d ≤ t → ψ t = 0 := fun t ht => by
    rcases ht with h1 | h2
    · have : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp [ψ, hL, Real.smoothTransition.zero_of_nonpos this]
    · have : (d - t) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp [ψ, hR, Real.smoothTransition.zero_of_nonpos this]
  have hψ_nonneg : ∀ t, 0 ≤ ψ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hψ_one : ∀ t, b ≤ t → t ≤ c → ψ t = 1 := fun t h1 h2 => by
    have hL1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
    have hR1 : 1 ≤ (d - t) / (d - c) := (one_le_div (by linarith)).mpr (by linarith)
    simp [ψ, hL, hR, Real.smoothTransition.one_of_one_le hL1, Real.smoothTransition.one_of_one_le hR1]
  have hψ'_cont : Continuous (deriv ψ) :=
    hψ_cd.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := d)).exists_bound_of_continuousOn hψ'_cont.continuousOn
  let M₀ : ℝ := max M 0 + 1
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; linarith [le_max_right M 0]
  have hψ'_bound : ∀ t, |deriv ψ t| ≤ M₀ := fun t => by
    by_cases ht : t ∈ Set.Icc a d
    · calc |deriv ψ t| = ‖deriv ψ t‖ := (Real.norm_eq_abs _).symm
        _ ≤ M := hM t ht
        _ ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left M 0]
    · have h0 : deriv ψ t = 0 := by
        have hopen : IsOpen ((Set.Icc a d)ᶜ) := isClosed_Icc.isOpen_compl
        have hev : ψ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds ht] with s hs
          apply hψ_zero
          by_contra hnot; push Not at hnot; exact hs ⟨hnot.1.le, hnot.2.le⟩
        rw [hev.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact hM₀_pos.le
  -- Choose step size `ε` small enough that `ε * M₀ ≤ 1/2` and `ε ≤ (b - a)/2`:
  let ε : ℝ := min (1 / (2 * M₀)) ((b - a) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hεM : ε * M₀ ≤ 1 / 2 := by
    calc ε * M₀ ≤ (1 / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) hM₀_pos.le
      _ = 1 / 2 := by field_simp [hM₀_pos.ne']
  -- Elementary single step `g(t) := t - ε * ψ(t)` has `deriv g t ≥ 1/2 > 0` everywhere!
  let g : ℝ → ℝ := fun t => t - ε * ψ t
  have hg_cd : ContDiff ℝ ∞ g := contDiff_id.sub (contDiff_const.mul hψ_cd)
  have hg_deriv : ∀ t, 1 / 2 ≤ deriv g t := fun t => by
    have hd : HasDerivAt g (1 - ε * deriv ψ t) t :=
      (hasDerivAt_id t).sub (((hψ_cd.differentiable (by simp) t).hasDerivAt).const_mul ε)
    rw [hd.deriv]
    have habs : deriv ψ t ≤ M₀ := (abs_le.mp (hψ'_bound t)).2
    nlinarith
  have hg_strictMono : StrictMono g :=
    strictMono_of_deriv_pos fun t => by linarith [hg_deriv t]
  have hg_fix : ∀ t, t ≤ a ∨ d ≤ t → g t = t := fun t ht => by
    simp [g, hψ_zero t ht]
  have hg_surj : Surjective g := by
    intro y
    have hlo : g (min a y) ≤ y := by
      rw [hg_fix _ (Or.inl (min_le_left _ _))]; exact min_le_right _ _
    have hhi : y ≤ g (max d y) := by
      rw [hg_fix _ (Or.inr (le_max_left _ _))]; exact le_max_right _ _
    have hle : min a y ≤ max d y := (min_le_left _ _).trans ((hab.trans (hbc.trans hcd)).le.trans (le_max_left _ _))
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hg_cd.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let g_equiv : ℝ ≃ ℝ := Equiv.ofBijective g ⟨hg_strictMono.injective, hg_surj⟩
  let g_inv : ℝ → ℝ := g_equiv.symm
  have hginv_left : ∀ t, g_inv (g t) = t := g_equiv.symm_apply_apply
  have hginv_right : ∀ t, g (g_inv t) = t := g_equiv.apply_symm_apply
  have hginv_cd : ContDiff ℝ ∞ g_inv := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := g_inv y
    have hgx : g x = y := hginv_right y
    have hderiv_ne : deriv g x ≠ 0 := by linarith [hg_deriv x]
    let L : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun v => deriv g x * v
        invFun := fun v => (deriv g x)⁻¹ * v
        left_inv := fun v => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hderiv_ne, one_mul]
        right_inv := fun v => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hderiv_ne, one_mul]
        map_add' := fun a b => mul_add _ a b
        map_smul' := fun r v => by simp [smul_eq_mul]; ring
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hfd_eq : fderiv ℝ g x = L.toContinuousLinearMap := by
      have hd : HasFDerivAt g (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g x)) x :=
        (hg_cd.differentiable (by simp) x).hasDerivAt.hasFDerivAt
      rw [hd.fderiv]
      apply ContinuousLinearMap.ext; intro v; simp [L, mul_comm]
    have hsf : HasStrictFDerivAt g (L : ℝ →L[ℝ] ℝ) x := by
      rw [← hfd_eq]; exact hg_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph g
    have hy_t : y ∈ loc.target := hgx ▸ loc.mapsTo hsf.mem_toOpenPartialHomeomorph_source
    have hcd_loc : ContDiffAt ℝ ∞ loc.symm y :=
      hgx ▸ hg_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc : g_inv =ᶠ[𝓝 y] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds hy_t] with z hz
      exact hg_strictMono.injective ((hginv_right z).trans (loc.right_inv hz).symm)
    exact hcd_loc.congr_of_eventuallyEq hloc
  -- Iterate `g` `N` times so `c - N * ε < b`!
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - b) / ε)
  let f : ℝ → ℝ := g^[N]
  let f_inv : ℝ → ℝ := g_inv^[N]
  have hiter_cd : ∀ (n : ℕ) (h : ℝ → ℝ), ContDiff ℝ ∞ h → ContDiff ℝ ∞ (h^[n]) := by
    intro n h hh
    induction n with
    | zero => exact contDiff_id
    | succ k ih => rw [Function.iterate_succ']; exact hh.comp ih
  have hf_cd : ContDiff ℝ ∞ f := hiter_cd N g hg_cd
  have hfinv_cd : ContDiff ℝ ∞ f_inv := hiter_cd N g_inv hginv_cd
  have hiter_inv : ∀ (n : ℕ) (t : ℝ), g_inv^[n] (g^[n] t) = t ∧ g^[n] (g_inv^[n] t) = t := by
    intro n
    induction n with
    | zero => intro t; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro t; constructor
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hginv_left, (ih _).1]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hginv_right, (ih _).2]
  have hiter_fix : ∀ (n : ℕ) (t : ℝ), t ≤ a ∨ d ≤ t → g^[n] t = t := by
    intro n t ht
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hg_fix t ht]
  have hiter_mono : ∀ n : ℕ, StrictMono (g^[n]) := by
    intro n
    induction n with
    | zero => exact strictMono_id
    | succ k ih => rw [Function.iterate_succ']; exact hg_strictMono.comp ih
  -- Step bound: if `g^[k] t ≥ b` and `t ≤ c`, then `g^[k] t ≤ t - k * ε`!
  have hstep : ∀ (n : ℕ) (t : ℝ), t ≤ c → (g^[n] t < b ∨ g^[n] t ≤ t - (n : ℝ) * ε) := by
    intro n t htc
    induction n with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hlt | hle
      · left
        calc g (g^[k] t) ≤ g^[k] t := by dsimp only [g]; linarith [mul_nonneg hε_pos.le (hψ_nonneg (g^[k] t))]
          _ < b := hlt
      · by_cases hge : b ≤ g^[k] t
        · right
          have hk_le_c : g^[k] t ≤ c := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have h1 : ψ (g^[k] t) = 1 := hψ_one _ hge hk_le_c
          dsimp only [g]; rw [h1]; push_cast; linarith
        · left
          calc g (g^[k] t) ≤ g^[k] t := by dsimp only [g]; linarith [mul_nonneg hε_pos.le (hψ_nonneg (g^[k] t))]
            _ < b := lt_of_not_ge hge
  refine ⟨f, f_inv, hf_cd, hfinv_cd, fun t => (hiter_inv N t).1, fun t => (hiter_inv N t).2,
    fun t ht => hiter_fix N t ht, ?_, ?_⟩
  · intro t _ htc
    rcases hstep N t htc with hlt | hle
    · exact hlt
    · have hNmul : c - b < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN
      linarith
  · intro t ha' hd'
    refine ⟨?_, ?_⟩
    · rw [← hiter_fix N a (Or.inl le_rfl)]; exact hiter_mono N ha'
    · rw [← hiter_fix N d (Or.inr le_rfl)]; exact hiter_mono N hd'

/-- **Re-Rooted Collar Push Diffeomorphism (`l4Seam_radialCollarPushDiffeo`)**:
Given any compact set `K_cap ⊆ M` (e.g. a Level-4 cap core) avoiding the outer boundary
`OG.b_W k` of `(G_W k).stage1`, and any re-rooting parameter `0 < δ < 1/4` with all punctures
strictly inside `‖w‖ < 1/2 - 2*δ` (from `swarm_fixedCollar_exists_root_exact`), constructs a
global `Φ : SmoothDiffeo4D M` supported strictly inside `(G_W k).stage1.baseOpenDom` (fixing all
punctures, Stage 2, Stage 3, `OG.b_W k`, `OG.obstacleWExt`, and foreign bodies pointwise!) that
pushes `K_cap` completely off the closed outer half of the re-rooted collar
`{1/2 - δ ≤ ‖(Q.diskReparam k).symm u‖ ≤ 1} × ClosedD2`! -/
theorem l4Seam_radialCollarPushDiffeo
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1 / 2 - 2 * δ)
    {K_cap : Set M} (hK_cpt : IsCompact K_cap)
    (hK_disj_bdy : Disjoint K_cap (range (OG.b_W k).map)) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x, x ∉ (G_W k).stage1.baseMap '' (euc2ProdToEuc4 ''
        {p : Euc2 × Euc2 | 1 / 2 - 2 * δ < ‖(Q.diskReparam k).symm p.1‖ ∧
          ‖(Q.diskReparam k).symm p.1‖ < 1 ∧ ‖p.2‖ ≤ 3 / 2}) → Φ x = x) ∧
      Disjoint (Φ '' K_cap)
        ((G_W k).stage1.baseMap '' (euc2ProdToEuc4 ''
          {p : Euc2 × Euc2 | 1 / 2 - δ ≤ ‖(Q.diskReparam k).symm p.1‖ ∧
            ‖(Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1})) := by
  -- Work in reparametrized base coordinates `Ψ (w, v) := S.baseMap (Q.diskReparam k w, v)`:
  classical
  let S := (G_W k).stage1
  let e : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (Q.diskReparam k (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let e_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((Q.diskReparam k).symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have he_cd : ContDiff ℝ ∞ e :=
    euc2ProdToEuc4CLM.contDiff.comp (((Q.diskReparam_cd k).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have heinv_cd : ContDiff ℝ ∞ e_inv :=
    euc2ProdToEuc4CLM.contDiff.comp (((Q.diskReparam_inv_cd k).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have he_left : ∀ z, e_inv (e z) = z := fun z => by
    simp [e, e_inv, Homeomorph.symm_apply_apply]
  have he_right : ∀ z, e (e_inv z) = z := fun z => by
    simp [e, e_inv, Homeomorph.apply_symm_apply]
  have he_bij : ∀ z, Function.Bijective (fderiv ℝ e z) := fun z => by
    have hcomp : e_inv ∘ e = id := funext he_left
    have hfd : (fderiv ℝ e_inv (e z)).comp (fderiv ℝ e z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (heinv_cd.differentiable (by simp) _) (he_cd.differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Injective (fderiv ℝ e z) := fun a b hab => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
      have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Ψ : Euc4 → M := S.baseMap ∘ e
  let K_ann : Set Euc4 :=
    {z : Euc4 | 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann := by
    have hEq : K_ann = euc2ProdToEuc4 ''
        ((Metric.closedBall (0 : Euc2) 1 \ Metric.ball (0 : Euc2) (1 / 2 - 2 * δ)) ×ˢ
          Metric.closedBall (0 : Euc2) 1) := by
      ext z; constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨euc4ToEuc2Prod z, ⟨⟨mem_closedBall_zero_iff.mpr h2,
          fun h => not_lt_of_ge h1 (mem_ball_zero_iff.mp h)⟩,
          mem_closedBall_zero_iff.mpr h3⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv⟩, rfl⟩
        change 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ ≤ 1 ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2‖ ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨not_lt.mp fun h => hu2 (mem_ball_zero_iff.mpr h),
          mem_closedBall_zero_iff.mp hu1, mem_closedBall_zero_iff.mp hv⟩
    rw [hEq]
    exact (((isCompact_closedBall (0 : Euc2) 1).diff Metric.isOpen_ball).prod
      (isCompact_closedBall (0 : Euc2) 1)).image continuous_euc2ProdToEuc4
  have hKann_src : ∀ z ∈ K_ann, e z ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := by
    rintro z ⟨h1, h2, h3⟩
    have hu : Q.diskReparam k (euc4ToEuc2Prod z).1 ∈ ClosedD2 :=
      (Q.diskReparam_closed k).le (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr h2))
    let q : StandardHandle := (⟨Q.diskReparam k (euc4ToEuc2Prod z).1, hu⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3⟩)
    refine ⟨q, fun j => ?_, rfl⟩
    by_contra! hlt
    exact not_lt_of_ge h1 (hnew j _ hlt.le)
  have hKann_dom : e '' K_ann ⊆ S.baseOpenDom := by
    rintro _ ⟨z, hz, rfl⟩; exact S.base_subset_dom (hKann_src z hz)
  have hΨ_inj_K : InjOn Ψ K_ann := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := S.injOn_base (hKann_src z₁ hz₁) (hKann_src z₂ hz₂) hEq
    have := congrArg e_inv h1
    rwa [he_left, he_left] at this
  have hUdom_open : IsOpen (e ⁻¹' S.baseOpenDom) := S.isOpen_baseOpenDom.preimage he_cd.continuous
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (e ⁻¹' S.baseOpenDom) :=
    S.contMDiffOn_baseMap.comp he_cd.contMDiff.contMDiffOn (fun _ h => h)
  have hΨ_bij : ∀ z ∈ e ⁻¹' S.baseOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) := by
    intro z hz
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (e z)) ∘ S.baseMap) (e z) := by
      have hcd := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz)
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    have h2 : DifferentiableAt ℝ e z := (he_cd.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (e z)) ∘ S.baseMap) ∘ e) z)
    rw [fderiv_comp z h1 h2]
    exact (S.bij_fderiv_baseMap (e z) hz).comp (he_bij z)
  -- Upgrade `InjOn Ψ K_ann` to an open diffeomorphism neighborhood `W_open ⊇ K_ann` via `exists_open_diffeo_of_compact_injOn`!
  obtain ⟨W_open, Ψ_inv, hWo, hKW, hWsub, hΨ_injW, hVo, hΨinv_cd, hΨ_left, hΨ_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUdom_open hKann_cpt
      (fun z hz => hKann_dom (mem_image_of_mem e hz)) hΨ_cd hΨ_bij hΨ_inj_K
  let V_open : Set M := Ψ '' W_open
  have hΨ_maps : MapsTo Ψ W_open V_open := fun _ hz => mem_image_of_mem Ψ hz
  have hΨinv_maps : MapsTo Ψ_inv V_open W_open := by
    rintro _ ⟨z, hz, rfl⟩; rwa [hΨ_left z hz]
  -- Pick `ε_v ∈ (0, 1/2]` so `{1/2 - 2*δ ≤ ‖w‖ ≤ 1, ‖v‖ ≤ 1 + ε_v} ⊆ W_open`, AND `r_max < 1`
  -- so `K_cap` avoids `Ψ '' {r_max ≤ ‖w‖ ≤ 1, ‖v‖ ≤ 1 + ε_v}`!
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := hKann_cpt.exists_thickening_subset_open hWo hKW
  let ε_v : ℝ := min (ε₀ / 4) (1 / 2)
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by norm_num)
  have hεv_le : ε_v ≤ 1 / 2 := min_le_right _ _
  have hBox_sub_W : ∀ z : Euc4, 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + ε_v → z ∈ W_open := by
    intro z h1 h2 h3
    by_cases hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1
    · exact hKW ⟨h1, h2, hv⟩
    · have hv_pos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
      let v' : Euc2 := (‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2
      have hv'_norm : ‖v'‖ = 1 := by
        dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      let z' : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v')
      have hz'_K : z' ∈ K_ann := by
        change 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z').1‖ ∧ ‖(euc4ToEuc2Prod z').1‖ ≤ 1 ∧
          ‖(euc4ToEuc2Prod z').2‖ ≤ 1
        dsimp only [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv'_norm]
        exact ⟨h1, h2, le_rfl⟩
      have hdist : dist z z' < ε₀ := by
        rw [dist_eq_norm]
        have hsub : z - z' = euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2 - v') := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
          change euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, v') =
            euc2ProdToEuc4CLM (0, (euc4ToEuc2Prod z).2 - v')
          rw [← map_sub]; congr 1; exact Prod.ext (sub_self _) rfl
        rw [hsub]
        have hdiff : (euc4ToEuc2Prod z).2 - v' = (1 - ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2 := by
          dsimp only [v']; rw [sub_smul, one_smul]
        have hnd : ‖(euc4ToEuc2Prod z).2 - v'‖ = ‖(euc4ToEuc2Prod z).2‖ - 1 := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ hv_pos).mpr (le_of_not_ge hv))),
            sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
        have : ‖euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2 - v')‖ ≤ ‖(euc4ToEuc2Prod z).2 - v'‖ := by
          have hsq := l4Seam_euc2ProdToEuc4_norm_sq (0 : Euc2) ((euc4ToEuc2Prod z).2 - v')
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2 - v')),
            norm_nonneg ((euc4ToEuc2Prod z).2 - v')]
        linarith [min_le_left (ε₀ / 4) (1 / 2 : ℝ)]
      exact hε₀_sub (mem_thickening_iff.mpr ⟨z', hz'_K, hdist⟩)
  -- Since `K_cap` is compact and disjoint from `range (OG.b_W k).map = Ψ '' {‖w‖ = 1, ‖v‖ ≤ 1}`,
  -- find `r_max ∈ (1/2 - δ, 1)` so `K_cap` avoids `Ψ '' {r_max ≤ ‖w‖ ≤ 1, ‖v‖ ≤ 1}`!
  let K_bdy : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKbdy_cpt : IsCompact K_bdy := by
    refine IsCompact.of_isClosed_subset hKann_cpt ?_ (fun z hz => ⟨by linarith [hz.1], hz.1.le, hz.2⟩)
    exact (isClosed_eq (euc4FstCLM.continuous.norm) continuous_const).inter
      (isClosed_le (euc4SndCLM.continuous.norm) continuous_const)
  have hKbdy_disj : ∀ z ∈ K_bdy, Ψ z ∉ K_cap := by
    intro z hz hmem
    let p : attachingRegion :=
      ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩),
        mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hEq : Ψ z = (OG.b_W k).map p := by
      change S.baseMap (euc2ProdToEuc4 (Q.diskReparam k (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = _
      rw [Q.diskReparam_boundary k _ p.2]
      exact S.agrees_b p
    exact Set.disjoint_left.mp hK_disj_bdy hmem ⟨p, hEq.symm⟩
  let O_miss : Set Euc4 := W_open ∩ Ψ ⁻¹' K_capᶜ
  have hOmiss_open : IsOpen O_miss :=
    (hΨ_cd.mono hWsub).continuousOn.isOpen_inter_preimage hWo hK_cpt.isClosed.isOpen_compl
  have hKbdy_sub_O : K_bdy ⊆ O_miss := fun z hz =>
    ⟨hKW ⟨by linarith [hz.1], hz.1.le, hz.2⟩, hKbdy_disj z hz⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := hKbdy_cpt.exists_thickening_subset_open hOmiss_open hKbdy_sub_O
  let r_max : ℝ := max (1 - η / 2) (1 / 2)
  have hrmax_lt1 : r_max < 1 := max_lt (by linarith) (by norm_num)
  have hrmax_gt : 1 / 2 - δ < r_max := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let r_top : ℝ := (r_max + 1) / 2
  have hrtop_gt : r_max < r_top := by dsimp only [r_top]; linarith
  have hrtop_lt1 : r_top < 1 := by dsimp only [r_top]; linarith
  have hK_miss_top : ∀ z : Euc4, r_max ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ z ∉ K_cap := by
    intro z h1 h2 h3
    have hw_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    let w' : Euc2 := (‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1
    have hw'_norm : ‖w'‖ = 1 := by
      dsimp only [w']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']
    let z' : Euc4 := euc2ProdToEuc4 (w', (euc4ToEuc2Prod z).2)
    have hz'_K : z' ∈ K_bdy := by
      change ‖(euc4ToEuc2Prod z').1‖ = 1 ∧ ‖(euc4ToEuc2Prod z').2‖ ≤ 1
      dsimp only [z']; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hw'_norm, h3⟩
    have hdist : dist z z' < η := by
      rw [dist_eq_norm]
      have hsub : z - z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - w', 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM (w', (euc4ToEuc2Prod z).2) =
          euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1 - w', 0)
        rw [← map_sub]; congr 1; exact Prod.ext rfl (sub_self _)
      rw [hsub]
      have hdiff : (euc4ToEuc2Prod z).1 - w' = (1 - ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
        dsimp only [w']; rw [sub_smul, one_smul]
      have hnd : ‖(euc4ToEuc2Prod z).1 - w'‖ = 1 - ‖(euc4ToEuc2Prod z).1‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hw_pos).mpr h2)),
          neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hw_pos.ne']
      have hle_n : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - w', 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - w'‖ := by
        have hsq := l4Seam_euc2ProdToEuc4_norm_sq ((euc4ToEuc2Prod z).1 - w') (0 : Euc2)
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - w', 0)),
          norm_nonneg ((euc4ToEuc2Prod z).1 - w')]
      linarith [le_max_left (1 - η / 2) (1 / 2 : ℝ)]
    exact (hη_sub (mem_thickening_iff.mpr ⟨z', hz'_K, hdist⟩)).2
  -- Build 1D radial contraction pushing `[1/2 - δ, r_max]` strictly below `1/2 - δ`,
  -- supported inside `(1/2 - 2*δ, r_top)`:
  let r_lo : ℝ := 1 / 2 - (3 / 2 : ℝ) * δ
  have hrlo_pos : 0 < r_lo := by dsimp only [r_lo]; linarith
  have hrlo_lt : r_lo < 1 / 2 - δ := by dsimp only [r_lo]; linarith
  obtain ⟨f1, f1_inv, hf1_cd, hf1inv_cd, hf1_left, hf1_right, hf1_fix, hf1_push, hf1_stay⟩ :=
    l4Seam_exists_radialPush1D hrlo_pos hrlo_lt hrmax_gt hrtop_gt
  -- Build fiber cutoff `χ(v)` equal to `1` on `‖v‖ ≤ 1`, `0` on `‖v‖ ≥ 1 + ε_v`, and blend in 1D!
  -- Wait: for fixed `v`, `r ↦ (1 - χ(v)) * r + χ(v) * f1(r)` is strictly increasing for EVERY `v`,
  -- with derivative `≥ (1 - χ) * 1 + χ * f1' > 0`, equal to `id` outside `(r_lo, r_top)` and for `‖v‖ ≥ 1 + ε_v`!
  -- Even simpler: use `g_t` with `χ(v)` inside the single-step radial shift, OR conjugate in `Euc4` directly!
  let χ : Euc2 → ℝ := fun v => Real.smoothTransition ((1 + ε_v - ‖v‖ ^ 2) / (ε_v / 2))
  -- Wait: `‖v‖^2 ≤ 1` gives `1 + ε_v - ‖v‖^2 ≥ ε_v ≥ ε_v/2`, so `χ(v) = 1`!
  -- And `‖v‖^2 ≥ 1 + ε_v` gives `χ(v) = 0`! Notice `‖v‖^2 ≤ 1 + ε_v → ‖v‖ ≤ 1 + ε_v` since `1 + ε_v ≥ 1`!
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.norm_sq ℝ))).div_const _)
  have hχ_one : ∀ v : Euc2, ‖v‖ ≤ 1 → χ v = 1 := fun v hv => by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by positivity : 0 < ε_v / 2)]
    nlinarith [norm_nonneg v]
  have hχ_zero : ∀ v : Euc2, 1 + ε_v ≤ ‖v‖ ^ 2 → χ v = 0 := fun v hv => by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hχ_mem : ∀ v : Euc2, 0 ≤ χ v ∧ χ v ≤ 1 := fun v =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- Define `F(t, v) := (1 - χ v) * t + χ v * f1 t` for `t > 0`, and its smooth radial map `H(w, v)`!
  -- First note `f1` is strictly increasing everywhere (smooth bijection with `f1_inv`):
  have hf1_deriv_pos : ∀ t, 0 < deriv f1 t := by
    intro t
    have h1 := (hf1_cd.differentiable (by simp) t).hasDerivAt
    have h2 := (hf1inv_cd.differentiable (by simp) (f1 t)).hasDerivAt
    have hcomp := h2.comp t h1
    have hEq : f1_inv ∘ f1 = id := funext hf1_left
    have hprod : deriv f1_inv (f1 t) * deriv f1 t = 1 := by
      have h3 : HasDerivAt (f1_inv ∘ f1) 1 t := by rw [hEq]; exact hasDerivAt_id t
      exact hcomp.unique h3
    have hne : deriv f1 t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
    -- By IVT on `deriv f1` (continuous and never 0) and `f1 t = t` for `t ≤ r_lo`, `deriv f1 > 0`!
    have hd_cont : Continuous (deriv f1) :=
      hf1_cd.continuous_deriv (by simp)
    have hd0 : deriv f1 (r_lo / 2) = 1 := by
      have hev : f1 =ᶠ[𝓝 (r_lo / 2)] id := by
        filter_upwards [isOpen_Iio.mem_nhds (show r_lo / 2 < r_lo by linarith)] with s hs
        exact hf1_fix s (Or.inl hs.le)
      rw [hev.deriv_eq, deriv_id]
    by_contra hle
    push Not at hle
    have hneg : deriv f1 t < 0 := lt_of_le_of_ne hle hne
    rcases le_total (r_lo / 2) t with hlt | hlt
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hlt hd_cont.continuousOn ⟨hneg.le, by rw [hd0]; norm_num⟩
      have hsne : deriv f1 s ≠ 0 := by
        have h1' := (hf1_cd.differentiable (by simp) s).hasDerivAt
        have h2' := (hf1inv_cd.differentiable (by simp) (f1 s)).hasDerivAt
        have h3' : HasDerivAt (f1_inv ∘ f1) 1 s := by rw [hEq]; exact hasDerivAt_id s
        have hp' := (h2'.comp s h1').unique h3'
        intro h0; rw [h0, mul_zero] at hp'; exact zero_ne_one hp'
      exact hsne hs
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hlt hd_cont.continuousOn ⟨hneg.le, by rw [hd0]; norm_num⟩
      have hsne : deriv f1 s ≠ 0 := by
        have h1' := (hf1_cd.differentiable (by simp) s).hasDerivAt
        have h2' := (hf1inv_cd.differentiable (by simp) (f1 s)).hasDerivAt
        have h3' : HasDerivAt (f1_inv ∘ f1) 1 s := by rw [hEq]; exact hasDerivAt_id s
        have hp' := (h2'.comp s h1').unique h3'
        intro h0; rw [h0, mul_zero] at hp'; exact zero_ne_one hp'
      exact hsne hs
  -- Now construct `H : Euc4 → Euc4` as `(w, v) ↦ ((F(‖w‖, v) / ‖w‖) • w, v)` (smooth, = `id` for `‖w‖ ≤ r_lo` or `‖w‖ ≥ r_top` or `‖v‖² ≥ 1 + ε_v`)!
  let F : ℝ → Euc2 → ℝ := fun t v => (1 - χ v) * t + χ v * f1 t
  have hF_fix : ∀ t v, t ≤ r_lo ∨ r_top ≤ t ∨ 1 + ε_v ≤ ‖v‖ ^ 2 → F t v = t := fun t v h => by
    dsimp only [F]
    rcases h with h1 | h2 | h3
    · rw [hf1_fix t (Or.inl h1)]; ring
    · rw [hf1_fix t (Or.inr h2)]; ring
    · rw [hχ_zero v h3]; ring
  have hF_deriv_pos : ∀ t v, 0 < deriv (fun s => F s v) t := fun t v => by
    have hd : HasDerivAt (fun s => F s v) ((1 - χ v) * 1 + χ v * deriv f1 t) t :=
      ((hasDerivAt_id t).const_mul (1 - χ v)).add
        (((hf1_cd.differentiable (by simp) t).hasDerivAt).const_mul (χ v))
    rw [hd.deriv]
    rcases (hχ_mem v).1.eq_or_lt with h0 | hpos
    · rw [← h0]; norm_num
    · have h1 := (hχ_mem v).2
      nlinarith [hf1_deriv_pos t]
  have hF_strictMono : ∀ v, StrictMono (fun s => F s v) := fun v =>
    strictMono_of_deriv_pos (fun t => hF_deriv_pos t v)
  have hF_surj : ∀ v, Surjective (fun s => F s v) := fun v y => by
    have hcont : Continuous (fun s => F s v) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul hf1_cd.continuous)
    have hlo : F (min r_lo y) v ≤ y := by rw [hF_fix _ _ (Or.inl (min_le_left _ _))]; exact min_le_right _ _
    have hhi : y ≤ F (max r_top y) v := by rw [hF_fix _ _ (Or.inr (Or.inl (le_max_left _ _)))]; exact le_max_right _ _
    have hle : min r_lo y ≤ max r_top y :=
      (min_le_left _ _).trans ((hrlo_lt.trans (hrmax_gt.trans hrtop_gt)).le.trans (le_max_left _ _))
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let H : Euc4 → Euc4 := fun z =>
    let w := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    if ‖w‖ ≤ r_lo / 2 then z else euc2ProdToEuc4 ((F ‖w‖ v / ‖w‖) • w, v)
  have hH_eq_id_out : ∀ z : Euc4,
      (‖(euc4ToEuc2Prod z).1‖ ≤ r_lo ∨ r_top ≤ ‖(euc4ToEuc2Prod z).1‖ ∨ 1 + ε_v ≤ ‖(euc4ToEuc2Prod z).2‖ ^ 2) →
      H z = z := by
    intro z hz
    dsimp only [H]
    split_ifs with hle
    · rfl
    · have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      rw [hF_fix _ _ hz, div_self hpos.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hH_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (H z)).1‖ = F ‖(euc4ToEuc2Prod z).1‖ (euc4ToEuc2Prod z).2 ∧
      (euc4ToEuc2Prod (H z)).2 = (euc4ToEuc2Prod z).2 := by
    intro z
    dsimp only [H]
    split_ifs with hle
    · rw [hF_fix _ _ (Or.inl (by linarith))]; exact ⟨rfl, rfl⟩
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨?_, rfl⟩
      have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hFpos : 0 < F ‖(euc4ToEuc2Prod z).1‖ (euc4ToEuc2Prod z).2 := by
        have h0 : F 0 (euc4ToEuc2Prod z).2 = 0 := hF_fix 0 _ (Or.inl hrlo_pos.le)
        rw [← h0]; exact hF_strictMono _ hpos
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hFpos.le hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hH_cd : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_lo
    · have hev : H =ᶠ[𝓝 z] id := by
        filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt] with q hq
        exact hH_eq_id_out q (Or.inl hq.le)
      exact contDiffAt_id.congr_of_eventuallyEq hev
    · have hpos : r_lo / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hev : H =ᶠ[𝓝 z] fun q =>
          euc2ProdToEuc4 ((F ‖(euc4ToEuc2Prod q).1‖ (euc4ToEuc2Prod q).2 / ‖(euc4ToEuc2Prod q).1‖) •
            (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2) := by
        filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hpos] with q hq
        have hq' : r_lo / 2 < ‖(euc4ToEuc2Prod q).1‖ := hq
        change (if ‖(euc4ToEuc2Prod q).1‖ ≤ r_lo / 2 then q else
          euc2ProdToEuc4 ((F ‖(euc4ToEuc2Prod q).1‖ (euc4ToEuc2Prod q).2 / ‖(euc4ToEuc2Prod q).1‖) •
            (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2)) = _
        rw [ite_eq_right (not_le_of_gt hq')]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
        (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
      have hχq_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => χ (euc4ToEuc2Prod q).2) z :=
        hχ_cd.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt
      have hFq_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => F ‖(euc4ToEuc2Prod q).1‖ (euc4ToEuc2Prod q).2) z :=
        ((contDiffAt_const.sub hχq_cd).mul hnorm_cd).add
          (hχq_cd.mul (hf1_cd.contDiffAt.comp z hnorm_cd))
      have hdiv_cd := hFq_cd.div hnorm_cd (by linarith : ‖(euc4ToEuc2Prod z).1‖ ≠ 0)
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        ((hdiv_cd.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
  -- Show `H` is bijective with everywhere bijective `fderiv`, hence a smooth diffeomorphism of `Euc4`!
  have hH_inj : Injective H := by
    intro z₁ z₂ hEq
    have h2 : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      rw [← (hH_norm z₁).2, ← (hH_norm z₂).2, hEq]
    have hnormEq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
      have hn : F ‖(euc4ToEuc2Prod z₁).1‖ (euc4ToEuc2Prod z₁).2 =
          F ‖(euc4ToEuc2Prod z₂).1‖ (euc4ToEuc2Prod z₂).2 := by
        rw [← (hH_norm z₁).1, ← (hH_norm z₂).1, hEq]
      rw [h2] at hn
      exact (hF_strictMono _).injective hn
    by_cases hle : ‖(euc4ToEuc2Prod z₁).1‖ ≤ r_lo / 2
    · have hle2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ r_lo / 2 := hnormEq ▸ hle
      simpa [H, hle, hle2] using hEq
    · have hle2 : ¬ ‖(euc4ToEuc2Prod z₂).1‖ ≤ r_lo / 2 := hnormEq ▸ hle
      have hpos : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith
      have hFpos : 0 < F ‖(euc4ToEuc2Prod z₁).1‖ (euc4ToEuc2Prod z₁).2 := by
        have h0 : F 0 (euc4ToEuc2Prod z₁).2 = 0 := hF_fix 0 _ (Or.inl hrlo_pos.le)
        rw [← h0]; exact hF_strictMono _ hpos
      have h1 := congrArg (fun q => (euc4ToEuc2Prod q).1) hEq
      simp only [H, ite_eq_right hle, ite_eq_right hle2, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      rw [← hnormEq, ← h2] at h1
      have hw1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
        smul_right_injective Euc2 (div_pos hFpos hpos).ne' h1
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hw1 h2)
  have hH_surj : Surjective H := by
    intro y
    let w := (euc4ToEuc2Prod y).1
    let v := (euc4ToEuc2Prod y).2
    obtain ⟨t, ht⟩ := hF_surj v ‖w‖
    dsimp only at ht
    have ht_nonneg : 0 ≤ t := by
      have h0 : F 0 v = 0 := hF_fix 0 v (Or.inl hrlo_pos.le)
      by_contra hneg; push Not at hneg
      have := hF_strictMono v hneg; linarith [norm_nonneg w]
    by_cases hw0 : ‖w‖ = 0
    · refine ⟨y, ?_⟩
      apply hH_eq_id_out
      exact Or.inl (by rw [show (euc4ToEuc2Prod y).1 = w from rfl, hw0]; exact hrlo_pos.le)
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have ht_pos : 0 < t := by
        by_contra h0; have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht_nonneg
        have hF0 : F t v = 0 := by rw [ht0]; exact hF_fix 0 v (Or.inl hrlo_pos.le)
        rw [hF0] at ht; linarith
      let z : Euc4 := euc2ProdToEuc4 ((t / ‖w‖) • w, v)
      have hz_norm : ‖(euc4ToEuc2Prod z).1‖ = t := by
        simp only [z, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (div_nonneg ht_pos.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
      refine ⟨z, ?_⟩
      by_cases hle : t ≤ r_lo / 2
      · have hFt : F t v = t := hF_fix t v (Or.inl (by linarith))
        have htw : t = ‖w‖ := hFt ▸ ht
        have hzy : z = y := by
          dsimp only [z]; rw [htw, div_self hw_pos.ne', one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod y
        rw [hzy]; exact hH_eq_id_out y (Or.inl (by rw [← htw]; linarith))
      · change (if ‖(euc4ToEuc2Prod z).1‖ ≤ r_lo / 2 then z else
          euc2ProdToEuc4 ((F ‖(euc4ToEuc2Prod z).1‖ (euc4ToEuc2Prod z).2 / ‖(euc4ToEuc2Prod z).1‖) •
            (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) = y
        rw [ite_eq_right (by rwa [hz_norm])]
        have hEq_z1 : (euc4ToEuc2Prod z).1 = (t / ‖w‖) • w := by
          dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hEq_z2 : (euc4ToEuc2Prod z).2 = v := by
          dsimp only [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hz_norm, hEq_z2, ht, hEq_z1, smul_smul,
          show ‖w‖ / t * (t / ‖w‖) = 1 by field_simp [ht_pos.ne', hw_pos.ne'], one_smul]
        exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hH_bij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ H z) := by
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_lo
    · have hev : H =ᶠ[𝓝 z] id := by
        filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt] with q hq
        exact hH_eq_id_out q (Or.inl hq.le)
      rw [hev.fderiv_eq, fderiv_id]; exact bijective_id
    · -- Compute `fderiv ℝ H z` on `(dw, dv)` and show it is injective (lower-triangular in `(w, v)` + radial/tangential split)!
      have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hinj : Injective (fderiv ℝ H z) := by
        intro d₁ d₂ hEq
        suffices h0 : ∀ d : Euc4, fderiv ℝ H z d = 0 → d = 0 by
          have hsub : fderiv ℝ H z (d₁ - d₂) = 0 := by rw [map_sub, hEq, sub_self]
          exact sub_eq_zero.mp (h0 _ hsub)
        intro d hd
        let w := (euc4ToEuc2Prod z).1
        let v := (euc4ToEuc2Prod z).2
        let dw := (euc4ToEuc2Prod d).1
        let dv := (euc4ToEuc2Prod d).2
        -- First: `snd (H q) = snd q`, so `dv = 0`!
        have hdv : dv = 0 := by
          have hsnd : (fun q => (euc4ToEuc2Prod (H q)).2) = fun q => (euc4ToEuc2Prod q).2 :=
            funext fun q => (hH_norm q).2
          have hfd_snd := fderiv_comp z euc4SndCLM.differentiableAt (hH_cd.differentiable (by simp) z)
          have h1 : fderiv ℝ (euc4SndCLM ∘ H) z d = 0 := by
            rw [hfd_snd]; simp [hd]
          have h2 : (euc4SndCLM ∘ H) = euc4SndCLM := funext fun q => (hH_norm q).2
          rw [h2, euc4SndCLM.fderiv] at h1
          exact h1
        -- Second: along the 1D curve `γ(t) := z + t • d = (w + t • dw, v)` (since `dv = 0`),
        -- `d/dt|_{t=0} H(γ(t)) = fderiv H z d = 0`!
        let γ : ℝ → Euc4 := fun t => z + t • d
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ_snd : ∀ t, (euc4ToEuc2Prod (γ t)).2 = v := fun t => by
          change euc4SndCLM (z + t • d) = v
          rw [map_add, map_smul]; change v + t • dv = v; rw [hdv, smul_zero, add_zero]
        have hγ_hd : HasDerivAt γ d 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const d)
          convert h1 using 1
          · funext t; rfl
          · simp
        have hHγ_hd : HasDerivAt (H ∘ γ) 0 0 := by
          have h1 := ((hγ0.symm ▸ (hH_cd.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_hd)
          rw [hγ0, hd] at h1; exact h1
        -- Project onto `‖(H(γ(t))).1‖ = F(‖w + t • dw‖, v)`:
        have hFpos : 0 < F ‖w‖ v := by
          have h0 : F 0 v = 0 := hF_fix 0 v (Or.inl hrlo_pos.le)
          rw [← h0]; exact hF_strictMono v hpos
        have hfstH_hd : HasDerivAt (fun t => (euc4ToEuc2Prod (H (γ t))).1) 0 0 := by
          have h1 := euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hHγ_hd
          convert h1 using 1
          · funext t; rfl
          · exact (map_zero euc4FstCLM).symm
        have hnormH_hd : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖) 0 0 := by
          have hsq : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖ ^ 2) 0 0 := by
            have h1 := hfstH_hd.norm_sq
            convert h1 using 1; simp
          have hposH : 0 < ‖(euc4ToEuc2Prod (H (γ 0))).1‖ ^ 2 := by
            rw [hγ0, (hH_norm z).1]; exact sq_pos_of_pos hFpos
          have hsqrt : HasDerivAt (fun t => Real.sqrt (‖(euc4ToEuc2Prod (H (γ t))).1‖ ^ 2))
              ((1 / (2 * Real.sqrt (‖(euc4ToEuc2Prod (H (γ 0))).1‖ ^ 2))) * 0) 0 :=
            (Real.hasDerivAt_sqrt hposH.ne').comp 0 hsq
          have hEq : (fun t => Real.sqrt (‖(euc4ToEuc2Prod (H (γ t))).1‖ ^ 2)) =
              fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖ := funext fun t => Real.sqrt_sq (norm_nonneg _)
          rw [hEq, mul_zero] at hsqrt; exact hsqrt
        have hlin : HasDerivAt (fun t => (euc4ToEuc2Prod (γ t)).1) dw 0 :=
          euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_hd
        have hnormW_hd : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (γ t)).1‖)
            (inner ℝ w dw / ‖w‖) 0 := by
          have hsq : HasDerivAt (fun t => ‖(euc4ToEuc2Prod (γ t)).1‖ ^ 2) (2 * inner ℝ w dw) 0 := by
            have h1 := hlin.norm_sq
            convert h1 using 1; rw [hγ0]
          have hpos_sq : 0 < ‖(euc4ToEuc2Prod (γ 0)).1‖ ^ 2 := by rw [hγ0]; exact sq_pos_of_pos hpos
          have hsqrt : HasDerivAt (fun t => Real.sqrt (‖(euc4ToEuc2Prod (γ t)).1‖ ^ 2))
              ((1 / (2 * Real.sqrt (‖(euc4ToEuc2Prod (γ 0)).1‖ ^ 2))) * (2 * inner ℝ w dw)) 0 :=
            (Real.hasDerivAt_sqrt hpos_sq.ne').comp 0 hsq
          have hEq : (fun t => Real.sqrt (‖(euc4ToEuc2Prod (γ t)).1‖ ^ 2)) =
              fun t => ‖(euc4ToEuc2Prod (γ t)).1‖ := funext fun t => Real.sqrt_sq (norm_nonneg _)
          rw [hEq, hγ0, Real.sqrt_sq hpos.le] at hsqrt
          convert hsqrt using 1
          change inner ℝ w dw / ‖w‖ = 1 / (2 * ‖w‖) * (2 * inner ℝ w dw)
          field_simp [hpos.ne']
        have hFcomp_hd : HasDerivAt (fun t => F ‖(euc4ToEuc2Prod (γ t)).1‖ v)
            (deriv (fun s => F s v) ‖w‖ * (inner ℝ w dw / ‖w‖)) 0 := by
          have hFd : HasDerivAt (fun s => F s v) (deriv (fun s => F s v) ‖w‖) ‖(euc4ToEuc2Prod (γ 0)).1‖ := by
            rw [hγ0]
            exact (((contDiff_const.mul contDiff_id).add (contDiff_const.mul hf1_cd)).differentiable
              (by simp) ‖w‖).hasDerivAt
          exact hFd.comp 0 hnormW_hd
        have hEq_norm : (fun t => ‖(euc4ToEuc2Prod (H (γ t))).1‖) =
            fun t => F ‖(euc4ToEuc2Prod (γ t)).1‖ v :=
          funext fun t => by rw [(hH_norm (γ t)).1, hγ_snd t]
        rw [hEq_norm] at hnormH_hd
        have hinner0 : inner ℝ w dw = 0 := by
          have hprod0 := hFcomp_hd.unique hnormH_hd
          have hdpos := hF_deriv_pos ‖w‖ v
          have hdiv0 : inner ℝ w dw / ‖w‖ = 0 := (mul_eq_zero.mp hprod0).resolve_left hdpos.ne'
          exact (div_eq_zero_iff.mp hdiv0).resolve_right hpos.ne'
        -- Now compute the derivative of the 1st coordinate `t ↦ (F(‖w + t•dw‖, v) / ‖w + t•dw‖) • (w + t•dw)` at `0`!
        have hscale_hd : HasDerivAt (fun t => F ‖(euc4ToEuc2Prod (γ t)).1‖ v / ‖(euc4ToEuc2Prod (γ t)).1‖) 0 0 := by
          have h1 := hFcomp_hd.div hnormW_hd (by rw [hγ0]; exact hpos.ne')
          convert h1 using 1; rw [hinner0]; ring
        have hprod_hd : HasDerivAt (fun t =>
            (F ‖(euc4ToEuc2Prod (γ t)).1‖ v / ‖(euc4ToEuc2Prod (γ t)).1‖) • (euc4ToEuc2Prod (γ t)).1)
            ((F ‖w‖ v / ‖w‖) • dw) 0 := by
          have h1 := hscale_hd.smul hlin
          convert h1 using 1; simp [hγ0, w]
        have hev_fst : (fun t => (F ‖(euc4ToEuc2Prod (γ t)).1‖ v / ‖(euc4ToEuc2Prod (γ t)).1‖) • (euc4ToEuc2Prod (γ t)).1) =ᶠ[𝓝 (0 : ℝ)]
            fun t => (euc4ToEuc2Prod (H (γ t))).1 := by
          have hcγ : Continuous (fun t => ‖(euc4ToEuc2Prod (γ t)).1‖) :=
            euc4FstCLM.continuous.norm.comp (continuous_const.add (continuous_id.smul continuous_const))
          have h0 : r_lo / 2 < ‖(euc4ToEuc2Prod (γ 0)).1‖ := by rw [hγ0]; linarith
          filter_upwards [(isOpen_lt continuous_const hcγ).mem_nhds h0] with t ht
          symm
          change (euc4ToEuc2Prod (if ‖(euc4ToEuc2Prod (γ t)).1‖ ≤ r_lo / 2 then γ t else
            euc2ProdToEuc4 ((F ‖(euc4ToEuc2Prod (γ t)).1‖ (euc4ToEuc2Prod (γ t)).2 / ‖(euc4ToEuc2Prod (γ t)).1‖) •
              (euc4ToEuc2Prod (γ t)).1, (euc4ToEuc2Prod (γ t)).2))).1 = _
          rw [ite_eq_right (not_le_of_gt ht), euc4ToEuc2Prod_euc2ProdToEuc4, hγ_snd t]
        have hdw_eq := (hfstH_hd.congr_of_eventuallyEq hev_fst).unique hprod_hd
        have hdw0 : dw = 0 := smul_right_injective Euc2 (div_pos hFpos hpos).ne' (by simpa using hdw_eq.symm)
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod d]
        change euc2ProdToEuc4 (dw, dv) = 0
        rw [hdw0, hdv]; exact map_zero euc2ProdToEuc4CLM
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Build smooth inverse `H_inv` of `H` via inverse function theorem on `Euc4`:
  let H_equiv : Euc4 ≃ Euc4 := Equiv.ofBijective H ⟨hH_inj, hH_surj⟩
  let H_inv : Euc4 → Euc4 := H_equiv.symm
  have hHinv_left : ∀ z, H_inv (H z) = z := H_equiv.symm_apply_apply
  have hHinv_right : ∀ z, H (H_inv z) = z := H_equiv.apply_symm_apply
  have hHinv_cd : ContDiff ℝ ∞ H_inv := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := H_inv y
    have hHx : H x = y := hHinv_right y
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ H x)
      (LinearMap.ker_eq_bot.mpr (hH_bij_fd x).1) (LinearMap.range_eq_top.mpr (hH_bij_fd x).2)
    have hsf : HasStrictFDerivAt H (L : Euc4 →L[ℝ] Euc4) x :=
      hH_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph H
    have hy_t : y ∈ loc.target := hHx ▸ loc.mapsTo hsf.mem_toOpenPartialHomeomorph_source
    have hcd_loc : ContDiffAt ℝ ∞ loc.symm y :=
      hHx ▸ hH_cd.contDiffAt.to_localInverse hsf.hasFDerivAt (by simp)
    have hloc : H_inv =ᶠ[𝓝 y] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds hy_t] with z hz
      exact hH_inj ((hHinv_right z).trans (loc.right_inv hz).symm)
    exact hcd_loc.congr_of_eventuallyEq hloc
  -- Check that `H` and `H_inv` fix everything outside the compact support box `K_supp ⊆ W_open`!
  let K_supp : Set Euc4 :=
    {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_top ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ 1 + ε_v}
  have hKsupp_cpt : IsCompact K_supp := by
    have hsub : K_supp ⊆ Metric.closedBall (0 : Euc4) 4 := by
      rintro z ⟨_, h2, h3⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        have := l4Seam_euc2ProdToEuc4_norm_sq (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at this
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1]
    have hKeq : K_supp = {z : Euc4 | r_lo ≤ ‖euc4FstCLM z‖} ∩
        {z : Euc4 | ‖euc4FstCLM z‖ ≤ r_top} ∩
        {z : Euc4 | ‖euc4SndCLM z‖ ^ 2 ≤ 1 + ε_v} := by
      ext z; simp only [K_supp, mem_inter_iff, mem_ofPred_eq]; exact and_assoc.symm
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc4) 4) ?_ hsub
    rw [hKeq]
    exact ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      (isClosed_le euc4FstCLM.continuous.norm continuous_const)).inter
      (isClosed_le (euc4SndCLM.continuous.norm.pow 2) continuous_const)
  have hKsupp_sub_W : K_supp ⊆ W_open := by
    rintro z ⟨h1, h2, h3⟩
    apply hBox_sub_W z (by dsimp only [r_lo] at h1; linarith) (h2.trans hrtop_lt1.le)
    nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
  have hH_maps_Ksupp : MapsTo H K_supp K_supp := by
    rintro z ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, by rw [(hH_norm z).2]; exact h3⟩
    · rw [(hH_norm z).1]
      have := (hF_strictMono (euc4ToEuc2Prod z).2).monotone h1
      rwa [hF_fix r_lo _ (Or.inl le_rfl)] at this
    · rw [(hH_norm z).1]
      have := (hF_strictMono (euc4ToEuc2Prod z).2).monotone h2
      rwa [hF_fix r_top _ (Or.inr (Or.inl le_rfl))] at this
  have hHinv_eq_id_out : ∀ z, z ∉ K_supp → H_inv z = z := fun z hz => by
    have hHz : H z = z := by
      apply hH_eq_id_out; by_contra hnot; push Not at hnot
      exact hz ⟨hnot.1.le, hnot.2.1.le, hnot.2.2.le⟩
    exact (congrArg H_inv hHz).symm.trans (hHinv_left z)
  have hHinv_maps_Ksupp : MapsTo H_inv K_supp K_supp := fun z hz => by
    by_contra hnot
    have := hH_eq_id_out (H_inv z) (by
      by_contra hn; push Not at hn; exact hnot ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩)
    rw [hHinv_right z] at this
    exact hnot (this ▸ hz)
  -- Lift `H` via `Ψ` to a global `Φ : SmoothDiffeo4D M` equal to `id` outside `Ψ '' K_supp`!
  let Φ_fun : M → M := fun x => if x ∈ V_open then Ψ (H (Ψ_inv x)) else x
  let Φ_inv : M → M := fun x => if x ∈ V_open then Ψ (H_inv (Ψ_inv x)) else x
  have hΨ_maps_K : MapsTo Ψ K_supp V_open := fun z hz => hΨ_maps (hKsupp_sub_W hz)
  have hV_cl : IsClosed (Ψ '' K_supp) :=
    (hKsupp_cpt.image_of_continuousOn ((hΨ_cd.mono hWsub).continuousOn.mono hKsupp_sub_W)).isClosed
  have hΦ_out : ∀ x ∉ Ψ '' K_supp, Φ_fun x = x := by
    intro x hx
    dsimp only [Φ_fun]
    split_ifs with hV
    · have hnot : Ψ_inv x ∉ K_supp := fun hm => hx ⟨Ψ_inv x, hm, hΨ_right x hV⟩
      have hH_id : H (Ψ_inv x) = Ψ_inv x := by
        apply hH_eq_id_out; by_contra hn; push Not at hn
        exact hnot ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩
      rw [hH_id, hΨ_right x hV]
    · rfl
  have hΦinv_out : ∀ x ∉ Ψ '' K_supp, Φ_inv x = x := by
    intro x hx
    dsimp only [Φ_inv]
    split_ifs with hV
    · have hnot : Ψ_inv x ∉ K_supp := fun hm => hx ⟨Ψ_inv x, hm, hΨ_right x hV⟩
      rw [hHinv_eq_id_out _ hnot, hΨ_right x hV]
    · rfl
  have hΦ_V : ∀ x ∈ V_open, Φ_fun x ∈ V_open := by
    intro x hx
    by_cases hK : x ∈ Ψ '' K_supp
    · obtain ⟨z, hz, rfl⟩ := hK
      have hEq : Φ_fun (Ψ z) = Ψ (H z) := by
        dsimp only [Φ_fun]; rw [ite_eq_left (hΨ_maps_K hz), hΨ_left z (hKsupp_sub_W hz)]
      rw [hEq]; exact hΨ_maps_K (hH_maps_Ksupp hz)
    · rw [hΦ_out x hK]; exact hx
  have hΦinv_V : ∀ x ∈ V_open, Φ_inv x ∈ V_open := by
    intro x hx
    by_cases hK : x ∈ Ψ '' K_supp
    · obtain ⟨z, hz, rfl⟩ := hK
      have hEq : Φ_inv (Ψ z) = Ψ (H_inv z) := by
        dsimp only [Φ_inv]; rw [ite_eq_left (hΨ_maps_K hz), hΨ_left z (hKsupp_sub_W hz)]
      rw [hEq]; exact hΨ_maps_K (hHinv_maps_Ksupp hz)
    · rw [hΦinv_out x hK]; exact hx
  have hH_maps_W : MapsTo H W_open W_open := fun z hz => by
    by_cases hK : z ∈ K_supp
    · exact hKsupp_sub_W (hH_maps_Ksupp hK)
    · have hH_id : H z = z := by
        apply hH_eq_id_out; by_contra hn; push Not at hn; exact hK ⟨hn.1.le, hn.2.1.le, hn.2.2.le⟩
      rwa [hH_id]
  have hHinv_maps_W : MapsTo H_inv W_open W_open := fun z hz => by
    by_cases hK : z ∈ K_supp
    · exact hKsupp_sub_W (hHinv_maps_Ksupp hK)
    · rwa [hHinv_eq_id_out z hK]
  have hΦ_left : ∀ x, Φ_inv (Φ_fun x) = x := by
    intro x
    by_cases hK : x ∈ Ψ '' K_supp
    · obtain ⟨z, hz, rfl⟩ := hK
      have h1 : Φ_fun (Ψ z) = Ψ (H z) := by
        dsimp only [Φ_fun]; rw [ite_eq_left (hΨ_maps_K hz), hΨ_left z (hKsupp_sub_W hz)]
      rw [h1]
      dsimp only [Φ_inv]
      rw [ite_eq_left (hΨ_maps_K (hH_maps_Ksupp hz)), hΨ_left _ (hKsupp_sub_W (hH_maps_Ksupp hz)), hHinv_left z]
    · rw [hΦ_out x hK, hΦinv_out x hK]
  have hΦ_right : ∀ x, Φ_fun (Φ_inv x) = x := by
    intro x
    by_cases hK : x ∈ Ψ '' K_supp
    · obtain ⟨z, hz, rfl⟩ := hK
      have h1 : Φ_inv (Ψ z) = Ψ (H_inv z) := by
        dsimp only [Φ_inv]; rw [ite_eq_left (hΨ_maps_K hz), hΨ_left z (hKsupp_sub_W hz)]
      rw [h1]
      dsimp only [Φ_fun]
      rw [ite_eq_left (hΨ_maps_K (hHinv_maps_Ksupp hz)), hΨ_left _ (hKsupp_sub_W (hHinv_maps_Ksupp hz)), hHinv_right z]
    · rw [hΦinv_out x hK, hΦ_out x hK]
  have hΦ_smooth : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_fun := by
    intro x
    by_cases hV : x ∈ V_open
    · have hev : Φ_fun =ᶠ[𝓝 x] (Ψ ∘ H ∘ Ψ_inv) := by
        filter_upwards [hVo.mem_nhds hV] with y hy
        dsimp only [Φ_fun, Function.comp_apply]; rw [ite_eq_left hy]
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ ∘ H ∘ Ψ_inv) x :=
        ((hΨ_cd.mono hWsub).contMDiffAt (hWo.mem_nhds (hH_maps_W (hΨinv_maps hV)))).comp x
          (hH_cd.contMDiff.contMDiffAt.comp x (hΨinv_cd.contMDiffAt (hVo.mem_nhds hV)))
      exact hcd.congr_of_eventuallyEq hev
    · have hxnot : x ∉ Ψ '' K_supp := fun hm => hV (image_mono hKsupp_sub_W hm)
      have hev : Φ_fun =ᶠ[𝓝 x] id := by
        filter_upwards [hV_cl.isOpen_compl.mem_nhds hxnot] with y hy
        exact hΦ_out y hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hΦinv_smooth : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv := by
    intro x
    by_cases hV : x ∈ V_open
    · have hev : Φ_inv =ᶠ[𝓝 x] (Ψ ∘ H_inv ∘ Ψ_inv) := by
        filter_upwards [hVo.mem_nhds hV] with y hy
        dsimp only [Φ_inv, Function.comp_apply]; rw [ite_eq_left hy]
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ ∘ H_inv ∘ Ψ_inv) x :=
        ((hΨ_cd.mono hWsub).contMDiffAt (hWo.mem_nhds (hHinv_maps_W (hΨinv_maps hV)))).comp x
          (hHinv_cd.contMDiff.contMDiffAt.comp x (hΨinv_cd.contMDiffAt (hVo.mem_nhds hV)))
      exact hcd.congr_of_eventuallyEq hev
    · have hxnot : x ∉ Ψ '' K_supp := fun hm => hV (image_mono hKsupp_sub_W hm)
      have hev : Φ_inv =ᶠ[𝓝 x] id := by
        filter_upwards [hV_cl.isOpen_compl.mem_nhds hxnot] with y hy
        exact hΦinv_out y hy
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let Φ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := Φ_fun
          invFun := Φ_inv
          left_inv := hΦ_left
          right_inv := hΦ_right
          continuous_toFun := hΦ_smooth.continuous
          continuous_invFun := hΦinv_smooth.continuous }
      contMDiff_fwd := hΦ_smooth
      contMDiff_bwd := hΦinv_smooth }
  refine ⟨Φ, ?_, ?_⟩
  · intro x hx
    apply hΦ_out x
    rintro ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
    apply hx
    refine ⟨e z, ⟨(Q.diskReparam k (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2), ?_, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [(Q.diskReparam k).symm_apply_apply]; dsimp only [r_lo] at hz1; linarith
    · rw [(Q.diskReparam k).symm_apply_apply]; exact hz2.trans_lt hrtop_lt1
    · nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, hεv_le]
  · rw [Set.disjoint_left]
    rintro y ⟨x, hxK, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hlo, hhi, hv1⟩, rfl⟩, hyEq⟩
    let w : Euc2 := (Q.diskReparam k).symm u
    let z_tgt : Euc4 := euc2ProdToEuc4 (w, v)
    have hz_tgt_eq : Ψ z_tgt = S.baseMap (euc2ProdToEuc4 (u, v)) := by
      dsimp only [Ψ, e, z_tgt, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, (Q.diskReparam k).apply_symm_apply]
    have hΦx_eq : Φ_fun x = Ψ z_tgt := hyEq.symm.trans hz_tgt_eq.symm
    have hz_tgt_K : z_tgt ∈ K_ann := by
      change 1 / 2 - 2 * δ ≤ ‖(euc4ToEuc2Prod z_tgt).1‖ ∧ ‖(euc4ToEuc2Prod z_tgt).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z_tgt).2‖ ≤ 1
      dsimp only [z_tgt]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by linarith, hhi, hv1⟩
    have hz_tgt_W : z_tgt ∈ W_open := hKW hz_tgt_K
    have hx_eq : x = Ψ (H_inv z_tgt) := by
      have h1 : x = Φ_inv (Φ_fun x) := (hΦ_left x).symm
      rw [h1, hΦx_eq]
      dsimp only [Φ_inv]
      rw [ite_eq_left (hΨ_maps hz_tgt_W), hΨ_left z_tgt hz_tgt_W]
    -- Compute `H (H_inv z_tgt) = z_tgt`, so `v`-coord of `H_inv z_tgt` is `v` (`‖v‖ ≤ 1`),
    -- hence `χ v = 1`, hence `F (‖w_src‖, v) = f1 ‖w_src‖ = ‖w‖ ≥ 1/2 - δ`!
    let z_src : Euc4 := H_inv z_tgt
    have hHz : H z_src = z_tgt := hHinv_right z_tgt
    have hv_src : (euc4ToEuc2Prod z_src).2 = v := by
      have := (hH_norm z_src).2
      rw [hHz] at this; simpa [z_tgt] using this.symm
    have hw_src_eq : f1 ‖(euc4ToEuc2Prod z_src).1‖ = ‖w‖ := by
      have := (hH_norm z_src).1
      rw [hHz, hv_src] at this
      dsimp only [F] at this
      rw [hχ_one v hv1] at this
      simpa [z_tgt] using this.symm
    -- If `‖w_src‖ ≤ r_max`, then either `‖w_src‖ < 1/2 - δ` (impossible since `f1` pushes `≤ r_max` below `1/2 - δ`!)
    -- or `‖w_src‖ ∈ [1/2 - δ, r_max]` (still `f1 ‖w_src‖ < 1/2 - δ`, contradiction!).
    -- Hence `r_max < ‖w_src‖ ≤ 1`, contradicting `hK_miss_top`!
    have hw_src_gt : r_max < ‖(euc4ToEuc2Prod z_src).1‖ := by
      by_contra hle
      push Not at hle
      by_cases h1 : 1 / 2 - δ ≤ ‖(euc4ToEuc2Prod z_src).1‖
      · have := hf1_push _ h1 hle
        rw [hw_src_eq] at this; linarith
      · push Not at h1
        have hmon : f1 ‖(euc4ToEuc2Prod z_src).1‖ < f1 (1 / 2 - δ) :=
          (strictMono_of_deriv_pos hf1_deriv_pos) h1
        have h2 := hf1_push (1 / 2 - δ) le_rfl hrmax_gt.le
        rw [hw_src_eq] at hmon; linarith
    have hw_src_le1 : ‖(euc4ToEuc2Prod z_src).1‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hfix := hf1_fix _ (Or.inr (hrtop_lt1.le.trans hgt.le))
      rw [hw_src_eq] at hfix; linarith
    exact hK_miss_top z_src hw_src_gt.le hw_src_le1 (hv_src.symm ▸ hv1) (hx_eq ▸ hxK)

/-- **Body-Clear Tubing of a Level-4 Cap into a Balanced Dual Pushoff (`l4Seam_tube_cap_into_balancedDual`)**:
Wraps `smooth_cap_tube_into_cap` (`BKKPR17_18PushDownAndTube4D`) to tube a Level-4 cap `C` into a
target parallel pushoff slice `C_dual` of the balanced dual sphere along an embedded local tubing
chart `φ_tube`, preserving the outer collar of `C` identically and confining the entire resulting
cap framing inside `(C outside B(u₀, δ₀)) ∪ V_out ∪ V_in ∪ tube ∪ C_dual`. -/
theorem l4Seam_tube_cap_into_balancedDual
    {K : Set M} {b b_dual : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (C_dual : SmoothCap4D b_dual)
    {u₀ : Euc2} {δ₀ L wScale : ℝ}
    (hδ₀ : 0 < δ₀) (hu₀ : ‖u₀‖ + 2 * δ₀ < 1)
    (hL : 0 < L) (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    {U_tube : Set Euc4} {φ_tube : Euc4 → M} {V_out V_in : Set M}
    (hUtube_open : IsOpen U_tube) (hVout_open : IsOpen V_out) (hVin_open : IsOpen V_in)
    (hTube_sub : tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube)
    (hφ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ_tube U_tube)
    (hφ_bij : ∀ w ∈ U_tube, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube w) ∘ φ_tube) w))
    (hφ_inj : Set.InjOn φ_tube (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hC_inj_collar : Set.InjOn C.disc.extMap
      {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧ ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hOuter_match : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube (tubeNeck4D 1 L wScale z) = C.disc.extMap (affDisc4D u₀ δ₀ z))
    (hInner_match : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube (tubeNeck4D 1 L wScale z) =
        C_dual.flipV.disc.extMap (euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
    (hTube_K : Disjoint (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) K)
    (hTube_bdy : Disjoint (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) (Set.range b.map))
    (hTube_disj_Ccollar : Disjoint
      (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hDdual_disj_tube : Disjoint
      (C_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hDdual_disj_Ccollar : Disjoint
      (Set.range C_dual.disc.framing)
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hDdual_disj_bdy : Disjoint (Set.range C_dual.disc.framing) (Set.range b.map))
    (hVout_seam : C.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ = δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_out)
    (hVout_K : Disjoint V_out K) (hVout_bdy : Disjoint V_out (Set.range b.map))
    (hVin_seam : Set.range b_dual.map ⊆ V_in)
    (hVin_K : Disjoint V_in K) (hVin_bdy : Disjoint V_in (Set.range b.map))
    (hVin_disj_Ccollar : Disjoint V_in
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) :
    ∃ C' : SmoothCap4D b,
      (∀ p : StandardHandle, (5 / 4 : ℝ) * δ₀ ≤ ‖(p.1 : Euc2) - u₀‖ →
        C'.disc.framing p = C.disc.framing p) ∧
      Set.range C'.disc.framing ⊆
        (C.disc.framing '' {p : StandardHandle | δ₀ ≤ ‖(p.1 : Euc2) - u₀‖}) ∪
        V_out ∪ V_in ∪
        (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
        Set.range C_dual.disc.framing :=
  smooth_cap_tube_into_cap C C_dual hδ₀ hu₀ hL hw0 hw hUtube_open hVout_open hVin_open
    hTube_sub hφ_cd hφ_bij hφ_inj hC_inj_collar hOuter_match hInner_match hTube_K hTube_bdy
    hTube_disj_Ccollar hDdual_disj_tube hDdual_disj_Ccollar hDdual_disj_bdy hVout_seam
    hVout_K hVout_bdy hVin_seam hVin_K hVin_bdy hVin_disj_Ccollar

end ParallelSlicesAndCollarPush

/-! ## Section 3 — Annulus Winding Number, `C^∞` Angle Lift & `flipV` Orientation Alignment -/

section WindingAndAlignment

private lemma l4Seam_contDiffAt_pow (n : ℕ) (w : ℂ) :
    ContDiffAt ℝ ∞ (fun z : ℂ => z ^ n) w := by
  induction n with
  | zero => simpa only [pow_zero] using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (1 : ℂ)) w)
  | succ k ih =>
    have hmul : ContDiffAt ℝ ∞ (fun z : ℂ => (ContinuousLinearMap.mul ℝ ℂ) (z ^ k) z) w :=
      ((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contDiffAt).comp w
        (ih.prodMk contDiffAt_id)
    simpa only [pow_succ, ContinuousLinearMap.mul_apply'] using hmul

private lemma l4Seam_contDiffAt_zpow (q : ℤ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ => z ^ q) w := by
  cases q with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using l4Seam_contDiffAt_pow n w
  | negSucc n =>
    have hEq : (fun z : ℂ => z ^ Int.negSucc n) = fun z : ℂ => (z ^ (n + 1))⁻¹ := by
      funext z; exact zpow_negSucc z n
    rw [hEq]
    exact (l4Seam_contDiffAt_pow (n + 1) w).inv (pow_ne_zero (n + 1) hw)

private lemma l4Seam_contDiffAt_circlePow_radialDirection (q : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (OAIBridge.circlePow q (OAI.DifferentialTopology.radialDirection w)).val) z := by
  have hnorm_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖⁻¹ : ℝ) • w)) z :=
    ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
  have hunit_ne : ((‖z‖⁻¹ : ℝ) • z) ≠ 0 := by
    rw [← norm_pos_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    norm_num
  have hcd : ContDiffAt ℝ ∞ (fun w : ℂ => (((‖w‖⁻¹ : ℝ) • w) ^ q)) z :=
    ContDiffAt.comp (g := fun s : ℂ => s ^ q) (f := fun w : ℂ => ((‖w‖⁻¹ : ℝ) • w))
      z (l4Seam_contDiffAt_zpow q hunit_ne) hnorm_cd
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  rw [OAIBridge.circlePow_val]
  congr 1
  simp only [OAI.DifferentialTopology.radialDirection, dite_eq_left hw, OAI.DifferentialTopology.normalize]

/-- **Annulus Winding Number & `C^∞` Angle Lift (`l4Seam_annulus_angleLift_with_winding`)**:
For any smooth map `F : Euc2 → Euc2` nowhere vanishing on an annulus `{d < ‖u‖ < R}` (`0 < d < 1 < R`),
extracts its exact integer winding number `w : ℤ`, a shrunken annulus `{d' < ‖u‖ < R'}` (`d ≤ d' < 1 < R' ≤ R`),
and a `C^∞` real angle function `θ₀` on `{d' < ‖u‖ < R'}` such that the untwisted unit vector
`l4Disk_complexMulCLM (circlePow (-w) (radialDirection u)) (F u / ‖F u‖)` equals `(cos (θ₀ u), sin (θ₀ u))`! -/
theorem l4Seam_annulus_angleLift_with_winding
    {d R : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R)
    {F : Euc2 → Euc2}
    (hF_cd : ContDiffOn ℝ ∞ F {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R})
    (hF_ne : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → F u ≠ 0) :
    ∃ (w : ℤ) (d' R' : ℝ) (θ₀ : Euc2 → ℝ),
      d ≤ d' ∧ d' < 1 ∧ 1 < R' ∧ R' ≤ R ∧
      ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d' < ‖u‖ ∧ ‖u‖ < R'} ∧
      (∀ u : Euc2, d' < ‖u‖ → ‖u‖ < R' →
        let G := l4Disk_complexMulCLM
          ((OAIBridge.circlePow (-w)
            (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val) (F u)
        Real.cos (θ₀ u) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) ∧
        Real.sin (θ₀ u) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2)) := by
  let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  have hAnn_open : IsOpen Ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  -- Normalized unit vector `U(u) := ‖F u‖⁻¹ • F u` on `Ann`:
  let U : Euc2 → Euc2 := fun u => ‖F u‖⁻¹ • F u
  have hU_cd : ContDiffOn ℝ ∞ U Ann := by
    intro u hu
    have hne : F u ≠ 0 := hF_ne u hu.1 hu.2
    have hnorm_cd : ContDiffAt ℝ ∞ (fun v => ‖F v‖) u :=
      (contDiffAt_norm ℝ hne).comp u (hF_cd.contDiffAt (hAnn_open.mem_nhds hu))
    exact ((hnorm_cd.inv (norm_ne_zero_iff.mpr hne)).smul
      (hF_cd.contDiffAt (hAnn_open.mem_nhds hu))).contDiffWithinAt
  have hU_norm : ∀ u ∈ Ann, ‖U u‖ = 1 := fun u hu => by
    have hpos : 0 < ‖F u‖ := norm_pos_iff.mpr (hF_ne u hu.1 hu.2)
    dsimp only [U]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  -- Restrict `U` to the unit circle `γ(t) = (cos t, sin t)`:
  let γ : ℝ → Euc2 := fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hγ_cd : ContDiff ℝ ∞ γ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin)
  have hγ_norm : ∀ t, ‖γ t‖ = 1 := fun t => by
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp [γ, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (γ t)]
  have hγ_mem : ∀ t, γ t ∈ Ann := fun t => ⟨by rw [hγ_norm t]; exact hd1, by rw [hγ_norm t]; exact hR1⟩
  let c : ℝ → ℝ := fun t => U (γ t) 0
  let s : ℝ → ℝ := fun t => U (γ t) 1
  have hUγ_cd : ContDiff ℝ ∞ (U ∘ γ) :=
    hU_cd.comp_contDiff hγ_cd hγ_mem
  have hc_cd : ContDiff ℝ ∞ c := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hUγ_cd
  have hs_cd : ContDiff ℝ ∞ s := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hUγ_cd
  have hcs_unit : ∀ t, c t ^ 2 + s t ^ 2 = 1 := fun t => by
    have h := euc2_norm_sq_expand (U (γ t))
    rw [hU_norm _ (hγ_mem t), one_pow] at h; exact h.symm
  have hγ_per : ∀ t, γ (t + 2 * Real.pi) = γ t := fun t => by
    ext i; fin_cases i <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨α, w, hα_cd, hα_trig, _, hα_per⟩ :=
    exists_smooth_angle_lift_of_unit_loop hc_cd hs_cd hcs_unit
      (fun t => by dsimp only [c]; rw [hγ_per]) (fun t => by dsimp only [s]; rw [hγ_per])
  -- Untwist on `S¹`: `α₀ t := α t - w * t` is `2π`-periodic and `C^∞`!
  let α₀ : ℝ → ℝ := fun t => α t - (w : ℝ) * t
  have hα₀_cd : ContDiff ℝ ∞ α₀ := hα_cd.sub (contDiff_const.mul contDiff_id)
  have hα₀_per : ∀ t, α₀ (t + 2 * Real.pi) = α₀ t := fun t => by
    dsimp only [α₀]; rw [hα_per t]; ring
  obtain ⟨θ_bdy, hθbdy_cd, _, hθbdy_eq⟩ := exists_smooth_euc2_angle_of_zero_winding hα₀_cd hα₀_per
  -- Define complex untwisted unit map `G_c(u) := U_c(u) * (radialDirection u)^(-w)` and reference
  -- `G_ref(u) := exp(I * θ_bdy (u / ‖u‖))` on `Ann`!
  let uhat : Euc2 → Euc2 := fun u => ‖u‖⁻¹ • u
  have huhat_cd : ContDiffOn ℝ ∞ uhat Ann := by
    intro u hu
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith [hu.1])
    exact (((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id).contDiffWithinAt
  have huhat_norm : ∀ u ∈ Ann, ‖uhat u‖ = 1 := fun u hu => by
    have hpos : 0 < ‖u‖ := by linarith [hu.1]
    dsimp only [uhat]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  let rotC : Euc2 → ℂ := fun u =>
    (OAIBridge.circlePow (-w) (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val
  have hrotC_cd : ContDiffOn ℝ ∞ rotC Ann := by
    intro u hu
    have hne : complexToEuc2CLE_A8.symm u ≠ 0 := by
      rw [← norm_pos_iff, complexToEuc2CLE_A8_symm_norm]; linarith [hu.1]
    exact ((l4Seam_contDiffAt_circlePow_radialDirection (-w) hne).comp u
      complexToEuc2CLE_A8.symm.contDiff.contDiffAt).contDiffWithinAt
  let G_c : Euc2 → ℂ := fun u => rotC u * complexToEuc2CLE_A8.symm (U u)
  let G_ref : Euc2 → ℂ := fun u => Complex.exp ((θ_bdy (uhat u) : ℂ) * Complex.I)
  let H_c : Euc2 → ℂ := fun u => G_c u * (starRingEnd ℂ) (G_ref u)
  have hGc_cd : ContDiffOn ℝ ∞ G_c Ann :=
    hrotC_cd.mul (complexToEuc2CLE_A8.symm.contDiff.comp_contDiffOn hU_cd)
  have hGref_cd : ContDiffOn ℝ ∞ G_ref Ann :=
    Complex.contDiff_exp.comp_contDiffOn
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hθbdy_cd.comp_contDiffOn huhat_cd)).mul contDiffOn_const)
  have hHc_cd : ContDiffOn ℝ ∞ H_c Ann :=
    hGc_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hGref_cd)
  -- Verify `G_c u = G_ref u` (hence `H_c u = 1`) for EVERY `u` on the unit circle `‖u‖ = 1`!
  have hHc_on_S1 : ∀ u : Euc2, ‖u‖ = 1 → H_c u = 1 := by
    intro u hu1
    let z : ℂ := complexToEuc2CLE_A8.symm u
    have hz1 : ‖z‖ = 1 := by rw [complexToEuc2CLE_A8_symm_norm, hu1]
    have hz_ne : z ≠ 0 := by rw [← norm_pos_iff, hz1]; norm_num
    let t : ℝ := Complex.arg z
    have hz_exp : z = Complex.exp ((t : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz1, Complex.ofReal_one, one_mul] at h; exact h.symm
    have hu_eq_γ : u = γ t := by
      have h1 : complexToEuc2CLE_A8 z = u := complexToEuc2CLE_A8.apply_symm_apply u
      rw [← h1, hz_exp]
      ext i; fin_cases i
      · simp [complexToEuc2CLE_A8, mkEuc2, γ, Complex.exp_ofReal_mul_I_re]
      · simp [complexToEuc2CLE_A8, mkEuc2, γ, Complex.exp_ofReal_mul_I_im]
    have huhat_eq : uhat u = γ t := by
      dsimp only [uhat]; rw [hu1, inv_one, one_smul, hu_eq_γ]
    have hθ_val : θ_bdy (uhat u) = α₀ t := by
      rw [huhat_eq]
      have h := hθbdy_eq 1 t (by norm_num)
      simpa [γ] using h
    have hU_exp : complexToEuc2CLE_A8.symm (U u) = Complex.exp ((α t : ℂ) * Complex.I) := by
      rw [hu_eq_γ]
      apply Complex.ext
      · change (Complex.equivRealProdCLM.symm (U (γ t) 0, U (γ t) 1)).re = _
        rw [Complex.exp_ofReal_mul_I_re, (hα_trig t).1]; rfl
      · change (Complex.equivRealProdCLM.symm (U (γ t) 0, U (γ t) 1)).im = _
        rw [Complex.exp_ofReal_mul_I_im, (hα_trig t).2]; rfl
    have hrot_exp : rotC u = Complex.exp (((-(w : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      dsimp only [rotC]
      rw [OAIBridge.circlePow_val]
      have hrad : (OAI.DifferentialTopology.radialDirection z).val = z := by
        simp [OAI.DifferentialTopology.radialDirection, dite_eq_left hz_ne,
          OAI.DifferentialTopology.normalize, hz1]
      change ((OAI.DifferentialTopology.radialDirection z).val) ^ (-w) = _
      rw [hrad, hz_exp, ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    have hGc_eq : G_c u = G_ref u := by
      dsimp only [G_c, G_ref]
      rw [hrot_exp, hU_exp, ← Complex.exp_add, hθ_val]
      congr 1; dsimp only [α₀]; push_cast; ring
    dsimp only [H_c]
    rw [hGc_eq]
    dsimp only [G_ref]
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]
  -- By compactness of `S¹` and `Re(H_c u) = 1 > 0` on `S¹`, find `δ > 0` with `Re(H_c u) > 0` on `{1 - δ < ‖u‖ < 1 + δ}`!
  let O_pos : Set Euc2 := Ann ∩ {u : Euc2 | 0 < (H_c u).re}
  have hOpos_open : IsOpen O_pos :=
    (Complex.continuous_re.comp_continuousOn hHc_cd.continuousOn).isOpen_inter_preimage
      hAnn_open isOpen_Ioi
  have hS1_sub : Metric.sphere (0 : Euc2) 1 ⊆ O_pos := fun u hu => by
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change 0 < (H_c u).re; rw [hHc_on_S1 u hu1]; norm_num
  obtain ⟨η, hη_pos, hη_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open hOpos_open hS1_sub
  let δ : ℝ := min (η / 2) (min ((1 - d) / 2) ((R - 1) / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  let d' : ℝ := 1 - δ
  let R' : ℝ := 1 + δ
  have hd_le : d ≤ d' := by dsimp only [d', δ]; linarith [min_le_right (η / 2) (min ((1 - d) / 2) ((R - 1) / 2)), min_le_left ((1 - d) / 2) ((R - 1) / 2)]
  have hd'_lt : d' < 1 := by dsimp only [d']; linarith
  have hR'_gt : 1 < R' := by dsimp only [R']; linarith
  have hR'_le : R' ≤ R := by dsimp only [R', δ]; linarith [min_le_right (η / 2) (min ((1 - d) / 2) ((R - 1) / 2)), min_le_right ((1 - d) / 2) ((R - 1) / 2)]
  let Ann' : Set Euc2 := {u : Euc2 | d' < ‖u‖ ∧ ‖u‖ < R'}
  have hAnn'_sub_O : Ann' ⊆ O_pos := by
    intro u ⟨h1, h2⟩
    have hpos : 0 < ‖u‖ := by linarith
    let u' : Euc2 := ‖u‖⁻¹ • u
    have hu'_S1 : u' ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [u']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdist : dist u u' < η := by
      rw [dist_eq_norm]
      have hsub : u - u' = (1 - ‖u‖⁻¹) • u := by dsimp only [u']; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have habs_eq : |1 - ‖u‖⁻¹| * ‖u‖ = |‖u‖ - 1| := by
        calc |1 - ‖u‖⁻¹| * ‖u‖ = |1 - ‖u‖⁻¹| * |‖u‖| := by rw [abs_of_pos hpos]
          _ = |(1 - ‖u‖⁻¹) * ‖u‖| := (abs_mul _ _).symm
          _ = |‖u‖ - 1| := by congr 1; field_simp [hpos.ne']
      rw [habs_eq, abs_lt]
      dsimp only [d', R', δ] at h1 h2
      have hδ_lt : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      constructor <;> linarith
    exact hη_sub (mem_thickening_iff.mpr ⟨u', hu'_S1, hdist⟩)
  -- Explicit closed-form `C^∞` angle lift `θ₀ u := θ_bdy (uhat u) + arctan ((H_c u).im / (H_c u).re)`!
  let θ₀ : Euc2 → ℝ := fun u => θ_bdy (uhat u) + Real.arctan ((H_c u).im / (H_c u).re)
  have hAnn'_sub_Ann : Ann' ⊆ Ann := fun u hu => (hAnn'_sub_O hu).1
  have hθ₀_cd : ContDiffOn ℝ ∞ θ₀ Ann' := by
    refine (hθbdy_cd.comp_contDiffOn (huhat_cd.mono hAnn'_sub_Ann)).add ?_
    refine Real.contDiff_arctan.comp_contDiffOn ?_
    refine (Complex.imCLM.contDiff.comp_contDiffOn (hHc_cd.mono hAnn'_sub_Ann)).div
      (Complex.reCLM.contDiff.comp_contDiffOn (hHc_cd.mono hAnn'_sub_Ann)) ?_
    intro u hu; exact (hAnn'_sub_O hu).2.ne'
  refine ⟨w, d', R', θ₀, hd_le, hd'_lt, hR'_gt, hR'_le, hθ₀_cd, ?_⟩
  intro u h1 h2
  have hu' : u ∈ Ann' := ⟨h1, h2⟩
  have huA : u ∈ Ann := hAnn'_sub_Ann hu'
  have hre_pos : 0 < (H_c u).re := (hAnn'_sub_O hu').2
  -- Show `‖G_c u‖ = 1`, `‖G_ref u‖ = 1`, `‖H_c u‖ = 1`, and `G_c u = exp(I * θ₀ u)`!
  have hrot_norm : ‖rotC u‖ = 1 := by
    dsimp only [rotC]; exact unitSphere.unit _
  have hGc_norm : ‖G_c u‖ = 1 := by
    dsimp only [G_c]
    rw [norm_mul, hrot_norm, one_mul, complexToEuc2CLE_A8_symm_norm, hU_norm u huA]
  have hGref_norm : ‖G_ref u‖ = 1 := by
    dsimp only [G_ref]; exact Complex.norm_exp_ofReal_mul_I _
  have hHc_norm : ‖H_c u‖ = 1 := by
    dsimp only [H_c]; rw [norm_mul, hGc_norm, one_mul, Complex.norm_conj, hGref_norm]
  have hHc_sq : (H_c u).re ^ 2 + (H_c u).im ^ 2 = 1 := by
    have h := Complex.sq_norm (H_c u)
    rw [hHc_norm, one_pow, Complex.normSq_apply] at h; nlinarith
  have hHc_exp : H_c u = Complex.exp ((Real.arctan ((H_c u).im / (H_c u).re) : ℂ) * Complex.I) := by
    have hden : Real.sqrt (1 + ((H_c u).im / (H_c u).re) ^ 2) = 1 / (H_c u).re := by
      have hsq : 1 + ((H_c u).im / (H_c u).re) ^ 2 = (1 / (H_c u).re) ^ 2 := by
        field_simp [hre_pos.ne']; linarith [hHc_sq]
      rw [hsq, Real.sqrt_sq (by positivity)]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arctan, hden]
      field_simp [hre_pos.ne']
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arctan, hden]
      field_simp [hre_pos.ne']
  have hGc_exp : G_c u = Complex.exp ((θ₀ u : ℂ) * Complex.I) := by
    have hmul : H_c u * G_ref u = G_c u := by
      dsimp only [H_c]; rw [mul_assoc]
      have h1 : (starRingEnd ℂ) (G_ref u) * G_ref u = 1 := by
        dsimp only [G_ref]; rw [← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
          neg_add_cancel, Complex.exp_zero]
      rw [h1, mul_one]
    rw [← hmul, hHc_exp]
    dsimp only [G_ref, θ₀]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  -- Relate `G := l4Disk_complexMulCLM (rotC u) (F u)` to `G_c u`:
  let G : Euc2 := l4Disk_complexMulCLM (rotC u) (F u)
  have hF_pos : 0 < ‖F u‖ := norm_pos_iff.mpr (hF_ne u huA.1 huA.2)
  have hG_norm : ‖G‖ = ‖F u‖ := by
    dsimp only [G, l4Disk_complexMulCLM_apply]
    rw [complexToEuc2CLE_A8_norm, norm_mul, hrot_norm, one_mul, complexToEuc2CLE_A8_symm_norm]
  have hsqrt : Real.sqrt (G 0 ^ 2 + G 1 ^ 2) = ‖F u‖ := by
    rw [← euc2_norm_sq_expand G, Real.sqrt_sq (norm_nonneg G), hG_norm]
  have hG_div : G = ‖F u‖ • complexToEuc2CLE_A8 (G_c u) := by
    apply complexToEuc2CLE_A8.symm.injective
    rw [map_smul, complexToEuc2CLE_A8.symm_apply_apply]
    dsimp only [G, G_c, U, l4Disk_complexMulCLM_apply]
    rw [complexToEuc2CLE_A8.symm_apply_apply, map_smul, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hF_pos.ne', one_smul]
  change Real.cos (θ₀ u) = G 0 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2) ∧
    Real.sin (θ₀ u) = G 1 / Real.sqrt (G 0 ^ 2 + G 1 ^ 2)
  rw [hsqrt]
  have hG0 : G 0 = ‖F u‖ * Real.cos (θ₀ u) := by
    rw [hG_div, hGc_exp]; simp only [PiLp.smul_apply, smul_eq_mul]
    congr 1
    simp [complexToEuc2CLE_A8, mkEuc2, Complex.exp_ofReal_mul_I_re]
  have hG1 : G 1 = ‖F u‖ * Real.sin (θ₀ u) := by
    rw [hG_div, hGc_exp]; simp only [PiLp.smul_apply, smul_eq_mul]
    congr 1
    simp [complexToEuc2CLE_A8, mkEuc2, Complex.exp_ofReal_mul_I_im]
  exact ⟨by rw [hG0, mul_div_cancel_left₀ _ hF_pos.ne'], by rw [hG1, mul_div_cancel_left₀ _ hF_pos.ne']⟩

/-- **`flipV` Orientation Alignment on an Annulus (`l4Seam_flipV_positive_det`)**:
Given a `SmoothCap4D b` whose core matches a collar diffeomorphism `Φ_inv` on an annulus
`Ann = {d < ‖u‖ < R}`, if `normalBlock4D_A8 (fderiv (Φ_inv ∘ D.disc.extMap) (u, 0))` is
invertible on `Ann`, then EITHER `D` itself OR `D.flipV` has strictly positive normal-block
determinant everywhere on `Ann` — preserving `discCoreMap4D`, `dp_open`, `transverse`,
`no_triple`, `core_match`, and `range framing` identically! -/
theorem l4Seam_flipV_positive_det
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {V_col : Set M} {Φ_inv : M → Euc4} (hVcol_o : IsOpen V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    {d R : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R)
    (hMaps : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col)
    (hDet_ne : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap ≠ 0) :
    ∃ (b' : FramedDiskBoundary M K) (D' : SmoothCap4D b'),
      discCoreMap4D D'.disc = discCoreMap4D D.disc ∧
      range D'.disc.core = range D.disc.core ∧
      range D'.disc.framing = range D.disc.framing ∧
      (∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
        0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) := by
  let Ann : Set Euc2 := {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}
  let W_H : Set Euc4 := D.disc.extMap ⁻¹' V_col
  have hWH_o : IsOpen W_H := hVcol_o.preimage D.disc.contMDiff_extMap.continuous
  have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ D.disc.extMap) W_H :=
    contMDiffOn_iff_contDiffOn.mp
      (hΦinv_cd.comp D.disc.contMDiff_extMap.contMDiffOn (fun _ h => h))
  have hAnn_WH : ∀ u ∈ Ann, euc2ProdToEuc4 (u, 0) ∈ W_H := fun u hu => hMaps u hu.1 hu.2
  have hNB_cd := l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
  let detFn : Euc2 → ℝ := fun u =>
    LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
  have hdet_cont : ContinuousOn detFn Ann := by
    -- Express `det` via the 2×2 matrix entries `A e0 0 * A e1 1 - A e0 1 * A e1 0`:
    have hdet_eq : ∀ u : Euc2, detFn u =
        normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))) (euc2BasisFun 0) 0 *
        normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))) (euc2BasisFun 1) 1 -
        normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))) (euc2BasisFun 0) 1 *
        normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))) (euc2BasisFun 1) 0 := by
      intro u
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      change LinearMap.det A.toLinearMap = _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A.toLinearMap, Matrix.det_fin_two]
      simp only [LinearMap.toMatrix_apply, euc2BasisFun, ContinuousLinearMap.coe_coe,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      dsimp only [A]
      ring
    have hcomp (i j : Fin 2) : ContinuousOn (fun u : Euc2 =>
        normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))) (euc2BasisFun i) j) Ann := by
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
        (hNB_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, trivial⟩))
    exact (((hcomp 0 0).mul (hcomp 1 1)).sub ((hcomp 0 1).mul (hcomp 1 0))).congr fun u _ => hdet_eq u
  -- `Ann` is path-connected (hence connected!), so `detFn` has constant sign on `Ann`!
  have hAnn_conn : IsPreconnected Ann := by
    have hAnn_pc : IsPathConnected Ann := by
      refine ⟨euc2BasisFun 0, ?_, ?_⟩
      · show d < ‖euc2BasisFun 0‖ ∧ ‖euc2BasisFun 0‖ < R
        have h1 : ‖euc2BasisFun 0‖ = 1 := by simp [euc2BasisFun]
        rw [h1]; exact ⟨hd1, hR1⟩
      · intro y hy
        -- First move radially from `e₀` to `‖y‖ • e₀`, then angularly along radius `‖y‖` to `y`!
        have hy_pos : 0 < ‖y‖ := by linarith [hy.1]
        let z_y : ℂ := complexToEuc2CLE_A8.symm y
        have hzy_norm : ‖z_y‖ = ‖y‖ := complexToEuc2CLE_A8_symm_norm y
        let φ : ℝ := Complex.arg z_y
        have hzy_eq : z_y = (‖y‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
          have h := Complex.norm_mul_exp_arg_mul_I z_y; rw [hzy_norm] at h; exact h.symm
        let path : unitInterval → Euc2 := fun t =>
          complexToEuc2CLE_A8 (((1 + (t : ℝ) * (‖y‖ - 1) : ℝ) : ℂ) * Complex.exp ((((t : ℝ) * φ : ℝ) : ℂ) * Complex.I))
        refine ⟨⟨⟨path, ?_⟩, ?_, ?_⟩, fun t => ?_⟩
        · exact complexToEuc2CLE_A8.continuous.comp
            ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))).mul
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const)))
        · dsimp only [path]
          simp only [Set.Icc.coe_zero, zero_mul, add_zero, Complex.ofReal_one, Complex.ofReal_zero, Complex.exp_zero, mul_one]
          exact complexToEuc2CLE_A8_one
        · dsimp only [path]
          simp only [Set.Icc.coe_one, one_mul, add_sub_cancel, ← hzy_eq]
          exact complexToEuc2CLE_A8.apply_symm_apply y
        · have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          have hy1 : d < ‖y‖ := hy.1
          have hy2 : ‖y‖ < R := hy.2
          have hr_lo : d < 1 + (t : ℝ) * (‖y‖ - 1) := by
            rcases ht0.eq_or_lt with h0 | hpos
            · rw [← h0]; linarith
            · have h1 := mul_lt_mul_of_pos_left hy1 hpos
              have h2 := mul_le_mul_of_nonneg_left hd1.le (sub_nonneg.mpr ht1)
              linarith
          have hr_hi : 1 + (t : ℝ) * (‖y‖ - 1) < R := by
            rcases ht0.eq_or_lt with h0 | hpos
            · rw [← h0]; linarith
            · have h1 := mul_lt_mul_of_pos_left hy2 hpos
              have h2 := mul_le_mul_of_nonneg_left hR1.le (sub_nonneg.mpr ht1)
              linarith
          have hnorm_p : ‖path t‖ = 1 + (t : ℝ) * (‖y‖ - 1) := by
            dsimp only [path]
            rw [complexToEuc2CLE_A8_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          change d < ‖path t‖ ∧ ‖path t‖ < R
          rw [hnorm_p]; exact ⟨hr_lo, hr_hi⟩
    exact hAnn_pc.isConnected.isPreconnected
  have he0_mem : euc2BasisFun 0 ∈ Ann := by
    have h1 : ‖euc2BasisFun 0‖ = 1 := by simp [euc2BasisFun]
    exact ⟨by rw [h1]; exact hd1, by rw [h1]; exact hR1⟩
  have hConstSign : (∀ u ∈ Ann, 0 < detFn u) ∨ (∀ u ∈ Ann, detFn u < 0) := by
    have himg : IsPreconnected (detFn '' Ann) := hAnn_conn.image detFn hdet_cont
    by_cases hpos0 : 0 < detFn (euc2BasisFun 0)
    · left; intro u hu
      by_contra hle; push Not at hle
      have hneg : detFn u < 0 := lt_of_le_of_ne hle (hDet_ne u hu.1 hu.2)
      have h0_mem : (0 : ℝ) ∈ detFn '' Ann :=
        himg.Icc_subset (mem_image_of_mem detFn hu) (mem_image_of_mem detFn he0_mem)
          (Set.mem_Icc.mpr ⟨hneg.le, hpos0.le⟩)
      obtain ⟨v, hv, hv0⟩ := h0_mem
      exact hDet_ne v hv.1 hv.2 hv0
    · right; intro u hu
      have hneg0 : detFn (euc2BasisFun 0) < 0 := lt_of_le_of_ne (not_lt.mp hpos0) (hDet_ne _ he0_mem.1 he0_mem.2)
      by_contra hge; push Not at hge
      have hpos : 0 < detFn u := lt_of_le_of_ne hge (Ne.symm (hDet_ne u hu.1 hu.2))
      have h0_mem : (0 : ℝ) ∈ detFn '' Ann :=
        himg.Icc_subset (mem_image_of_mem detFn he0_mem) (mem_image_of_mem detFn hu)
          (Set.mem_Icc.mpr ⟨hneg0.le, hpos.le⟩)
      obtain ⟨v, hv, hv0⟩ := h0_mem
      exact hDet_ne v hv.1 hv.2 hv0
  rcases hConstSign with hAllPos | hAllNeg
  · exact ⟨b, D, rfl, rfl, rfl, fun u h1 h2 => hAllPos u ⟨h1, h2⟩⟩
  · -- Flip normal fiber via `D.flipV`! Its `normalBlock` right-composes by `flipV2CLM` (`det = -1`)!
    have hCoreFlip : discCoreMap4D D.flipV.disc = discCoreMap4D D.disc := by
      funext u
      change D.disc.extMap (flipV4 (euc2ProdToEuc4 (u, 0))) = D.disc.extMap (euc2ProdToEuc4 (u, 0))
      simp [flipV4, flipV2_zero]
    have hCorePt : ∀ u : ClosedD2, D.flipV.disc.core u = D.disc.core u := fun u => by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreFlip]
    refine ⟨b.flipV, D.flipV, hCoreFlip, ?_, D.flipV_range_eq, ?_⟩
    · ext y; simp [hCorePt]
    · intro u h1 h2
      have hFlipEq : normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.flipV.disc.extMap) (euc2ProdToEuc4 (u, 0))) =
          (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp flipV2CLM := by
        have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
          (hH_cd.contDiffAt (hWH_o.mem_nhds (hMaps u h1 h2))).differentiableAt (by simp)
        have hEq0 : flipV4 (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
          simp [flipV4, flipV2_zero]
        have hcomp : fderiv ℝ ((Φ_inv ∘ D.disc.extMap) ∘ flipV4) (euc2ProdToEuc4 (u, 0)) =
            (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0))).comp flipV4CLM := by
          have := (hEq0.symm ▸ hH_diff).hasFDerivAt.comp (euc2ProdToEuc4 (u, 0)) flipV4CLM.hasFDerivAt
          rw [hEq0] at this; exact this.fderiv
        apply ContinuousLinearMap.ext; intro w
        change (euc4ToEuc2Prod (fderiv ℝ ((Φ_inv ∘ D.disc.extMap) ∘ flipV4) (euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4 (0, w)))).2 = _
        rw [hcomp]
        have hfl : flipV4CLM (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, flipV2CLM w) := by
          change flipV4 (euc2ProdToEuc4 (0, w)) = euc2ProdToEuc4 (0, flipV2 w)
          simp [flipV4]
        simp only [ContinuousLinearMap.comp_apply, hfl]; rfl
      rw [hFlipEq]
      change 0 < LinearMap.det
        ((normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap.comp
          flipV2CLM.toLinearMap)
      rw [LinearMap.det_comp]
      have hdet_flip : LinearMap.det flipV2CLM.toLinearMap = -1 := by
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis flipV2CLM.toLinearMap,
          Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, flipV2CLM, flipV2, EuclideanSpace.basisFun_apply,
          EuclideanSpace.basisFun_repr]
      rw [hdet_flip]
      linarith [hAllNeg u ⟨h1, h2⟩]

end WindingAndAlignment

/-! ## Section 4 — Quaternion `SO(4)` Nullhomotopy of Even Rotations, Child-Normal Twist `T_q`, & Stage-3 Parent Gauge -/

section EvenNullhomotopyAndTwists

/-- Left unit-quaternion multiplication `q ↦ (a + j b) q` on `ℂ × ℂ` (`complexTwoSpace`). -/
private def l4Seam_quatLeft (a b : ℂ) : complexTwoSpace →L[ℝ] complexTwoSpace :=
  { toFun := fun p => (a * p.1 - (starRingEnd ℂ) b * p.2, b * p.1 + (starRingEnd ℂ) a * p.2)
    map_add' := fun x y => by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    map_smul' := fun r x => by
      apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, RingHom.id_apply] <;> ring
    cont := by
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)
      · exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd) }

/-- Right unit-quaternion multiplication `q ↦ q (c + j d)` on `ℂ × ℂ` (`complexTwoSpace`). -/
private def l4Seam_quatRight (c d : ℂ) : complexTwoSpace →L[ℝ] complexTwoSpace :=
  { toFun := fun p => (p.1 * c - (starRingEnd ℂ) p.2 * d, p.2 * c + (starRingEnd ℂ) p.1 * d)
    map_add' := fun x y => by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> ring
    map_smul' := fun r x => by
      apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal,
        RingHom.id_apply] <;> ring
    cont := by
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_fst.mul continuous_const).sub
          ((Complex.conjCLE.continuous.comp continuous_snd).mul continuous_const)
      · exact (continuous_snd.mul continuous_const).add
          ((Complex.conjCLE.continuous.comp continuous_fst).mul continuous_const) }

private lemma l4Seam_quatLeft_inv {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    (l4Seam_quatLeft a b).IsInvertible := by
  have hinj : Injective (l4Seam_quatLeft a b) := by
    intro p q hEq
    suffices h0 : ∀ x : complexTwoSpace, l4Seam_quatLeft a b x = 0 → x = 0 by
      have hsub : l4Seam_quatLeft a b (p - q) = 0 := by rw [map_sub, hEq, sub_self]
      exact sub_eq_zero.mp (h0 _ hsub)
    intro x hx
    have h1 : a * x.1 - (starRingEnd ℂ) b * x.2 = 0 := congrArg Prod.fst hx
    have h2 : b * x.1 + (starRingEnd ℂ) a * x.2 = 0 := congrArg Prod.snd hx
    have hns : (starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b = 1 := by
      rw [mul_comm ((starRingEnd ℂ) a) a, mul_comm ((starRingEnd ℂ) b) b, Complex.mul_conj, Complex.mul_conj]
      exact_mod_cast h
    have hx1 : ((starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b) * x.1 = 0 := by
      linear_combination (starRingEnd ℂ) a * h1 + (starRingEnd ℂ) b * h2
    have hx2 : ((starRingEnd ℂ) a * a + (starRingEnd ℂ) b * b) * x.2 = 0 := by
      linear_combination (-b) * h1 + a * h2
    rw [hns, one_mul] at hx1 hx2
    exact Prod.ext hx1 hx2
  exact iso_inj hinj

private lemma l4Seam_quatRight_inv {c d : ℂ} (h : Complex.normSq c + Complex.normSq d = 1) :
    (l4Seam_quatRight c d).IsInvertible := by
  have hinj : Injective (l4Seam_quatRight c d) := by
    intro p q hEq
    suffices h0 : ∀ x : complexTwoSpace, l4Seam_quatRight c d x = 0 → x = 0 by
      have hsub : l4Seam_quatRight c d (p - q) = 0 := by rw [map_sub, hEq, sub_self]
      exact sub_eq_zero.mp (h0 _ hsub)
    intro x hx
    have h1 : x.1 * c - (starRingEnd ℂ) x.2 * d = 0 := congrArg Prod.fst hx
    have h2 : x.2 * c + (starRingEnd ℂ) x.1 * d = 0 := congrArg Prod.snd hx
    have h2c : (starRingEnd ℂ) x.2 * (starRingEnd ℂ) c + x.1 * (starRingEnd ℂ) d = 0 := by
      have := congrArg (starRingEnd ℂ) h2
      simpa [map_add, map_mul, map_zero] using this
    have h1c : (starRingEnd ℂ) x.1 * (starRingEnd ℂ) c - x.2 * (starRingEnd ℂ) d = 0 := by
      have := congrArg (starRingEnd ℂ) h1
      simpa [map_sub, map_mul, map_zero] using this
    have hns : c * (starRingEnd ℂ) c + d * (starRingEnd ℂ) d = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h
    have hx1 : (c * (starRingEnd ℂ) c + d * (starRingEnd ℂ) d) * x.1 = 0 := by
      linear_combination (starRingEnd ℂ) c * h1 + d * h2c
    have hx2 : (c * (starRingEnd ℂ) c + d * (starRingEnd ℂ) d) * x.2 = 0 := by
      linear_combination (starRingEnd ℂ) c * h2 - d * h1c
    rw [hns, one_mul] at hx1 hx2
    exact Prod.ext hx1 hx2
  exact iso_inj hinj

/-- **Quaternion `SO(4)` Nullhomotopy of Even Normal Rotations (`l4Seam_normalRotation_even_nullhomotopic`)**:
For EVERY integer `q : ℤ`, the loop `u ↦ normalRotation (OAIBridge.circlePow (2 * q) u)` is
homotopic to the constant identity `1` inside `isomorphismLocus complexTwoSpace complexTwoSpace` (`GL(4, ℝ)`). -/
theorem l4Seam_normalRotation_even_nullhomotopic (q : ℤ) :
    HomotopicOn (fun u : unitCircle => normalRotation (OAIBridge.circlePow (2 * q) u))
      (fun _ => 1) Set.univ (isomorphismLocus complexTwoSpace complexTwoSpace) := by
  -- Step 1: Prove the base case `q = 1` (`circlePow 2`) via unit-quaternion left/right multiplication!
  have hBase : HomotopicOn (fun u : unitCircle => normalRotation (OAIBridge.circlePow 2 u))
      (fun _ => 1) Set.univ (isomorphismLocus complexTwoSpace complexTwoSpace) := by
    let a : ℝ × unitCircle → ℂ := fun p => (Real.cos (p.1 * (Real.pi / 2)) : ℂ) * (starRingEnd ℂ) p.2.val
    let b : ℝ × unitCircle → ℂ := fun p => (Real.sin (p.1 * (Real.pi / 2)) : ℂ)
    let c : ℝ × unitCircle → ℂ := fun p => (Real.cos (p.1 * (Real.pi / 2)) : ℂ) * p.2.val
    let d : ℝ × unitCircle → ℂ := fun p => -(Real.sin (p.1 * (Real.pi / 2)) : ℂ)
    let H : ℝ × unitCircle → complexTwoSpace →L[ℝ] complexTwoSpace :=
      fun p => (l4Seam_quatLeft (a p) (b p)).comp (l4Seam_quatRight (c p) (d p))
    have hnorm_ab : ∀ p : ℝ × unitCircle, Complex.normSq (a p) + Complex.normSq (b p) = 1 := fun p => by
      have hu1 : Complex.normSq p.2.val = 1 := by
        rw [Complex.normSq_eq_norm_sq, unitSphere.unit, one_pow]
      dsimp only [a, b]
      rw [map_mul, Complex.normSq_conj, hu1, mul_one, Complex.normSq_ofReal, Complex.normSq_ofReal]
      simpa [sq] using Real.cos_sq_add_sin_sq (p.1 * (Real.pi / 2))
    have hnorm_cd : ∀ p : ℝ × unitCircle, Complex.normSq (c p) + Complex.normSq (d p) = 1 := fun p => by
      have hu1 : Complex.normSq p.2.val = 1 := by
        rw [Complex.normSq_eq_norm_sq, unitSphere.unit, one_pow]
      dsimp only [c, d]
      rw [map_mul, hu1, mul_one, Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_ofReal]
      simpa [sq] using Real.cos_sq_add_sin_sq (p.1 * (Real.pi / 2))
    have hH_inv : ∀ p : ℝ × unitCircle, (H p).IsInvertible := fun p =>
      (l4Seam_quatLeft_inv (hnorm_ab p)).comp (l4Seam_quatRight_inv (hnorm_cd p))
    -- Express `l4Seam_quatLeft` and `l4Seam_quatRight` via continuous operator-valued linear maps so `H` is continuous:
    have hH_cont : Continuous H := by
      -- On finite-dimensional `complexTwoSpace`, continuity into `→L[ℝ]` follows from continuity on basis/generators,
      -- or directly via `ContinuousLinearMap.compL` and scalar-mul CLMs!
      let mulC : ℂ → (ℂ →L[ℝ] ℂ) := fun z => (ContinuousLinearMap.mul ℝ ℂ) z
      have hmulC_cont : Continuous mulC := (ContinuousLinearMap.mul ℝ ℂ).continuous
      have hL_eq : ∀ z w : ℂ, l4Seam_quatLeft z w =
          (ContinuousLinearMap.inl ℝ ℂ ℂ).comp
            (((mulC z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
              ((mulC ((starRingEnd ℂ) w)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) +
          (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
            (((mulC w).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
              ((mulC ((starRingEnd ℂ) z)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) := by
        intro z w; apply ContinuousLinearMap.ext; intro x; apply Prod.ext <;> simp [l4Seam_quatLeft, mulC]
      have hR_eq : ∀ z w : ℂ, l4Seam_quatRight z w =
          (ContinuousLinearMap.inl ℝ ℂ ℂ).comp
            (((mulC z).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
              ((mulC w).comp (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))) +
          (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
            (((mulC z).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) +
              ((mulC w).comp (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))) := by
        intro z w; apply ContinuousLinearMap.ext; intro x
        apply Prod.ext <;> simp [l4Seam_quatRight, mulC, mul_comm]
      have ha_c : Continuous a :=
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_fst.mul continuous_const))).mul
          (Complex.conjCLE.continuous.comp (continuous_subtype_val.comp continuous_snd))
      have hb_c : Continuous b :=
        Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_fst.mul continuous_const))
      have hc_c : Continuous c :=
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_fst.mul continuous_const))).mul
          (continuous_subtype_val.comp continuous_snd)
      have hd_c : Continuous d := hb_c.neg
      have hL_c : Continuous (fun p => l4Seam_quatLeft (a p) (b p)) := by
        simp_rw [hL_eq]
        exact (ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inl ℝ ℂ ℂ)).continuous.comp
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)).continuous.comp (hmulC_cont.comp ha_c) |>.sub
            (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ)).continuous.comp
              (hmulC_cont.comp (Complex.conjCLE.continuous.comp hb_c)))) |>.add
          ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inr ℝ ℂ ℂ)).continuous.comp
            (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)).continuous.comp (hmulC_cont.comp hb_c) |>.add
              (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ)).continuous.comp
                (hmulC_cont.comp (Complex.conjCLE.continuous.comp ha_c)))))
      have hR_c : Continuous (fun p => l4Seam_quatRight (c p) (d p)) := by
        simp_rw [hR_eq]
        exact (ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inl ℝ ℂ ℂ)).continuous.comp
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)).continuous.comp (hmulC_cont.comp hc_c) |>.sub
            (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip
                (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).continuous.comp (hmulC_cont.comp hd_c))) |>.add
          ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inr ℝ ℂ ℂ)).continuous.comp
            (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ)).continuous.comp (hmulC_cont.comp hc_c) |>.add
              (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip
                  (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).continuous.comp (hmulC_cont.comp hd_c))))
      exact hL_c.clm_comp hR_c
    -- Evaluate `H` at `t = 0` (`normalRotation (circlePow 2 u)`) and `t = 1` (constant `H_1`!):
    let H₁ : complexTwoSpace →L[ℝ] complexTwoSpace :=
      (l4Seam_quatLeft 0 1).comp (l4Seam_quatRight 0 (-1))
    have hH₁_inv : H₁.IsInvertible :=
      (l4Seam_quatLeft_inv (by simp)).comp (l4Seam_quatRight_inv (by simp))
    have hH_0 : ∀ u : unitCircle, H (0, u) = normalRotation (OAIBridge.circlePow 2 u) := by
      intro u
      apply ContinuousLinearMap.ext; intro x
      have hu_inv : (starRingEnd ℂ) u.val * u.val = 1 := by
        rw [mul_comm, Complex.mul_conj]
        exact_mod_cast (by rw [Complex.normSq_eq_norm_sq, unitSphere.unit, one_pow] : Complex.normSq u.val = 1)
      have hu2 : (OAIBridge.circlePow 2 u).val = u.val * u.val := by
        rw [OAIBridge.circlePow_val]; norm_num; ring
      dsimp only [H, a, b, c, d]
      rw [zero_mul, Real.cos_zero, Real.sin_zero]
      apply Prod.ext
      · simp only [ContinuousLinearMap.comp_apply, l4Seam_quatLeft, l4Seam_quatRight,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_one,
          Complex.ofReal_zero, one_mul, neg_zero, mul_zero, sub_zero, add_zero, map_zero, zero_mul,
          normalRotation, planeRotation]
        calc (starRingEnd ℂ) u.val * (x.1 * u.val) = ((starRingEnd ℂ) u.val * u.val) * x.1 := by ring
          _ = x.1 := by rw [hu_inv, one_mul]
      · change ((0 : ℂ) * _ + (starRingEnd ℂ) ((1 : ℂ) * (starRingEnd ℂ) u.val) *
            (x.2 * ((1 : ℂ) * u.val) + (starRingEnd ℂ) x.1 * (-(0 : ℂ)))) =
          (OAIBridge.circlePow 2 u).val * x.2
        rw [hu2]
        simp only [one_mul, neg_zero, mul_zero, add_zero, zero_mul, zero_add, Complex.conj_conj]
        ring
    have hH_1 : ∀ u : unitCircle, H (1, u) = H₁ := by
      intro u
      dsimp only [H, H₁, a, b, c, d]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    -- Re-anchor `H(t, u)` by composing with `(H(t, 1))⁻¹`? Even simpler: `H₁` is `conj × conj` (`H₁² = 1`),
    -- so `H_norm(t, u) := H(t, u) ∘L (H(t, 1))⁻¹` starts at `H(0, u) ∘L 1 = normalRotation (u²)` and ends at `H₁ ∘L H₁⁻¹ = 1`!
    let H_norm : ℝ × unitCircle → complexTwoSpace →L[ℝ] complexTwoSpace :=
      fun p => (H p).comp (H (p.1, 1)).inverse
    have hHnorm_cont : ContinuousOn H_norm (timeInterval ×ˢ Set.univ) :=
      hH_cont.continuousOn.clm_comp
        (cont_glinv.comp (hH_cont.comp (continuous_fst.prodMk continuous_const)).continuousOn
          (fun p _ => hH_inv (p.1, 1)))
    refine ⟨H_norm, hHnorm_cont, fun p _ => (hH_inv p).comp (hH_inv (p.1, 1)).inverse, ?_, ?_, fun _ _ _ _ h => h.elim⟩
    · intro u _
      change (H (0, u)).comp (H (0, 1)).inverse = normalRotation (OAIBridge.circlePow 2 u)
      rw [hH_0 u, hH_0 1]
      have h1 : normalRotation (OAIBridge.circlePow 2 (1 : unitCircle)) = 1 := by
        apply ContinuousLinearMap.ext; intro x
        have hp : OAIBridge.circlePow 2 (1 : unitCircle) = 1 := by
          apply Subtype.ext; rw [OAIBridge.circlePow_val]; change (1 : ℂ) ^ (2 : ℤ) = 1; norm_num
        rw [hp]; apply Prod.ext <;> simp [normalRotation, planeRotation]
      rw [h1]
      apply ContinuousLinearMap.ext; intro x
      have := (iso_one complexTwoSpace).self_apply_inverse x
      have hinv1 : (1 : complexTwoSpace →L[ℝ] complexTwoSpace).inverse x = x := by
        simpa using this
      simp [hinv1]
    · intro u _
      change (H (1, u)).comp (H (1, 1)).inverse = 1
      rw [hH_1 u, hH_1 1]
      apply ContinuousLinearMap.ext; intro x
      exact hH₁_inv.self_apply_inverse x
  -- Step 2: Deduce `circlePow (2 * q)` for ALL `q : ℤ` by `Int.induction_on` + `HomotopicOn.composeLinearMap`!
  have hInv : HomotopicOn (fun u : unitCircle => normalRotation (OAIBridge.circlePow (-2) u))
      (fun _ => 1) Set.univ (isomorphismLocus complexTwoSpace complexTwoSpace) := by
    obtain ⟨G, hG⟩ := hBase
    refine ⟨fun p => (G p).inverse, cont_glinv.comp hG.continuousOn hG.mapsTo,
      fun p hp => (hG.mapsTo hp).inverse, ?_, ?_, fun _ _ _ _ h => h.elim⟩
    · intro u hu
      have h0 : G (0, u) = normalRotation (OAIBridge.circlePow 2 u) := hG.initial hu
      change (G (0, u)).inverse = normalRotation (OAIBridge.circlePow (-2) u)
      rw [h0]
      have hmul : (normalRotation (OAIBridge.circlePow 2 u)).comp
          (normalRotation (OAIBridge.circlePow (-2) u)) = 1 := by
        apply ContinuousLinearMap.ext; intro x; apply Prod.ext
        · rfl
        · change (OAIBridge.circlePow 2 u).val * ((OAIBridge.circlePow (-2) u).val * x.2) = x.2
          rw [← mul_assoc, OAIBridge.circlePow_val, OAIBridge.circlePow_val,
            ← zpow_add₀ (unitSphere.ne u), add_neg_cancel, zpow_zero, one_mul]
      apply ContinuousLinearMap.ext; intro x
      have h1 := congrArg (fun T : complexTwoSpace →L[ℝ] complexTwoSpace =>
        (normalRotation (OAIBridge.circlePow 2 u)).inverse (T x)) hmul
      have hinv_l := (h0 ▸ hG.mapsTo ⟨zero_mem_timeInterval, hu⟩).inverse_apply_self
      simpa [hinv_l] using h1.symm
    · intro u hu
      have h1 : G (1, u) = 1 := hG.final hu
      change (G (1, u)).inverse = 1
      rw [h1]
      apply ContinuousLinearMap.ext; intro x
      simpa using (iso_one complexTwoSpace).self_apply_inverse x
  have hMul (a b : ℤ) (u : unitCircle) :
      (normalRotation (OAIBridge.circlePow a u)).comp (normalRotation (OAIBridge.circlePow b u)) =
        normalRotation (OAIBridge.circlePow (a + b) u) := by
    apply ContinuousLinearMap.ext; intro x; apply Prod.ext
    · rfl
    · change (OAIBridge.circlePow a u).val * ((OAIBridge.circlePow b u).val * x.2) =
        (OAIBridge.circlePow (a + b) u).val * x.2
      rw [← mul_assoc, OAIBridge.circlePow_val, OAIBridge.circlePow_val, OAIBridge.circlePow_val,
        zpow_add₀ (unitSphere.ne u)]
  induction q using Int.induction_on with
  | zero =>
    have h0 : (fun u : unitCircle => normalRotation (OAIBridge.circlePow (2 * (0 : ℤ)) u)) = fun _ => 1 := by
      funext u; apply ContinuousLinearMap.ext; intro x
      apply Prod.ext <;> simp [normalRotation, OAIBridge.circlePow_zero, planeRotation]
    rw [h0]
    exact HomotopicOn.refl continuousOn_const (fun _ _ => iso_one _)
  | succ m ih =>
    have hstep := ih.composeLinearMap hBase
    refine hstep.congrNear (fun u _ => ?_) (fun _ _ => by apply ContinuousLinearMap.ext; intro x; rfl)
    have hEq : 2 * ((m : ℤ) + 1) = 2 * (m : ℤ) + 2 := by ring
    rw [hEq, ← hMul (2 * (m : ℤ)) 2 u]
  | pred m ih =>
    have hstep := ih.composeLinearMap hInv
    refine hstep.congrNear (fun u _ => ?_) (fun _ _ => by apply ContinuousLinearMap.ext; intro x; rfl)
    have hEq : 2 * (-(m : ℤ) - 1) = 2 * (-(m : ℤ)) + (-2) := by ring
    rw [hEq, ← hMul (2 * (-(m : ℤ))) (-2) u]

/-- **Even Normal Rotations Preserve `HasNullFrameLoop` (`l4Seam_evenTwist_preserves_hasNullFrameLoop`)**:
For any regular outlet germ `f` satisfying `HasNullFrameLoop f` and any `q : ℤ`, post-twisting
the child normal coordinates by `rotateNormal (OAIBridge.circlePow (2 * q))` preserves
`HasNullFrameLoop` unconditionally! -/
theorem l4Seam_evenTwist_preserves_hasNullFrameLoop
    (f : ambientSelfMap) (hf : ∀ u : unitCircle, LocalDiffeoAt f (circleInPlane u))
    (hnull : HasNullFrameLoop f) (q : ℤ) :
    HasNullFrameLoop (f ∘ rotateNormal (OAIBridge.circlePow (2 * q))) := by
  have hsm : ∀ u : unitCircle, SmoothAt (OAIBridge.circlePow (2 * q)) u :=
    OAIBridge.smoothAt_circlePow (2 * q)
  have hrot := (swarm_outlet_child_rotation f hf (OAIBridge.circlePow (2 * q)) hsm).2
  have hff : HomotopicOn (differential f ∘ circleInPlane) (differential f ∘ circleInPlane)
      Set.univ (isomorphismLocus complexTwoSpace complexTwoSpace) :=
    HomotopicOn.refl hnull.cont hnull.maps
  have hcomp := hff.composeLinearMap (l4Seam_normalRotation_even_nullhomotopic q)
  obtain ⟨v, hv, hh⟩ := hnull
  refine ⟨v, hv, ?_⟩
  refine (hcomp.congrNear (fun u _ => ?_) (fun u _ => ?_)).trans hh
  · exact hrot u
  · apply ContinuousLinearMap.ext; intro w; rfl

/-- **Explicit `C^∞` `SO(4)` Quaternion Isotopy of Even Normal Rotations (`l4Seam_evenTwist_smooth_SO4_isotopy`)**:
For EVERY integer `q : ℤ`, constructs an explicit `C^∞` map
`H : ℝ × ℂ → (complexTwoSpace →L[ℝ] complexTwoSpace)` on `ℝ × {z : ℂ | z ≠ 0}` via left/right
unit-quaternion multiplication such that:
1. `H (t, z)` is invertible (`IsInvertible`) for EVERY `(t, z)` with `z ≠ 0`,
2. For EVERY `t ≤ 0` and `u : unitCircle`, `H (t, u.val) = normalRotation (OAIBridge.circlePow (2 * q) u)`,
3. For EVERY `t ≥ 1` and `u : unitCircle`, `H (t, u.val) = 1`!
(Note: unlike a naive `GL⁺(2, ℝ)` twist fixing `{w = 0}`, which cannot deform `circlePow (2 * q)`
to `1` when `q ≠ 0`, this genuine 4D `SO(4)` quaternion isotopy has zero branch cuts, is
`2π`-periodic in `u`, and is `C^∞` everywhere on `ℝ × (ℂ \ {0})`!) -/
theorem l4Seam_evenTwist_smooth_SO4_isotopy (q : ℤ) :
    ∃ H : ℝ × ℂ → (complexTwoSpace →L[ℝ] complexTwoSpace),
      ContDiffOn ℝ ∞ H (Set.univ ×ˢ {z : ℂ | z ≠ 0}) ∧
      (∀ t : ℝ, ∀ z : ℂ, z ≠ 0 → (H (t, z)).IsInvertible) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ u : unitCircle,
        H (t, u.val) = normalRotation (OAIBridge.circlePow (2 * q) u)) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ z : ℂ, z ≠ 0 → H (t, z) = 1) := by
  let θ : ℝ → ℝ := fun t => Real.smoothTransition t * (Real.pi / 2)
  have hθ_cd : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.mul contDiff_const
  let uq : ℂ → ℂ := fun z => ((‖z‖⁻¹ : ℝ) • z) ^ q
  have huq_cd : ContDiffOn ℝ ∞ uq {z : ℂ | z ≠ 0} := by
    intro z hz
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖⁻¹ : ℝ) • w)) z :=
      ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
    have hunit_ne : ((‖z‖⁻¹ : ℝ) • z) ≠ 0 := by
      rw [← norm_pos_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      norm_num
    have hzpow : ContDiffAt ℝ ∞ (fun w : ℂ => w ^ q) ((‖z‖⁻¹ : ℝ) • z) :=
      l4Seam_contDiffAt_zpow q hunit_ne
    exact (ContDiffAt.comp (g := fun s : ℂ => s ^ q) (f := fun w : ℂ => ((‖w‖⁻¹ : ℝ) • w))
      z hzpow hnorm_cd).contDiffWithinAt
  have huq_norm : ∀ z : ℂ, z ≠ 0 → ‖uq z‖ = 1 := fun z hz => by
    dsimp only [uq]
    rw [norm_zpow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_zpow]
  let a : ℝ × ℂ → ℂ := fun p => (Real.cos (θ p.1) : ℂ) * (starRingEnd ℂ) (uq p.2)
  let b : ℝ × ℂ → ℂ := fun p => (Real.sin (θ p.1) : ℂ)
  let c : ℝ × ℂ → ℂ := fun p => (Real.cos (θ p.1) : ℂ) * uq p.2
  let d : ℝ × ℂ → ℂ := fun p => -(Real.sin (θ p.1) : ℂ)
  let e1 : ℝ × ℂ → ℂ := fun p => (Real.cos (θ p.1) : ℂ)
  let H : ℝ × ℂ → (complexTwoSpace →L[ℝ] complexTwoSpace) := fun p =>
    ((l4Seam_quatLeft (a p) (b p)).comp (l4Seam_quatRight (c p) (d p))).comp
      ((l4Seam_quatRight (e1 p) (b p)).comp (l4Seam_quatLeft (e1 p) (d p)))
  have hS_open : IsOpen (Set.univ ×ˢ {z : ℂ | z ≠ 0} : Set (ℝ × ℂ)) :=
    isOpen_univ.prod isOpen_ne
  have hcos_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (Real.cos (θ p.1) : ℂ)) (Set.univ ×ˢ {z : ℂ | z ≠ 0}) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hθ_cd.comp contDiff_fst))).contDiffOn
  have hsin_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (Real.sin (θ p.1) : ℂ)) (Set.univ ×ˢ {z : ℂ | z ≠ 0}) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (hθ_cd.comp contDiff_fst))).contDiffOn
  have huq_p_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => uq p.2) (Set.univ ×ˢ {z : ℂ | z ≠ 0}) :=
    huq_cd.comp contDiffOn_snd (fun _ hp => (by exact hp.2))
  have ha_cd : ContDiffOn ℝ ∞ a (Set.univ ×ˢ {z : ℂ | z ≠ 0}) :=
    hcos_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn huq_p_cd)
  have hb_cd : ContDiffOn ℝ ∞ b (Set.univ ×ˢ {z : ℂ | z ≠ 0}) := hsin_cd
  have hc_cd : ContDiffOn ℝ ∞ c (Set.univ ×ˢ {z : ℂ | z ≠ 0}) := hcos_cd.mul huq_p_cd
  have hd_cd : ContDiffOn ℝ ∞ d (Set.univ ×ˢ {z : ℂ | z ≠ 0}) := hsin_cd.neg
  -- Express `l4Seam_quatLeft` and `l4Seam_quatRight` as `C^∞` operator-valued linear combinations:
  let mulC : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.mul ℝ ℂ
  have hL_cd : ∀ {f g : ℝ × ℂ → ℂ},
      ContDiffOn ℝ ∞ f (Set.univ ×ˢ {z : ℂ | z ≠ 0}) →
      ContDiffOn ℝ ∞ g (Set.univ ×ˢ {z : ℂ | z ≠ 0}) →
      ContDiffOn ℝ ∞ (fun p => l4Seam_quatLeft (f p) (g p)) (Set.univ ×ˢ {z : ℂ | z ≠ 0}) := by
    intro f g hf hg
    have hEq : (fun p => l4Seam_quatLeft (f p) (g p)) = fun p =>
        (ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inl ℝ ℂ ℂ))
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)) (mulC (f p)) -
            ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ))
              (mulC ((starRingEnd ℂ) (g p)))) +
        (ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inr ℝ ℂ ℂ))
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)) (mulC (g p)) +
            ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ))
              (mulC ((starRingEnd ℂ) (f p)))) := by
      funext p; apply ContinuousLinearMap.ext; intro x; apply Prod.ext <;> simp [l4Seam_quatLeft, mulC]
    rw [hEq]
    refine ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inl ℝ ℂ ℂ)).contDiff.comp_contDiffOn
      ((((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)).contDiff.comp_contDiffOn
          (mulC.contDiff.comp_contDiffOn hf)).sub
        (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ)).contDiff.comp_contDiffOn
          (mulC.contDiff.comp_contDiffOn (Complex.conjCLE.contDiff.comp_contDiffOn hg))))).add
      ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inr ℝ ℂ ℂ)).contDiff.comp_contDiffOn
        ((((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)).contDiff.comp_contDiffOn
            (mulC.contDiff.comp_contDiffOn hg)).add
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ)).contDiff.comp_contDiffOn
            (mulC.contDiff.comp_contDiffOn (Complex.conjCLE.contDiff.comp_contDiffOn hf)))))
  have hR_cd : ∀ {f g : ℝ × ℂ → ℂ},
      ContDiffOn ℝ ∞ f (Set.univ ×ˢ {z : ℂ | z ≠ 0}) →
      ContDiffOn ℝ ∞ g (Set.univ ×ˢ {z : ℂ | z ≠ 0}) →
      ContDiffOn ℝ ∞ (fun p => l4Seam_quatRight (f p) (g p)) (Set.univ ×ˢ {z : ℂ | z ≠ 0}) := by
    intro f g hf hg
    have hEq : (fun p => l4Seam_quatRight (f p) (g p)) = fun p =>
        (ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inl ℝ ℂ ℂ))
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)) (mulC (f p)) -
            ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip
              (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (mulC (g p))) +
        (ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inr ℝ ℂ ℂ))
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ)) (mulC (f p)) +
            ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip
              (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) (mulC (g p))) := by
      funext p; apply ContinuousLinearMap.ext; intro x; apply Prod.ext <;> simp [l4Seam_quatRight, mulC, mul_comm]
    rw [hEq]
    refine ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inl ℝ ℂ ℂ)).contDiff.comp_contDiffOn
      ((((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.fst ℝ ℂ ℂ)).contDiff.comp_contDiffOn
          (mulC.contDiff.comp_contDiffOn hf)).sub
        (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip
          (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).contDiff.comp_contDiffOn
          (mulC.contDiff.comp_contDiffOn hg)))).add
      ((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ complexTwoSpace (ContinuousLinearMap.inr ℝ ℂ ℂ)).contDiff.comp_contDiffOn
        ((((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip (ContinuousLinearMap.snd ℝ ℂ ℂ)).contDiff.comp_contDiffOn
            (mulC.contDiff.comp_contDiffOn hf)).add
          (((ContinuousLinearMap.compL ℝ complexTwoSpace ℂ ℂ).flip
            (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).contDiff.comp_contDiffOn
            (mulC.contDiff.comp_contDiffOn hg))))
  have hComp_cd : ∀ {F G : ℝ × ℂ → (complexTwoSpace →L[ℝ] complexTwoSpace)},
      ContDiffOn ℝ ∞ F (Set.univ ×ˢ {z : ℂ | z ≠ 0}) →
      ContDiffOn ℝ ∞ G (Set.univ ×ˢ {z : ℂ | z ≠ 0}) →
      ContDiffOn ℝ ∞ (fun p => (F p).comp (G p)) (Set.univ ×ˢ {z : ℂ | z ≠ 0}) := fun hF hG =>
    (ContinuousLinearMap.compL ℝ complexTwoSpace complexTwoSpace complexTwoSpace).isBoundedBilinearMap.contDiff.comp_contDiffOn
      (hF.prodMk hG)
  have hH_cd : ContDiffOn ℝ ∞ H (Set.univ ×ˢ {z : ℂ | z ≠ 0}) :=
    hComp_cd (hComp_cd (hL_cd ha_cd hb_cd) (hR_cd hc_cd hd_cd))
      (hComp_cd (hR_cd hcos_cd hb_cd) (hL_cd hcos_cd hd_cd))
  refine ⟨H, hH_cd, ?_, ?_, ?_⟩
  · intro t z hz
    have hns_uq : Complex.normSq (uq z) = 1 := by
      rw [Complex.normSq_eq_norm_sq, huq_norm z hz, one_pow]
    have hab : Complex.normSq (a (t, z)) + Complex.normSq (b (t, z)) = 1 := by
      dsimp only [a, b]
      rw [map_mul, Complex.normSq_conj, hns_uq, mul_one, Complex.normSq_ofReal, Complex.normSq_ofReal]
      simpa [sq] using Real.cos_sq_add_sin_sq (θ t)
    have hcd : Complex.normSq (c (t, z)) + Complex.normSq (d (t, z)) = 1 := by
      dsimp only [c, d]
      rw [map_mul, hns_uq, mul_one, Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_ofReal]
      simpa [sq] using Real.cos_sq_add_sin_sq (θ t)
    have heb : Complex.normSq (e1 (t, z)) + Complex.normSq (b (t, z)) = 1 := by
      dsimp only [e1, b]; rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
      simpa [sq] using Real.cos_sq_add_sin_sq (θ t)
    have hed : Complex.normSq (e1 (t, z)) + Complex.normSq (d (t, z)) = 1 := by
      dsimp only [e1, d]; rw [Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_ofReal]
      simpa [sq] using Real.cos_sq_add_sin_sq (θ t)
    exact ((l4Seam_quatLeft_inv hab).comp (l4Seam_quatRight_inv hcd)).comp
      ((l4Seam_quatRight_inv heb).comp (l4Seam_quatLeft_inv hed))
  · intro t ht u
    have hθ0 : θ t = 0 := by
      dsimp only [θ]; rw [Real.smoothTransition.zero_of_nonpos ht, zero_mul]
    have huq_u : uq u.val = u.val ^ q := by
      dsimp only [uq]; rw [unitSphere.unit, inv_one, one_smul]
    have hinv : (starRingEnd ℂ) (u.val ^ q) * (u.val ^ q) = 1 := by
      rw [mul_comm, Complex.mul_conj]
      have h1 : Complex.normSq (u.val ^ q) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_zpow, unitSphere.unit, one_zpow, one_pow]
      exact_mod_cast h1
    have hpow2 : u.val ^ q * u.val ^ q = (OAIBridge.circlePow (2 * q) u).val := by
      rw [OAIBridge.circlePow_val, ← zpow_add₀ (unitSphere.ne u), two_mul]
    apply ContinuousLinearMap.ext; intro x
    have hRight : ((l4Seam_quatRight (e1 (t, u.val)) (b (t, u.val))).comp
        (l4Seam_quatLeft (e1 (t, u.val)) (d (t, u.val)))) x = x := by
      dsimp only [e1, b, d]; rw [hθ0, Real.cos_zero, Real.sin_zero]
      apply Prod.ext <;> simp [l4Seam_quatLeft, l4Seam_quatRight]
    change ((l4Seam_quatLeft (a (t, u.val)) (b (t, u.val))).comp
      (l4Seam_quatRight (c (t, u.val)) (d (t, u.val))))
        (((l4Seam_quatRight (e1 (t, u.val)) (b (t, u.val))).comp
          (l4Seam_quatLeft (e1 (t, u.val)) (d (t, u.val)))) x) =
      normalRotation (OAIBridge.circlePow (2 * q) u) x
    rw [hRight]
    dsimp only [a, b, c, d]; rw [hθ0, Real.cos_zero, Real.sin_zero, huq_u]
    apply Prod.ext
    · simp only [ContinuousLinearMap.comp_apply, l4Seam_quatLeft, l4Seam_quatRight,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, neg_zero, mul_zero, sub_zero, add_zero, map_zero, zero_mul]
      calc (starRingEnd ℂ) (u.val ^ q) * (x.1 * u.val ^ q) =
            ((starRingEnd ℂ) (u.val ^ q) * u.val ^ q) * x.1 := by ring
        _ = x.1 := by rw [hinv, one_mul]
    · simp only [ContinuousLinearMap.comp_apply, l4Seam_quatLeft, l4Seam_quatRight,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, neg_zero, mul_zero, sub_zero, add_zero, zero_mul, zero_add,
        Complex.conj_conj, normalRotation, planeRotation]
      calc u.val ^ q * (x.2 * u.val ^ q) = (u.val ^ q * u.val ^ q) * x.2 := by ring
        _ = (OAIBridge.circlePow (2 * q) u).val * x.2 := by rw [hpow2]
  · intro t ht z _
    have hθ1 : θ t = Real.pi / 2 := by
      dsimp only [θ]; rw [Real.smoothTransition.one_of_one_le ht, one_mul]
    apply ContinuousLinearMap.ext; intro x
    dsimp only [H, a, b, c, d, e1]
    rw [hθ1, Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply Prod.ext <;>
      simp [l4Seam_quatLeft, l4Seam_quatRight]

/-- **Normal-Block Transformation Under Child-Domain Rotation (`l4Seam_normalBlock_comp_rotateNormal`)**:
For any integer `m : ℤ`, any `u : Euc2` with `u ≠ 0`, and any map `G : Euc4 → Euc4` differentiable
at `euc2ProdToEuc4 (u, 0)`, right-composing `G` by `rotateNormal (OAIBridge.circlePow m)` (conjugated
to `Euc4` via `complexTwoToEuc4CLE_A8`) fixes `euc2ProdToEuc4 (u, 0)` and right-composes
`normalBlock4D_A8 (fderiv ℝ G (euc2ProdToEuc4 (u, 0)))` by exact complex multiplication
`l4Disk_complexMulCLM ((OAIBridge.circlePow m (radialDirection (complexToEuc2CLE_A8.symm u))).val)`! -/
theorem l4Seam_normalBlock_comp_rotateNormal
    (m : ℤ) (G : Euc4 → Euc4) {u : Euc2} (hu : u ≠ 0)
    (hG : DifferentiableAt ℝ G (euc2ProdToEuc4 (u, 0))) :
    let T_rot : Euc4 → Euc4 := fun z =>
      complexTwoToEuc4CLE_A8
        (rotateNormal (OAIBridge.circlePow m) (complexTwoToEuc4CLE_A8.symm z))
    T_rot (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) ∧
    normalBlock4D_A8 (fderiv ℝ (G ∘ T_rot) (euc2ProdToEuc4 (u, 0))) =
      (normalBlock4D_A8 (fderiv ℝ G (euc2ProdToEuc4 (u, 0)))).comp
        (l4Disk_complexMulCLM
          ((OAIBridge.circlePow m (radialDirection (complexToEuc2CLE_A8.symm u))).val)) := by
  intro T_rot
  let z₀ : Euc4 := euc2ProdToEuc4 (u, 0)
  let c₀ : complexTwoSpace := complexTwoToEuc4CLE_A8.symm z₀
  have hc₀_eq : c₀ = (complexToEuc2CLE_A8.symm u, 0) := by
    dsimp only [c₀, z₀]
    apply complexTwoToEuc4CLE_A8.injective
    rw [complexTwoToEuc4CLE_A8.apply_symm_apply]
    change euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (complexToEuc2CLE_A8 (complexToEuc2CLE_A8.symm u), complexToEuc2CLE_A8 0)
    simp
  have hc₀_ne : c₀.1 ≠ 0 := by
    rw [hc₀_eq]; exact fun h => hu (by simpa using congrArg complexToEuc2CLE_A8 h)
  have hT_fix : T_rot z₀ = z₀ := by
    dsimp only [T_rot]
    have hrot0 : rotateNormal (OAIBridge.circlePow m) c₀ = c₀ := by
      rw [hc₀_eq]; exact rotateNormal_base (OAIBridge.circlePow m) _
    change complexTwoToEuc4CLE_A8 (rotateNormal (OAIBridge.circlePow m) c₀) = z₀
    rw [hrot0, complexTwoToEuc4CLE_A8.apply_symm_apply]
  refine ⟨hT_fix, ?_⟩
  -- Compute `HasFDerivAt (rotateNormal (circlePow m)) (normalRotation (circlePow m (radialDirection c₀.1))) c₀`:
  let A : complexTwoSpace → ℂ := fun p => (OAIBridge.circlePow m (radialDirection p.1)).val
  have hA_cd : ContDiffAt ℝ ∞ A c₀ :=
    (l4Seam_contDiffAt_circlePow_radialDirection m hc₀_ne).comp c₀ contDiffAt_fst
  have hA_diff : DifferentiableAt ℝ A c₀ := hA_cd.differentiableAt (by simp)
  have hrot_fd : HasFDerivAt (rotateNormal (OAIBridge.circlePow m))
      (normalRotation (OAIBridge.circlePow m (radialDirection c₀.1))) c₀ := by
    have hprod := hA_diff.hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
    have hmk := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.prodMk hprod
    have hfun_eq : rotateNormal (OAIBridge.circlePow m) =
        fun x => (ContinuousLinearMap.fst ℝ ℂ ℂ x, (A * ContinuousLinearMap.snd ℝ ℂ ℂ) x) := rfl
    rw [hfun_eq]
    convert hmk using 1
    apply ContinuousLinearMap.ext; intro p; apply Prod.ext
    · rfl
    · have hc2 : c₀.2 = 0 := by rw [hc₀_eq]
      change (OAIBridge.circlePow m (radialDirection c₀.1)).val * p.2 =
        A c₀ * p.2 + c₀.2 * (fderiv ℝ A c₀) p
      rw [hc2, zero_mul, add_zero]
  have hT_fd : HasFDerivAt T_rot
      (complexTwoToEuc4CLE_A8.toContinuousLinearMap.comp
        ((normalRotation (OAIBridge.circlePow m (radialDirection c₀.1))).comp
          complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap)) z₀ := by
    have h1 := (complexTwoToEuc4CLE_A8.hasFDerivAt (x := rotateNormal (OAIBridge.circlePow m) c₀)).comp c₀ hrot_fd
    have h2 := h1.comp z₀ (complexTwoToEuc4CLE_A8.symm.hasFDerivAt (x := z₀))
    rw [ContinuousLinearMap.comp_assoc] at h2
    exact h2
  have hGz : DifferentiableAt ℝ G (T_rot z₀) := by rw [hT_fix]; exact hG
  have hcomp_fd := hGz.hasFDerivAt.comp z₀ hT_fd
  rw [hT_fix] at hcomp_fd
  apply ContinuousLinearMap.ext; intro w
  change (euc4ToEuc2Prod (fderiv ℝ (G ∘ T_rot) z₀ (euc2ProdToEuc4 (0, w)))).2 = _
  rw [hcomp_fd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsymm : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (0, w)) = (0, complexToEuc2CLE_A8.symm w) := by
    apply complexTwoToEuc4CLE_A8.injective
    rw [complexTwoToEuc4CLE_A8.apply_symm_apply]
    change euc2ProdToEuc4 (0, w) = euc2ProdToEuc4 (complexToEuc2CLE_A8 0, complexToEuc2CLE_A8 (complexToEuc2CLE_A8.symm w))
    simp
  rw [hsymm]
  have hnr : complexTwoToEuc4CLE_A8
      (normalRotation (OAIBridge.circlePow m (radialDirection c₀.1)) (0, complexToEuc2CLE_A8.symm w)) =
      euc2ProdToEuc4 (0, l4Disk_complexMulCLM
        ((OAIBridge.circlePow m (radialDirection (complexToEuc2CLE_A8.symm u))).val) w) := by
    rw [hc₀_eq]
    change euc2ProdToEuc4 (complexToEuc2CLE_A8 0,
      complexToEuc2CLE_A8 ((OAIBridge.circlePow m (radialDirection (complexToEuc2CLE_A8.symm u))).val *
        complexToEuc2CLE_A8.symm w)) = _
    simp [l4Disk_complexMulCLM_apply]
  rw [hnr]; rfl

/-- **Stage-3 Parent Normal-Gauge Cancellation (`l4Seam_stage3_parentGauge_oddTwist`)**:
Packages `l4Disk_parentGauge_twist_stage3_chart` (`swarm_level4_secondGauge_cancels_all_frames` +
`swarmNormalGauge`) to cancel arbitrary (including odd!) oriented invertible normal-plane
transitions on all `.second` generators of any resolved Stage-3 `HandleSites` simultaneously,
fixing the base sphere and every `.first` generating circle with zero spin assumption on `M`. -/
theorem l4Seam_stage3_parentGauge_oddTwist
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (C : HandleSites) (A : ScaledDisk → unitCircle → ℂ →L[ℝ] ℂ)
    (hA : ∀ p ∈ C.sites, Continuous (A p))
    (hi : ∀ p ∈ C.sites, ∀ x, (A p x).IsInvertible)
    (hpos : ∀ p ∈ C.sites, ∀ x, detSign (A p x) = 1) :
    ∃ (h : C.ambientSurface → unitCircle) (hh : Continuous h),
      (∀ v, SmoothAt h v) ∧
      (∀ p ∈ C.sites, HomotopicOn (fun x => A p x ∘L planeRotation
        (h (C.generatingCircle p .second x))) (fun _ => 1) Set.univ (isomorphismLocus ℂ ℂ)) ∧
      (∀ x : C.ambientSurface, swarmNormalGauge h hh (x, 0) = (x, 0)) ∧
      (∀ (j : C.ambientSurface × ℂ → M) (S : Set C.ambientSurface) (r : ℝ),
        (j ∘ swarmNormalGauge h hh) '' (S ×ˢ Metric.closedBall (0 : ℂ) r) =
          j '' (S ×ˢ Metric.closedBall (0 : ℂ) r)) ∧
      (∀ (j : C.ambientSurface × ℂ → M) (v : _) (_ : v ∈ C.sphereChartSource) (w : ℂ),
        j ∘ swarmNormalGauge h hh =ᶠ[𝓝 (C.sphereInclusion v, w)] j) ∧
      (∀ (j : C.ambientSurface × ℂ → M) (p : ScaledDisk) (_ : p ∈ C.sites) (x : unitCircle) (w : ℂ),
        j ∘ swarmNormalGauge h hh =ᶠ[𝓝 (C.generatingCircle p .first x, w)] j) :=
  l4Disk_parentGauge_twist_stage3_chart C A hA hi hpos

end EvenNullhomotopyAndTwists

#print axioms l4Seam_spherePatch_compl_nonempty
#print axioms l4Seam_balanced_dualLatitude_cap
#print axioms l4Seam_balanced_closedDual_sphere
#print axioms l4Seam_dualParallelSlice
#print axioms l4Seam_radialCollarPushDiffeo
#print axioms l4Seam_tube_cap_into_balancedDual
#print axioms l4Seam_annulus_angleLift_with_winding
#print axioms l4Seam_flipV_positive_det
#print axioms l4Seam_normalRotation_even_nullhomotopic
#print axioms l4Seam_evenTwist_preserves_hasNullFrameLoop
#print axioms l4Seam_evenTwist_smooth_SO4_isotopy
#print axioms l4Seam_normalBlock_comp_rotateNormal
#print axioms l4Seam_stage3_parentGauge_oddTwist

end Poincare4DModern.Core

