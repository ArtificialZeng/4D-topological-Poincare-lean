import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_43_WideDirectCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_08B_ReservedDonorTopCapsV3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D

/-!
# Frontier #3 Path Alpha — `Sub24_07`: Mixed-A/B Multi-Crossing Stage-2 Body & Frozen `V0Round1WitnessV3` Assembler
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_07_MultiCrossingStage2Body4D`)

Provides the complete mixed-A/B (distinct-branch AND single-branch self-hit, arbitrary genus `g = 0`
or `g ≥ 1`, 1-hit OR 2-hit BKKPR Fig. 15.6/16.12 finger-push) Stage-2 multi-crossing body composer
and frozen `V0Round1WitnessV3` assembly bridge feeding `SwRootWireSub25ClosedLocHalfwayAngularReserve`:

1. **Section 1 — Multi-Crossing Localized Diffeomorphism & Base-Cap Surgery Composer**:
   - `sub24_07_compose_disj_diffeos`: composes any finite family of pairwise-disjoint localized
     `SmoothDiffeo4D M` moves (`ChildALead_07` finger-pushes / `Sub25BInj_07A/07B` transfers) into
     a single global `SmoothDiffeo4D M` acting as `φ i` on `U i` and `id` outside `⋃ i, U i`.
   - `sub24_07_smoothCap_mapDiffeoRel` & `sub24_07_multiCrossing_baseCap_of_localPushes`: functorial
     `SmoothCap4D` push-forward preserving exact boundary agreement, controlled body diameter
     `extra05E_r1BodyRadius η_fill`, and injectivity off any union of excised puncture balls.
2. **Section 2 — Mixed-A/B Multi-Crossing Stage-2 Branch Package (`Sub24MultiCrossingBranchData`)**:
   - Unified `g = 0` (embedded) and `g ≥ 1` (multi-punctured with arbitrary glued exterior-shell
     tubes + thinned reserved Prop. 16.2 donors `d ∈ (0, 1)`) branch data converting directly to
     `SwarmV5.SwarmOblig2BPushedCapBranchData` while preserving exact `bodyEnv`, `openCapsEnv`,
     and `CdxUltra25TopCapGood` child-cap invariants for BOTH `g = 0` and `g ≥ 1`!
3. **Section 3 — Closed All-Bodies Obstacle & `Sub25BInj_08B` Thin-Donor Top-Cap Bridge**:
   - `sub24_07_branch_bodyEnv_isCompact`, `sub24_07_branch_bodyEnv_lf`, `sub24_07_allBodies_isClosed`:
     proves local finiteness and closedness of the full Stage-1 + Stage-2 body union (and punctured
     complement) for direct instantiation as `Z_ext` in `Sub25BInj_08B` (`Stage2Surgery_V5` L878!).
   - `sub24_07_thinDonor_topCap_good_and_clear`: 1-call bridge turning compiled
     `Sub25BInj_08B.sub25BInj_donor_topCap_v3_transport_of_parSubCap` directly into
     `CdxUltra25TopCapGood C_ext` + `D_thin`/`Z_ext` avoidance + `doublePoints.Finite`.
4. **Section 4 — Global Multi-Crossing Assembly → `V0Round1WitnessV3` → `SwRootWireSub25ClosedLocHalfwayAngularReserve`**:
   - `sub24_07_multiCrossing_to_carrierResolution` & `sub24_07_multiCrossing_to_oblig2BResolution`,
   - `sub24_07_round1_v3_of_multiCrossing` (via compiled `CdxUltra25_41.cdxUltra25_round1_of_carrier_resolution`),
   - `sub24_07_sub25ClosedLocHalfwayAngularReserve_of_multiCrossing` (exact Path Alpha closer into
     `SwRootWire_01.swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25` → frozen `hP1A_v3`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Multi-Crossing Localized Diffeomorphism & Base-Cap Surgery Composer -/

section LocalDiffeoCompose

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any bijection fixing `Uᶜ` maps `U` bijectively onto `U`. -/
lemma sub24_07_diffeo_mem_support_iff (φ : SmoothDiffeo4D M) {U : Set M}
    (hFix : ∀ x : M, x ∉ U → φ x = x) (x : M) :
    φ x ∈ U ↔ x ∈ U := by
  constructor
  · intro hφx
    by_contra hx
    rw [hFix x hx] at hφx
    exact hx hφx
  · intro hx
    by_contra hφx
    have hEq : φ (φ x) = φ x := hFix (φ x) hφx
    have hfx : φ x = x := φ.injective hEq
    rw [hfx] at hφx
    exact hφx hx

/-- Finite composition of pairwise-disjoint localized `SmoothDiffeo4D M` moves acts as `φ i`
on each `U i` and as the identity outside `⋃ i, U i`. -/
theorem sub24_07_compose_disj_diffeos :
    ∀ (m : ℕ) (φ : Fin m → SmoothDiffeo4D M) (U : Fin m → Set M),
      Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ i x, x ∉ U i → φ i x = x) →
      ∃ Φ : SmoothDiffeo4D M,
        (∀ x, (∀ i, x ∉ U i) → Φ x = x) ∧
        (∀ i x, x ∈ U i → Φ x = φ i x) ∧
        (∀ i, Φ '' U i = U i)
  | 0, _, _, _, _ =>
      ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, φ, U, hPw, hFix => by
      obtain ⟨Φ_init, hInit_out, hInit_in, _⟩ :=
        sub24_07_compose_disj_diffeos m (fun i => φ i.castSucc) (fun i => U i.castSucc)
          (fun i j hij => hPw (Fin.castSucc_injective m |>.ne hij))
          (fun i x hx => hFix i.castSucc x hx)
      let Φ : SmoothDiffeo4D M := Φ_init.trans (φ (Fin.last m))
      have hLast_not_init : ∀ (i : Fin m) (x : M), x ∈ U i.castSucc → x ∉ U (Fin.last m) :=
        fun i x hx => Set.disjoint_left.mp (hPw (Fin.castSucc_lt_last i).ne) hx
      have hOut : ∀ x : M, (∀ i : Fin (m + 1), x ∉ U i) → Φ x = x := fun x hx => by
        change φ (Fin.last m) (Φ_init x) = x
        rw [hInit_out x (fun i => hx i.castSucc), hFix (Fin.last m) x (hx (Fin.last m))]
      have hIn : ∀ (i : Fin (m + 1)) (x : M), x ∈ U i → Φ x = φ i x := fun i x hx => by
        refine Fin.lastCases ?_ ?_ i hx
        · intro hxL
          change φ (Fin.last m) (Φ_init x) = φ (Fin.last m) x
          rw [hInit_out x (fun j => Set.disjoint_right.mp (hPw (Fin.castSucc_lt_last j).ne) hxL)]
        · intro j hxj
          change φ (Fin.last m) (Φ_init x) = φ j.castSucc x
          rw [hInit_in j x hxj]
          have hmem : φ j.castSucc x ∈ U j.castSucc :=
            (sub24_07_diffeo_mem_support_iff (φ j.castSucc) (hFix j.castSucc) x).mpr hxj
          exact hFix (Fin.last m) _ (hLast_not_init j _ hmem)
      refine ⟨Φ, hOut, hIn, fun i => ?_⟩
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hIn i x hx]
        exact (sub24_07_diffeo_mem_support_iff (φ i) (hFix i) x).mpr hx
      · intro hy
        let x := (φ i).toHomeomorph.symm y
        have hfx : φ i x = y := (φ i).toHomeomorph.apply_symm_apply y
        have hx : x ∈ U i :=
          (sub24_07_diffeo_mem_support_iff (φ i) (hFix i) x).mp (hfx.symm ▸ hy)
        exact ⟨x, hx, (hIn i x hx).trans hfx⟩

/-- Functorial push-forward of a literal `SmoothCap4D b` along a global `SmoothDiffeo4D M` fixing `b.map`. -/
def sub24_07_smoothCap_mapDiffeoRel
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (φ : SmoothDiffeo4D M)
    (hK : Disjoint (φ '' Set.range C.disc.framing) K_obs)
    (hb : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    { C' : SmoothCap4D b //
      (∀ p : StandardHandle, C'.disc.framing p = φ (C.disc.framing p)) ∧
      (∀ u : ClosedD2, C'.disc.core u = φ (C.disc.core u)) ∧
      Set.range C'.disc.framing = φ '' Set.range C.disc.framing ∧
      Set.range C'.disc.core = φ '' Set.range C.disc.core ∧
      ∀ z : Euc4, C'.disc.extMap z = φ (C.disc.extMap z) } := by
  let W_sub := sub25BInj_cinfFramedDisc_mapDiffeoRel C.disc C.bij_fderiv φ hK hb
  let C' : SmoothCap4D b :=
    { disc := W_sub.val
      bij_fderiv := W_sub.property.2.2.2.2
      open_disj_bdy := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
        rw [W_sub.property.1 p] at hq
        have hEq : C.disc.framing p = b.map q := φ.injective (hq.symm.trans (hb q).symm)
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ ⟨q, hEq.symm⟩ }
  exact ⟨C', W_sub.property.1, W_sub.property.2.1, W_sub.property.2.2.1, W_sub.property.2.2.2.1,
    fun _ => rfl⟩

/-- **Multi-Crossing Localized Base-Cap Surgery Composer**:
Applies `m` pairwise-disjoint compactly-supported smooth diffeomorphisms `φ : Fin m → SmoothDiffeo4D M`
(e.g., distinct-branch and/or self-hit 1-hit or 2-hit finger-pushes inside a controlled room `N_room`)
simultaneously to `C : SmoothCap4D b`, producing ONE literal `SmoothCap4D b` with exact controlled
diameter, exact local action inside each `U i`, exact identity outside `⋃ i, U i`, and preserved
injectivity on any punctured domain `S`. -/
theorem sub24_07_multiCrossing_baseCap_of_localPushes
    {r : M → HalfLine} {η_room : ControlRadius}
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b)
    (m : ℕ) (φ : Fin m → SmoothDiffeo4D M) (U : Fin m → Set M)
    (hU_pw : Pairwise fun i j => Disjoint (U i) (U j))
    (hFix : ∀ i x, x ∉ U i → φ i x = x)
    (hU_disj_K : ∀ i, Disjoint (U i) K_obs)
    (hU_disj_b : ∀ i, Disjoint (U i) (Set.range b.map))
    {N_room : Set M} (hRoom_small : HasControlDiameter r η_room N_room)
    (hC_in_room : Set.range C.disc.framing ⊆ N_room)
    (hU_in_room : ∀ i, U i ⊆ N_room) :
    ∃ C' : SmoothCap4D b,
      HasControlDiameter r η_room (Set.range C'.disc.framing) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∪ ⋃ i : Fin m, U i ∧
      (∀ p : StandardHandle, (∀ i, C.disc.framing p ∉ U i) → C'.disc.framing p = C.disc.framing p) ∧
      (∀ i (p : StandardHandle), C.disc.framing p ∈ U i → C'.disc.framing p = φ i (C.disc.framing p)) ∧
      (∀ S : Set Euc4, Set.InjOn C.disc.extMap S → Set.InjOn C'.disc.extMap S) := by
  obtain ⟨Φ, hOut, hIn, hIm⟩ := sub24_07_compose_disj_diffeos m φ U hU_pw hFix
  have hSub : Φ '' Set.range C.disc.framing ⊆ Set.range C.disc.framing ∪ ⋃ i : Fin m, U i := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hU : ∃ i, y ∈ U i
    · rcases hU with ⟨i, hi⟩
      right
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [← hIm i]; exact ⟨y, hi, rfl⟩
    · push Not at hU
      left; rw [hOut y hU]; exact hy
  have hK : Disjoint (Φ '' Set.range C.disc.framing) K_obs :=
    (C.disc.disjoint_K.union_left (Set.disjoint_iUnion_left.mpr hU_disj_K)).mono_left hSub
  have hb : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p =>
    hOut (b.map p) (fun i hi => Set.disjoint_left.mp (hU_disj_b i) hi ⟨p, rfl⟩)
  let C'_sub := sub24_07_smoothCap_mapDiffeoRel C Φ hK hb
  refine ⟨C'_sub.val, ?_, ?_, ?_, ?_, ?_⟩
  · refine hRoom_small.mono ?_
    rw [C'_sub.property.2.2.1]
    exact hSub.trans (Set.union_subset hC_in_room (Set.iUnion_subset hU_in_room))
  · rw [C'_sub.property.2.2.1]; exact hSub
  · intro p hp; rw [C'_sub.property.1 p, hOut _ hp]
  · intro i p hp; rw [C'_sub.property.1 p, hIn i _ hp]
  · intro S hInj z₁ hz₁ z₂ hz₂ hEq
    rw [C'_sub.property.2.2.2.2 z₁, C'_sub.property.2.2.2.2 z₂] at hEq
    exact hInj hz₁ hz₂ (Φ.injective hEq)

end LocalDiffeoCompose

/-! ## Section 2: Mixed-A/B Multi-Crossing Stage-2 Branch Structure (`Sub24MultiCrossingBranchData`) -/

section MultiCrossingBranch

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private def sub24_07_seamHandlePt {g : ℕ} (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u j‖ + δ j < 1) (j : Fin g) (p : attachingRegion) :
    StandardHandle :=
  (⟨u j + δ j • (p.1.1 : Euc 2), by
    rw [mem_closedBall_zero_iff]
    calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
      _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      _ ≤ 1 := (hu_in j).le⟩, p.1.2)

/-- **Mixed-A/B Multi-Crossing Stage-2 Branch Data (`Sub24MultiCrossingBranchData`)**:
Unified data for a single `.parallelTorus` Stage-2 branch `x` (either A-side or B-side, either
`g = 0` embedded OR `g ≥ 1` multi-punctured with arbitrary glued exterior-shell tubes and thinned
reserved Prop. 16.2 parallel donors carrying frozen-V3 top caps `CA, CB`). -/
set_option maxHeartbeats 1600000 in
structure Sub24MultiCrossingBranchData
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) where
  g : ℕ
  C : SmoothCap4D (extra05E_sub25_parBdry x)
  u : Fin g → Euc 2
  δ : Fin g → ℝ
  hδ0 : ∀ j, 0 < δ j
  hu_in : ∀ j, ‖u j‖ + δ j < 1
  hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖
  hC_inj : Set.InjOn C.disc.extMap
    (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
  hC_punc_lower : Disjoint
    (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
    (S1.T x.1).stage.toThickened.thickening
  torusMap : Fin g → Euc4 → M
  torusOpenDom : Fin g → Set Euc4
  htor_open : ∀ j, IsOpen (torusOpenDom j)
  htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j)
  htor_bij : ∀ j, ∀ z ∈ torusOpenDom j,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z)
  htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j
  htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D
  htor_pw : Pairwise fun j₁ j₂ : Fin g =>
    Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D)
  htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F')
  seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry)
  hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
    C.disc.extMap (handleToEuc4 (sub24_07_seamHandlePt u δ hδ0 hu_in j p)) =
    torusMap j (torusThickMap
      (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
      (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)
  hbase_inter_torus : ∀ j : Fin g,
    (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
      (torusMap j '' modelPuncturedTorus4D) =
    C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j})
  hseam_open : ∀ (j : Fin g) (p : StandardHandle),
    ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
    ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
      W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
            {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))
  htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (S1.T x.1).stage.toThickened.thickening
  bA : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p)
  hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p)
  CA : ∀ j, SmoothCap4D (bA j)
  CB : ∀ j, SmoothCap4D (bB j)
  hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
      ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D)
  hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
      ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D)
  hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite
  hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite
  hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j)
  hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j)
  hBody_small : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
    (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
     ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D)
  hZero_small : g = 0 → HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C.disc.framing)
  hZero_open_capBdy : g = 0 → Disjoint (C.disc.framing '' handleInterior) (v0AllCapBdy Qv)
  hZero_clear_exact : g = 0 → ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range C.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

namespace Sub24MultiCrossingBranchData

/-- Unified Stage-2 body carrier envelope of a mixed-A/B multi-crossing branch. -/
def bodyEnv {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) : Set M :=
  B.C.disc.framing '' {p : StandardHandle | ∀ j : Fin B.g, B.δ j ≤ ‖(p.1 : Euc 2) - B.u j‖} ∪
  ⋃ j : Fin B.g, B.torusMap j '' modelPuncturedTorus4D

/-- Unified open top-caps envelope of a mixed-A/B multi-crossing branch. -/
def openCapsEnv {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) : Set M :=
  if B.g = 0 then B.C.disc.framing '' handleInterior
  else
    (⋃ j : Fin B.g, (B.CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
    (⋃ j : Fin B.g, (B.CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})

lemma bodyEnv_eq_range_of_zero {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) (hg : B.g = 0) :
    B.bodyEnv = Set.range B.C.disc.framing := by
  have hempty : IsEmpty (Fin B.g) := ⟨fun j => Nat.not_lt_zero j.1 (hg ▸ j.2)⟩
  unfold bodyEnv
  have h1 : {p : StandardHandle | ∀ j : Fin B.g, B.δ j ≤ ‖(p.1 : Euc 2) - B.u j‖} = Set.univ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro j; exact (hempty.false j).elim
  have h2 : (⋃ j : Fin B.g, B.torusMap j '' modelPuncturedTorus4D) = ∅ := Set.iUnion_of_empty _
  rw [h1, Set.image_univ, h2, Set.union_empty]

lemma basis_mem_bodyEnv {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) (j : Fin B.g) :
    Set.range (B.bA j).map ⊆ B.bodyEnv ∧ Set.range (B.bB j).map ⊆ B.bodyEnv := by
  constructor
  · rintro _ ⟨p, rfl⟩
    rw [B.hbA_eq j p]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, (torusBasis_mem_and_not_bdry.1 p).1, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    rw [B.hbB_eq j p]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, (torusBasis_mem_and_not_bdry.2 p).1, rfl⟩)

lemma bdry_subset_bodyEnv {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) :
    Set.range (extra05E_sub25_parBdry x).map ⊆ B.bodyEnv := by
  rintro _ ⟨p, rfl⟩
  left
  refine ⟨p.1, fun j => ?_, B.C.disc.agrees_boundary p⟩
  have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have htri : ‖(p.1.1 : Euc 2)‖ ≤ ‖(p.1.1 : Euc 2) - B.u j‖ + ‖B.u j‖ := by
    calc ‖(p.1.1 : Euc 2)‖ = ‖((p.1.1 : Euc 2) - B.u j) + B.u j‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
  linarith [B.hu_in j]

/-- Converts `Sub24MultiCrossingBranchData` directly to `SwarmV5.SwarmOblig2BPushedCapBranchData`
(branching automatically on `g = 0` → `.embedded` vs `1 ≤ g` → `.punctured`). -/
def toPushed {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) :
    SwarmV5.SwarmOblig2BPushedCapBranchData (extra05E_sub25_parBdry x)
      (S1.T x.1).stage.toThickened.thickening :=
  if hg : B.g = 0 then
    have hempty : IsEmpty (Fin B.g) := ⟨fun j => Nat.not_lt_zero j.1 (hg ▸ j.2)⟩
    .embedded B.C
      (fun p₁ p₂ hEq => by
        have h1 : handleToEuc4 p₁ ∈ handleToEuc4 '' {p : StandardHandle |
            ∀ j : Fin B.g, B.δ j ≤ ‖(p.1 : Euc 2) - B.u j‖} :=
          ⟨p₁, fun j => (hempty.false j).elim, rfl⟩
        have h2 : handleToEuc4 p₂ ∈ handleToEuc4 '' {p : StandardHandle |
            ∀ j : Fin B.g, B.δ j ≤ ‖(p.1 : Euc 2) - B.u j‖} :=
          ⟨p₂, fun j => (hempty.false j).elim, rfl⟩
        rw [← B.C.disc.extMap_eq p₁, ← B.C.disc.extMap_eq p₂] at hEq
        exact handleToEuc4_injective (B.hC_inj h1 h2 hEq))
      (B.hC_punc_lower.mono_left (Set.image_mono fun p hp => ⟨hp, fun j => (hempty.false j).elim⟩))
  else
    .punctured B.C B.g (Nat.pos_of_ne_zero hg) B.u B.δ B.hδ0 B.hu_in B.hu_disj B.hC_inj
      B.torusMap B.torusOpenDom B.htor_open B.htor_cd B.htor_bij B.htor_dom B.htor_inj
      B.htor_pw B.htor_K B.seamParam B.hseam_glue B.hbase_inter_torus B.hseam_open
      B.bA B.bB B.hbA_eq B.hbB_eq B.CA B.CB B.hCA_disj B.hCB_disj B.hCA_fin B.hCB_fin
      B.hC_punc_lower B.htor_lower

lemma toPushed_bodyEnv {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) :
    B.toPushed.bodyEnv = B.bodyEnv := by
  unfold toPushed
  split_ifs with hg
  · exact (B.bodyEnv_eq_range_of_zero hg).symm
  · rfl

lemma toPushed_openCapsEnv {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) :
    B.toPushed.openCapsEnv = B.openCapsEnv := by
  unfold toPushed openCapsEnv
  split_ifs with hg <;> rfl

/-- Controlled branch diameter `SwarmV5.swarmGuidePieceRadius η_fill` for `bodyEnv ∪ openCapsEnv`
derived automatically from `hBody_small` (`extra05E_r1BodyRadius`) and `hCA_good`/`hCB_good` (`extra05_r1CapRadius`). -/
lemma small_branch {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) :
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (B.bodyEnv ∪ B.openCapsEnv) := by
  by_cases hg : B.g = 0
  · have hSub : B.openCapsEnv ⊆ B.bodyEnv := by
      unfold openCapsEnv; rw [if_pos hg, B.bodyEnv_eq_range_of_zero hg]
      exact Set.image_subset_range _ _
    have hSmall := hasControlDiameter_mono_radius
      (fun t => (extra05E_body_le_topCapRadius η_fill t).trans
        ((extra05_topCap_le_branchSub η_fill t).trans
          (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)))
      B.hBody_small
    exact hSmall.mono (Set.union_subset Subset.rfl hSub)
  · let Cfam : Fin B.g ⊕ Fin B.g → Set M :=
      Sum.elim (fun j => Set.range (B.CA j).disc.framing) (fun j => Set.range (B.CB j).disc.framing)
    have hC : ∀ j, HasControlDiameter r (extra05_r1CapRadius η_fill) (Cfam j) := by
      rintro (j | j)
      · exact (B.hCA_good j).1
      · exact (B.hCB_good j).1
    have hBC : ∀ j, (B.bodyEnv ∩ Cfam j).Nonempty := by
      rintro (j | j)
      · exact ⟨(B.bA j).map extra05E_baseAttPt, (B.basis_mem_bodyEnv j).1 ⟨_, rfl⟩,
          ⟨extra05E_baseAttPt.1, (B.CA j).disc.agrees_boundary _⟩⟩
      · exact ⟨(B.bB j).map extra05E_baseAttPt, (B.basis_mem_bodyEnv j).2 ⟨_, rfl⟩,
          ⟨extra05E_baseAttPt.1, (B.CB j).disc.agrees_boundary _⟩⟩
    have hSmall := (extra05E_sub25_fullBranch_small η_fill B.hBody_small hC hBC).2
    refine hSmall.mono (Set.union_subset Set.subset_union_left ?_)
    unfold openCapsEnv; rw [if_neg hg]
    refine Set.union_subset ?_ ?_
    · exact (Set.iUnion_subset fun j => (Set.image_subset_range _ _).trans
        (Set.subset_iUnion Cfam (.inl j))).trans Set.subset_union_right
    · exact (Set.iUnion_subset fun j => (Set.image_subset_range _ _).trans
        (Set.subset_iUnion Cfam (.inr j))).trans Set.subset_union_right

/-- Discharges `CdxUltra25TopCapGood` for ALL Stage-2 child caps of `G_br` (both `g = 0` embedded
and `g ≥ 1` multi-punctured branches!). -/
lemma children_topGood {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x)
    (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
    (hCh : Extra05EBranchChildrenMatch B.toPushed G_br)
    (hOpen : G_br.openCapsCarrier ⊆ B.toPushed.openCapsEnv) :
    (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
    (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i)) := by
  by_cases hg : B.g = 0
  · have hCar : G_br.carrier ⊆ Set.range B.C.disc.framing := by
      unfold toPushed at hCh; rw [dif_pos hg] at hCh; exact hCh
    have hOpen0 : G_br.openCapsCarrier ⊆ B.C.disc.framing '' handleInterior := by
      rw [B.toPushed_openCapsEnv] at hOpen
      unfold openCapsEnv at hOpen; rw [if_pos hg] at hOpen; exact hOpen
    have hTop {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (C_top : SmoothCap4D b)
        (hFram : Set.range C_top.disc.framing ⊆ Set.range B.C.disc.framing)
        (hInner : C_top.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆ G_br.openCapsCarrier) :
        CdxUltra25TopCapGood (sep := sep) C_top := by
      have hCore : Set.range C_top.disc.core ⊆ Set.range B.C.disc.framing :=
        C_top.disc.range_core_subset.trans hFram
      have hCapBdy (m : Qv.Q.S.κ) :
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
          v0AllCapBdy Qv := fun _ h => Set.mem_iUnion.mpr ⟨m, h⟩
      have hClearBdy (m : Qv.Q.S.κ) := (B.hZero_open_capBdy hg).mono (hInner.trans hOpen0) (hCapBdy m)
      have hExt (m : Qv.Q.S.κ) := (B.hZero_clear_exact hg m).mono_left hCore
      have hNS (m : Qv.Q.S.κ) := (hExt m).mono_right
        (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m))
      have hMB (m : Qv.Q.S.κ) : Disjoint (Set.range C_top.disc.core) (Set.range (sep.M_B1 m).disc.core) :=
        (hExt m).mono_right Set.subset_union_right
      have hNe (m : Qv.Q.S.κ) (u v : ClosedD2) (h : C_top.disc.core u = (sep.M_B1 m).disc.core v) : False :=
        Set.disjoint_left.mp (hMB m) ⟨u, rfl⟩ ⟨v, h.symm⟩
      exact ⟨(B.hZero_small hg).mono hFram, hClearBdy, hNS,
        fun m u v h => (hNe m u v h).elim, fun m u v h => (hNe m u v h).elim,
        fun m => ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
          (v0Stage4Obs Qv) ∅ C_top (sep.M_B1 m) (hMB m)).choose⟩⟩
    constructor <;> intro i
    · apply hTop (G_br.childA i)
      · exact ((extra05_height1_childFraming_sub G_br).1 i).trans
          ((Set.union_subset Set.subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar)
      · rintro _ ⟨u, hu, rfl⟩
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)
    · apply hTop (G_br.childB i)
      · exact ((extra05_height1_childFraming_sub G_br).2 i).trans
          ((Set.union_subset Set.subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar)
      · rintro _ ⟨u, hu, rfl⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)
  · unfold toPushed at hCh; rw [dif_neg hg] at hCh
    obtain ⟨hG, hA, hB⟩ := hCh
    exact ⟨fun i => cdxUltra25_topCapGood_congr (B.CA (i.cast hG)) (G_br.childA i)
        (hA i).1 (hA i).2 (B.hCA_good (i.cast hG)),
      fun i => cdxUltra25_topCapGood_congr (B.CB (i.cast hG)) (G_br.childB i)
        (hB i).1 (hB i).2 (B.hCB_good (i.cast hG))⟩

/-- Compactness of each multi-crossing branch body envelope (for closed global obstacle assembly). -/
lemma bodyEnv_isCompact {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Sub24MultiCrossingBranchData (sep := sep) x) :
    IsCompact B.bodyEnv := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let S_ret : Set StandardHandle := {p | ∀ j : Fin B.g, B.δ j ≤ ‖(p.1 : Euc 2) - B.u j‖}
  have hSret_cl : IsClosed S_ret :=
    isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hBase_cpt : IsCompact (B.C.disc.framing '' S_ret) :=
    hSret_cl.isCompact.image B.C.disc.framing.continuous
  have hTor_cpt (j : Fin B.g) : IsCompact (B.torusMap j '' modelPuncturedTorus4D) := by
    let _ : CompactSpace {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D} :=
      isCompact_iff_compactSpace.mp v0_isCompact_torusPunctured2D
    let fMod : {q : BoundaryS1 × BoundaryS1 // q ∈ torusPunctured2D} × ClosedD2 → Euc4 :=
      fun p => torusThickMap p.1.1.1.1 p.1.1.2.1 p.2.1
    have hf_mem (p) : fMod p ∈ modelPuncturedTorus4D := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩, rfl⟩
    have hEq : B.torusMap j '' modelPuncturedTorus4D = Set.range (B.torusMap j ∘ fMod) := by
      ext y; constructor
      · rintro ⟨_, ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩, rfl⟩; exact ⟨(⟨q, hq⟩, v), rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨fMod p, hf_mem p, rfl⟩
    rw [hEq]
    exact isCompact_range ((B.htor_cd j).continuousOn.comp_continuous
      (s32c_torusThickMap_continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
          (continuous_subtype_val.comp continuous_snd)))
      fun p => B.htor_dom j (hf_mem p))
  exact hBase_cpt.union (isCompact_iUnion hTor_cpt)

end Sub24MultiCrossingBranchData

/-! ## Section 3: Closed All-Bodies Obstacle & `Sub25BInj_08B` Thin-Donor Top-Cap Bridge -/

/-- Local finiteness of ANY family of `Sub24MultiCrossingBranchData` body envelopes (derived
automatically from `s2b_stage1_thickening_lf S1` + `hBody_small` + `P.proper_r`). -/
theorem sub24_07_branch_bodyEnv_lf
    (br : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Sub24MultiCrossingBranchData (sep := sep) x) :
    LocallyFinite (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (br x).bodyEnv) := by
  have hS1_lf := s2b_stage1_thickening_lf S1
  have hFib : ∀ k : Qv.Q.S.κ,
      Finite {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // x.1 = k} := fun k => by
    let e : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // x.1 = k} ↪
        (Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) :=
      ⟨fun x => x.2 ▸ x.1.2.1, fun a b h => by
        rcases a with ⟨⟨k₁, ⟨i₁, h₁⟩⟩, hk₁⟩; rcases b with ⟨⟨k₂, ⟨i₂, h₂⟩⟩, hk₂⟩
        dsimp only at hk₁ hk₂ h; subst hk₁; subst hk₂; dsimp only at h; subst h; rfl⟩
    exact Finite.of_injective e e.injective
  have hAnchor_lf : LocallyFinite (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      (S1.T x.1).stage.toThickened.thickening) := fun y => by
    obtain ⟨U, hU, hfin⟩ := hS1_lf y
    refine ⟨U, hU, ?_⟩
    have hSub : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
        ((S1.T x.1).stage.toThickened.thickening ∩ U).Nonempty} ⊆
        ⋃ k ∈ {k : Qv.Q.S.κ | ((S1.T k).stage.toThickened.thickening ∩ U).Nonempty},
          {x | x.1 = k} := fun x hx => Set.mem_biUnion hx rfl
    refine (hfin.biUnion fun k _ => ?_).subset hSub
    exact Set.finite_coe_iff.mp (hFib k)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hAnchor_lf fun R_b => ?_
  obtain ⟨L_b, _, hLb⟩ := exists_bound_controlRadius_on_Iic (extra05E_r1BodyRadius η_fill) R_b
  refine ⟨R_b + L_b, fun x y hy hyr => ?_⟩
  let z : M := (extra05E_sub25_parBdry x).map extra05E_baseAttPt
  have hz_body : z ∈ (br x).bodyEnv := (br x).bdry_subset_bodyEnv ⟨extra05E_baseAttPt, rfl⟩
  have hz_S1 : z ∈ (S1.T x.1).stage.toThickened.thickening := by
    rcases x with ⟨k, ⟨j | j, hpar⟩⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j ⟨extra05E_baseAttPt, rfl⟩
    · exact (S1.T k).stage.toThickened.basisB_subset j ⟨extra05E_baseAttPt, rfl⟩
  have hd : |(r y).1 - (r z).1| ≤ L_b := by
    simpa [Subtype.dist_eq, Real.dist_eq] using
      ((br x).hBody_small y hy z hz_body).le.trans (hLb _ hyr)
  exact ⟨z, hz_S1, by linarith [(abs_le.mp hd).1]⟩

/-- Closedness of the full Stage-1 + Stage-2 body union (and punctured complement excluding any
branch `x`), ready to pass directly as `Z_ext` into `Sub25BInj_08B` (`Stage2Surgery_V5` L878!). -/
theorem sub24_07_allBodies_isClosed
    (br : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Sub24MultiCrossingBranchData (sep := sep) x) :
    IsClosed ((⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) ∪
              (⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (br x).bodyEnv)) ∧
    ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      IsClosed ((⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) ∪
                (⋃ y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y ≠ x}, (br y.1).bodyEnv)) := by
  have hS1_cl : IsClosed (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) :=
    (s2b_stage1_thickening_lf S1).isClosed_iUnion fun k =>
      (S1.T k).stage.toThickened.isCompact_thickening.isClosed
  have hBr_lf := sub24_07_branch_bodyEnv_lf (sep := sep) br
  refine ⟨hS1_cl.union (hBr_lf.isClosed_iUnion fun x => (br x).bodyEnv_isCompact.isClosed), fun x => ?_⟩
  exact hS1_cl.union
    ((hBr_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun y =>
      (br y.1).bodyEnv_isCompact.isClosed)

/-- **1-Call `Sub25BInj_08B` → `CdxUltra25TopCapGood` Bridge**:
Instantiates compiled `Sub25BInj_08B.sub25BInj_donor_topCap_v3_transport_of_parSubCap` directly
into `CdxUltra25TopCapGood` + `D_thin`/`Z_ext` clearance + `doublePoints.Finite`! -/
theorem sub24_07_thinDonor_topCap_good_and_clear
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ
      (extra05_abs_le_16_of_le hα0 hα200) hρ0 (extra05_rho_le_32_of_le hα200 hρ8))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (side : Bool)
    {b_orig : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (hb_orig : ∀ p : attachingRegion,
      b_orig.map p = T.torusMap (if side then torusBasisBMap p else torusBasisAMap p))
    (C_par : SmoothCap4D b_orig)
    (hC_inj_outer : Set.InjOn C_par.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hC_open_disj_tor : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T.torusMap '' modelPuncturedTorus4D))
    (hC_dp_inner : ∀ x y : ClosedD2, x ≠ y → C_par.disc.core x = C_par.disc.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2)
    (hC_fin_dp : C_par.disc.doublePoints.Finite)
    (hPar_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range C_par.disc.framing))
    (hPar_inner_capBdy : ∀ m : Qv.Q.S.κ,
      Disjoint (C_par.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hPar_clear_neckSlab : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range C_par.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hPar_hit_inner : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v → ‖(u : Euc2)‖ < 1 / 2 ∧ ‖(v : Euc2)‖ < 1 / 2)
    (hPar_hit_transv : ∀ (m : Qv.Q.S.κ) (u v : ClosedD2),
      C_par.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1)
    (hPar_pair : ∀ m : Qv.Q.S.κ,
      Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        C_par.disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | C_par.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D C_par.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)))
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hT_disj_Zext : Disjoint (T.torusMap '' modelPuncturedTorus4D) Z_ext)
    (hC_open_disj_Zext : Disjoint
      (C_par.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext) :
    ∃ C_ext : SmoothCap4D (sub25BInj_thinDonorBoundary T hd0 hd1 side),
      CdxUltra25TopCapGood (sep := sep) C_ext ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        ((T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D) ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext ∧
      C_ext.disc.doublePoints.Finite := by
  obtain ⟨C_ext, hSm, hBdy, hNS, hIn, hTr, hPair, hDthin, hZ, hFin⟩ :=
    sub25BInj_donor_topCap_v3_transport_of_parSubCap (sep := sep) hα0 hα200 hρ0 hρ8 T hd0 hd1 side
      hb_orig C_par hC_inj_outer hC_open_disj_tor hC_dp_inner hC_fin_dp hPar_small
      hPar_inner_capBdy hPar_clear_neckSlab hPar_hit_inner hPar_hit_transv hPar_pair
      hZext_cl hT_disj_Zext hC_open_disj_Zext
  exact ⟨C_ext, ⟨hSm, hBdy, hNS, hIn, hTr, hPair⟩, hDthin, hZ, hFin⟩

/-! ## Section 4: Global Multi-Crossing Assembly → `V0Round1WitnessV3` & Path Alpha Closer -/

/-- **Global Mixed-A/B Multi-Crossing Stage-2 Resolution Package (`Sub24MultiCrossingGlobalSpec`)**:
Packages a family `br : ∀ x, Sub24MultiCrossingBranchData x` (mixing arbitrary A/B branches,
`g = 0` and `g ≥ 1`, distinct-branch and self-hit crossings) satisfying the exact frozen
`Stage2Surgery_V5` (`L878, L884–887`) and `V0_03B` (`L161, L164`) invariants! -/
set_option maxHeartbeats 1600000 in
structure Sub24MultiCrossingGlobalSpec where
  br : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    Sub24MultiCrossingBranchData (sep := sep) x
  parBodies_pw :
    Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) =>
      Disjoint (br x).bodyEnv (br y).bodyEnv
  parBody_disj_foreign_stage1 : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (l : Qv.Q.S.κ), x.1 ≠ l →
    Disjoint (br x).bodyEnv (S1.T l).stage.toThickened.thickening
  par_disj_localFill : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    Disjoint ((br x).bodyEnv ∪ (br x).openCapsEnv) (s2bLocalFillGropeUnion S1)
  parOpenCaps_disj_stage1 : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (l : Qv.Q.S.κ),
    Disjoint (br x).openCapsEnv (S1.T l).stage.toThickened.thickening
  parOpenCaps_disj_otherParBodies :
    ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), x ≠ y →
      Disjoint (br x).openCapsEnv (br y).bodyEnv
  parOwnCollar : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    Disjoint ((br x).bodyEnv ∪ (br x).openCapsEnv)
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  parForeignCollar : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (l : Qv.Q.S.κ), x.1 ≠ l →
    Disjoint ((br x).bodyEnv ∪ (br x).openCapsEnv)
      (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
    Disjoint (br x).bodyEnv (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
    Disjoint (br x).bodyEnv ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hOpen_bB : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
    Disjoint ((br x).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)

/-- Builds a literal `CdxUltra25CarrierBranchResolution` directly from `Sub24MultiCrossingGlobalSpec`. -/
def sub24_07_multiCrossing_to_carrierResolution
    (spec : Sub24MultiCrossingGlobalSpec (sep := sep)) :
    CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill) := by
  let P_br (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      SwarmV5.SwarmOblig2BPushedCapBranchData (extra05E_sub25_parBdry x)
        (S1.T x.1).stage.toThickened.thickening :=
    (spec.br x).toPushed
  have hB (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (P_br x).bodyEnv = (spec.br x).bodyEnv := (spec.br x).toPushed_bodyEnv
  have hO (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (P_br x).openCapsEnv = (spec.br x).openCapsEnv := (spec.br x).toPushed_openCapsEnv
  refine {
    hG_eq := sep.hG_eq
    branchA := fun k j h => P_br ⟨k, ⟨.inl j, h⟩⟩
    branchB := fun k j h => P_br ⟨k, ⟨.inr j, h⟩⟩
    parBodies_pw := fun x y hxy => by
      have h1 : (match x.2.1, x.2.2 with
          | .inl j, h => (P_br ⟨x.1, ⟨.inl j, h⟩⟩).bodyEnv
          | .inr j, h => (P_br ⟨x.1, ⟨.inr j, h⟩⟩).bodyEnv) = (spec.br x).bodyEnv := by
        rcases x with ⟨k, ⟨j | j, h⟩⟩ <;> exact hB _
      have h2 : (match y.2.1, y.2.2 with
          | .inl j, h => (P_br ⟨y.1, ⟨.inl j, h⟩⟩).bodyEnv
          | .inr j, h => (P_br ⟨y.1, ⟨.inr j, h⟩⟩).bodyEnv) = (spec.br y).bodyEnv := by
        rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> exact hB _
      rw [h1, h2]; exact spec.parBodies_pw hxy
    parBody_disj_foreign_stage1 := fun k l hkl j h =>
      ⟨(hB ⟨k, ⟨.inl j, h⟩⟩).symm ▸ spec.parBody_disj_foreign_stage1 ⟨k, ⟨.inl j, h⟩⟩ l hkl,
       (hB ⟨k, ⟨.inr j, h⟩⟩).symm ▸ spec.parBody_disj_foreign_stage1 ⟨k, ⟨.inr j, h⟩⟩ l hkl⟩
    par_disj_localFill := fun k j h =>
      ⟨by rw [hB, hO]; exact spec.par_disj_localFill ⟨k, ⟨.inl j, h⟩⟩,
       by rw [hB, hO]; exact spec.par_disj_localFill ⟨k, ⟨.inr j, h⟩⟩⟩
    parOpenCaps_disj_stage1 := fun k l j h =>
      ⟨(hO ⟨k, ⟨.inl j, h⟩⟩).symm ▸ spec.parOpenCaps_disj_stage1 ⟨k, ⟨.inl j, h⟩⟩ l,
       (hO ⟨k, ⟨.inr j, h⟩⟩).symm ▸ spec.parOpenCaps_disj_stage1 ⟨k, ⟨.inr j, h⟩⟩ l⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have h1 : (match x.2.1, x.2.2 with
          | .inl j, h => (P_br ⟨x.1, ⟨.inl j, h⟩⟩).openCapsEnv
          | .inr j, h => (P_br ⟨x.1, ⟨.inr j, h⟩⟩).openCapsEnv) = (spec.br x).openCapsEnv := by
        rcases x with ⟨k, ⟨j | j, h⟩⟩ <;> exact hO _
      have h2 : (match y.2.1, y.2.2 with
          | .inl j, h => (P_br ⟨y.1, ⟨.inl j, h⟩⟩).bodyEnv
          | .inr j, h => (P_br ⟨y.1, ⟨.inr j, h⟩⟩).bodyEnv) = (spec.br y).bodyEnv := by
        rcases y with ⟨k, ⟨j | j, h⟩⟩ <;> exact hB _
      rw [h1, h2]; exact spec.parOpenCaps_disj_otherParBodies x y hxy
    parOwnCollar := fun k j h =>
      ⟨by rw [hB, hO]; exact spec.parOwnCollar ⟨k, ⟨.inl j, h⟩⟩,
       by rw [hB, hO]; exact spec.parOwnCollar ⟨k, ⟨.inr j, h⟩⟩⟩
    parForeignCollar := fun k l hkl j h =>
      ⟨by rw [hB, hO]; exact spec.parForeignCollar ⟨k, ⟨.inl j, h⟩⟩ l hkl,
       by rw [hB, hO]; exact spec.parForeignCollar ⟨k, ⟨.inr j, h⟩⟩ l hkl⟩
    parSmall := fun k j h =>
      ⟨by rw [hB, hO]; exact (spec.br ⟨k, ⟨.inl j, h⟩⟩).small_branch,
       by rw [hB, hO]; exact (spec.br ⟨k, ⟨.inr j, h⟩⟩).small_branch⟩ }

/-- Builds a literal `SwarmV5.SwarmOblig2BBranchResolution` when full open local-fill ball
clearance is also provided. -/
def sub24_07_multiCrossing_to_oblig2BResolution
    (spec : Sub24MultiCrossingGlobalSpec (sep := sep))
    (hLocBall : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g),
      match S1.kind k₂ j₂ with
      | .localFill .. =>
          Disjoint ((spec.br x).bodyEnv ∪ (spec.br x).openCapsEnv)
            ((S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}))
      | .parallelTorus .. => True) :
    SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill) :=
  let R := sub24_07_multiCrossing_to_carrierResolution (sep := sep) spec
  { hG_eq := R.hG_eq
    branchA := R.branchA
    branchB := R.branchB
    parBodies_pw := R.parBodies_pw
    parBody_disj_foreign_stage1 := R.parBody_disj_foreign_stage1
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ => by
      have hA := hLocBall ⟨k₁, ⟨.inl j₁, h₁⟩⟩ k₂ j₂
      have hB := hLocBall ⟨k₁, ⟨.inr j₁, h₁⟩⟩ k₂ j₂
      have hBA : (R.branchA k₁ j₁ h₁).bodyEnv = (spec.br ⟨k₁, ⟨.inl j₁, h₁⟩⟩).bodyEnv :=
        (spec.br ⟨k₁, ⟨.inl j₁, h₁⟩⟩).toPushed_bodyEnv
      have hOA : (R.branchA k₁ j₁ h₁).openCapsEnv = (spec.br ⟨k₁, ⟨.inl j₁, h₁⟩⟩).openCapsEnv :=
        (spec.br ⟨k₁, ⟨.inl j₁, h₁⟩⟩).toPushed_openCapsEnv
      have hBB : (R.branchB k₁ j₁ h₁).bodyEnv = (spec.br ⟨k₁, ⟨.inr j₁, h₁⟩⟩).bodyEnv :=
        (spec.br ⟨k₁, ⟨.inr j₁, h₁⟩⟩).toPushed_bodyEnv
      have hOB : (R.branchB k₁ j₁ h₁).openCapsEnv = (spec.br ⟨k₁, ⟨.inr j₁, h₁⟩⟩).openCapsEnv :=
        (spec.br ⟨k₁, ⟨.inr j₁, h₁⟩⟩).toPushed_openCapsEnv
      cases hk : S1.kind k₂ j₂ with
      | parallelTorus => trivial
      | localFill =>
        simp only [hk] at hA hB
        exact ⟨by rw [hBA, hOA]; exact hA, by rw [hBB, hOB]; exact hB⟩
    parOpenCaps_disj_stage1 := R.parOpenCaps_disj_stage1
    parOpenCaps_disj_otherParBodies := R.parOpenCaps_disj_otherParBodies
    parOwnCollar := R.parOwnCollar
    parForeignCollar := R.parForeignCollar
    parSmall := R.parSmall }

/-- **Frozen `V0Round1WitnessV3` Assembly from ANY Mixed-A/B Multi-Crossing Stage-2 Spec**:
Unconditionally assembles `Sub24MultiCrossingGlobalSpec` into literal
`(S2_r1, Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1))` via compiled
`CdxUltra25_41.cdxUltra25_round1_of_carrier_resolution`! -/
theorem sub24_07_round1_v3_of_multiCrossing
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (spec : Sub24MultiCrossingGlobalSpec (sep := sep)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  let R := sub24_07_multiCrossing_to_carrierResolution (sep := sep) spec
  have hPush (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      cdxUltra25_carrierPush (sep := sep) R x = (spec.br x).toPushed := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
  have hBody (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv = (spec.br x).bodyEnv := by
    rw [hPush x, (spec.br x).toPushed_bodyEnv]
  refine cdxUltra25_round1_of_carrier_resolution (sep := sep) probe hClear R
    (fun x => by rw [hBody x]; exact (spec.br x).hBody_small)
    (fun x m => by rw [hBody x]; exact spec.hExact x m)
    (fun x m => by rw [hBody x]; exact spec.hCresc x m)
    (fun x m => by rw [hBody x]; exact spec.hOpen_bB x m)
    (fun x G_br hCh hOpen => by
      rw [hPush x] at hCh hOpen
      exact (spec.br x).children_topGood G_br hCh hOpen)

end MultiCrossingBranch

/-! ## Section 5: Direct Path Alpha Closer into `SwRootWireSub25ClosedLocHalfwayAngularReserve` -/

section PathAlphaCloser

/-- **Direct Path Alpha Closer (`sub24_07_sub25ClosedLocHalfwayAngularReserve_of_multiCrossing`)**:
Any provider of `Sub24MultiCrossingGlobalSpec` under the Path Alpha hypotheses
`(hFull, hClear_ang, hHalfway, sep)` immediately discharges
`SwRootWireSub25ClosedLocHalfwayAngularReserve` (closing untouched frozen `Poincare4DModern.Core.hP1A_v3`
via `SwRootWire_01.swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25`)! -/
theorem sub24_07_sub25ClosedLocHalfwayAngularReserve_of_multiCrossing
    (hBuild :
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
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
            V0Stage1ClearV3_ClosedLoc ε
              ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
                cdxUltra25B_angularReserveUnion Qv) S1 →
            Sub24ProtStage1HalfwayNeck Qv hLift S1 →
            ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
              Nonempty (Sub24MultiCrossingGlobalSpec (sep := sep))) :
    SwRootWireSub25ClosedLocHalfwayAngularReserve := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalfway ⟨sep⟩
  obtain ⟨spec⟩ := hBuild η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalfway sep
  exact sub24_07_round1_v3_of_multiCrossing (sep := sep) probe
    (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1 spec

end PathAlphaCloser

#print axioms sub24_07_compose_disj_diffeos
#print axioms sub24_07_smoothCap_mapDiffeoRel
#print axioms sub24_07_multiCrossing_baseCap_of_localPushes
#print axioms Sub24MultiCrossingBranchData.toPushed
#print axioms Sub24MultiCrossingBranchData.small_branch
#print axioms Sub24MultiCrossingBranchData.children_topGood
#print axioms sub24_07_branch_bodyEnv_lf
#print axioms sub24_07_allBodies_isClosed
#print axioms sub24_07_thinDonor_topCap_good_and_clear
#print axioms sub24_07_multiCrossing_to_carrierResolution
#print axioms sub24_07_multiCrossing_to_oblig2BResolution
#print axioms sub24_07_round1_v3_of_multiCrossing
#print axioms sub24_07_sub25ClosedLocHalfwayAngularReserve_of_multiCrossing

end Poincare4DModern.Core
