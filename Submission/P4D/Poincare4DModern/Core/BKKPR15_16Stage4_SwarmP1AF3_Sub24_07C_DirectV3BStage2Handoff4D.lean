import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07B_HalfIdMultiPuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_43_WideDirectCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Direct `V3B`-Preserving Stage-2 Branch Handoff & `V0Round1WitnessV2` Assembly
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_07C_DirectV3BStage2Handoff4D`)

Zero-duplication keystone bridging upstream multi-crossing Stage-2 geometry directly into
`V0Round1WitnessV2` + exact `Sub24V3BStageClearAt` (for BOTH `R_out = 1/2` and `R_out = 3/4`!)
WITHOUT passing through stock `SmoothModelSurfaceStage4D.ofMultiPuncturedBase` (whose internal
diffeomorphism only fixes `15/16 ≤ ‖u‖`) and WITHOUT requiring `hOpen_bB`:
1. `sub24_07C_puncturedGrope1_of_outerAnnulus`: builds a literal height-1 `SmoothModelGrope4D b 1`
   via `sub24_07B_ofMultiPuncturedBase_outerAnnulus` preserving exact `bodyCarrier`,
   `openCapsCarrier`, `CdxUltra25TopCapGood` children, `doublePoints.Finite`, AND
   `Sub24V3BStageClearAt G.stage R_out K_bB` from ANY source collar `0 < R_src < 1`!
2. `sub24_07C_embeddedGrope1_of_openClear`: handles `g = 0` embedded branches with
   `Sub24V3BStageClearAt G.stage R_out K_bB` + `CdxUltra25TopCapGood` children.
3. `sub24_07C_direct_v3b_stage2_and_witnessV2`: directly assembles
   pre-built `.parallelTorus` height-1 gropes `G_par x` into a literal
   `S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)`
   satisfying `S2_r1.GA k j = G_par ⟨k, ⟨.inl j, h⟩⟩` and `S2_r1.GB k j = G_par ⟨k, ⟨.inr j, h⟩⟩`
   EXACTLY (zero rebuilding!), PLUS literal `V0Round1WitnessV2` (zero `hOpen_bB`!) and
   `Sub24V3BStageClearAt` on EVERY `GA` and `GB` branch (both `.parallelTorus` and `.localFill`)!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

omit [SecondCountableTopology M] in
private lemma sub24_07C_capCastBoundary_extMap {K_obs : Set M}
    {b₁ b₂ : FramedDiskBoundary M K_obs} (h : b₁ = b₂) (C : SmoothCap4D b₁) :
    (SwarmV5.swarmGuideCapCastBoundary h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

private def sub24_07C_seamHandlePt {g : ℕ} {R_src : ℝ} (hRsrc1 : R_src < 1)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ) (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src) (j : Fin g) (p : attachingRegion) : StandardHandle :=
  (⟨u j + δ j • (p.1.1 : Euc 2), by
    rw [mem_closedBall_zero_iff]
    calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
      _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      _ ≤ 1 := ((hu_in j).trans hRsrc1).le⟩, p.1.2)

/-! ## Section 1: Per-Branch Height-1 Grope Builders Preserving `Sub24V3BStageClearAt` -/

/-- **Punctured (`g ≥ 1`) Height-1 Grope Builder with Exact `Sub24V3BStageClearAt`**:
Uses `sub24_07B_ofMultiPuncturedBase_outerAnnulus` (NOT stock `ofMultiPuncturedBase`!) so that
ANY pre-reparam source collar `0 < R_src < 1` maps cleanly onto ANY target outer collar
`1/4 < R_out < 1` (e.g. `R_out = 1/2` or `3/4`), preserving exact `bodyCarrier`,
`openCapsCarrier`, `CdxUltra25TopCapGood` on all children, and `Sub24V3BStageClearAt G.stage R_out K_bB`! -/
theorem sub24_07C_puncturedGrope1_of_outerAnnulus
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    {R_src R_out : ℝ} (hRsrc0 : 0 < R_src) (hRsrc1 : R_src < 1)
    (hRout_gt : (1 / 4 : ℝ) < R_out) (hRout1 : R_out < 1)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
      S_lower)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ z ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      C.disc.extMap (handleToEuc4 (sub24_07C_seamHandlePt hRsrc1 u δ hδ0 hu_in j p)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
        W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
              {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
            (torusMap j '' modelPuncturedTorus4DInt) ∪
            C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
              {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})))
    (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower)
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    (hCA_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hCB_good : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j))
    {K_bB : Set M}
    (hTor_pre : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) K_bB)
    (hOuter_pre : ∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ K_bB)
    (hFiber_pre : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      ∀ v : ClosedD2,
        C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ K_bB ↔
        C.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ K_bB)
    (hPath_pre : ∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u j‖) → (∀ j : Fin g, δ j < ‖u₁' - u j‖) →
      C.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ K_bB →
      C.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ K_bB →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u j‖) ∧
          C.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ K_bB) :
    ∃ G : SmoothModelGrope4D b 1,
      Sub24V3BStageClearAt G.stage R_out K_bB ∧
      G.bodyCarrier =
        (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
         ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D) ∧
      G.openCapsCarrier =
        ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ i, (G.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (G.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childB i)) := by
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆ U_bij := by
    rintro _ ⟨p, _, rfl⟩; exact hUbij_sub ⟨p, trivial, rfl⟩
  have hBaseEq :
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
  have hC_K : Disjoint
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [hBaseEq]; exact C.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
  have hC_b : ∀ p : attachingRegion, C.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
    (C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p)
  let S_sub := sub24_07B_ofMultiPuncturedBase_outerAnnulus hg hRsrc0 hRsrc1 hRout_gt hRout1
    u δ hδ0 hu_in hu_disj
    C.disc.extMap U_bij hUbij_open C.disc.contMDiff_extMap.contMDiffOn hUbij hDom hC_inj hC_K hC_b
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hseam_glue hbase_inter_torus hseam_open
  let S : SmoothModelSurfaceStage4D b := S_sub.val
  obtain ⟨hG_eq, ψ, hψ_fix, hψ_outer, hψ_map, hBase_eq, hTor_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ :=
    S_sub.property
  have hV3B : Sub24V3BStageClearAt S R_out K_bB :=
    sub24_07B_v3bStageClear_of_outerAnnulus hg hRsrc1 hRout1 u δ hδ0 C.disc.extMap torusMap
      S hG_eq ψ hψ_fix hψ_outer hψ_map hBase_eq hTor_eq hTor_pre hOuter_pre hFiber_pre hPath_pre
  have hCastA (j : Fin S.toThickened.genus) : bA (j.cast hG_eq) = S.toThickened.basisA j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbA_eq (j.cast hG_eq) p
    have h2 := hBasisA_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  have hCastB (j : Fin S.toThickened.genus) : bB (j.cast hG_eq) = S.toThickened.basisB j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbB_eq (j.cast hG_eq) p
    have h2 := hBasisB_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  let CA' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastA j) (CA (j.cast hG_eq))
  let CB' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    SwarmV5.swarmGuideCapCastBoundary (hCastB j) (CB (j.cast hG_eq))
  have hCA'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCA_disj (j.cast hG_eq)
  have hCB'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, SwarmV5.swarmGuideCapCastBoundary_framing]; exact hCB_disj (j.cast hG_eq)
  let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S CA' CB' hCA'_disj hCB'_disj
  have hBodyEq : G.bodyCarrier =
      (C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
       ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D) := by
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    change S.toThickened.thickening = _
    rw [hThick_eq, hBaseEq]
  have hOpenEq : G.openCapsCarrier =
      ((⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})) := by
    change (⋃ j : Fin S.toThickened.genus,
          (CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin S.toThickened.genus,
          (CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) = _
    congr 1
    · ext y; simp only [mem_iUnion, CA', SwarmV5.swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]
    · ext y; simp only [mem_iUnion, CB', SwarmV5.swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]
  have hSeam : G.bodyCarrier ∩ S_lower = Set.range b.map := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨hyB, hyS⟩
      rw [hBodyEq] at hyB
      rcases hyB with ⟨p, hp_punc, rfl⟩ | hyTor
      · by_cases hp : (p.1 : Euc 2) ∈ OpenD2
        · exact (Set.disjoint_left.mp hC_punc_lower ⟨p, ⟨hp, hp_punc⟩, rfl⟩ hyS).elim
        · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
              (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
          exact ⟨q, (C.disc.agrees_boundary q).symm⟩
      · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
        exact (Set.disjoint_left.mp (htor_lower j) hj hyS).elim
    · exact subset_inter
        (G.stage.toThickened.bdry_subset.trans (SwarmV5.swarmGuide_height1_bodyCarrier_eq G ▸ Subset.rfl))
        hb_sub
  refine ⟨G, hV3B, hBodyEq, hOpenEq, hSeam,
    fun i => by simpa only [G, smoothModelGropeOne_of_basis_caps, CA',
      SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hCA_fin (i.cast hG_eq),
    fun i => by simpa only [G, smoothModelGropeOne_of_basis_caps, CB',
      SwarmV5.swarmGuideCapCastBoundary_doublePoints] using hCB_fin (i.cast hG_eq),
    fun i => cdxUltra25_topCapGood_congr (CA (i.cast hG_eq)) (G.childA i)
      (SwarmV5.swarmGuideCapCastBoundary_framing (hCastA i) (CA (i.cast hG_eq)))
      (sub24_07C_capCastBoundary_extMap (hCastA i) (CA (i.cast hG_eq)))
      (hCA_good (i.cast hG_eq)),
    fun i => cdxUltra25_topCapGood_congr (CB (i.cast hG_eq)) (G.childB i)
      (SwarmV5.swarmGuideCapCastBoundary_framing (hCastB i) (CB (i.cast hG_eq)))
      (sub24_07C_capCastBoundary_extMap (hCastB i) (CB (i.cast hG_eq)))
      (hCB_good (i.cast hG_eq))⟩

/-- **Embedded (`g = 0`) Height-1 Grope Builder with Automatic `Sub24V3BStageClearAt`**:
Turns any embedded cap `C` whose open body avoids `K_bB` into a height-1 `SmoothModelGrope4D b 1`
carrying `Sub24V3BStageClearAt G.stage R_out K_bB` (for EVERY `1/4 ≤ R_out`) and
`CdxUltra25TopCapGood` on all children. -/
theorem sub24_07C_embeddedGrope1_of_openClear
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    (C : SmoothCap4D b)
    (hInj : Function.Injective C.disc.framing)
    (hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
    {R_out : ℝ} (hRout : (1 / 4 : ℝ) ≤ R_out) {K_bB : Set M}
    (hOpen_bB : Disjoint (Set.range C.disc.framing \ Set.range b.map) K_bB)
    (hSmall : HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C.disc.framing))
    (hOpen_capBdy : Disjoint (C.disc.framing '' handleInterior) (v0AllCapBdy Qv))
    (hClear_exact : ∀ m : Qv.Q.S.κ,
      Disjoint (Set.range C.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) :
    ∃ G : SmoothModelGrope4D b 1,
      Sub24V3BStageClearAt G.stage R_out K_bB ∧
      G.bodyCarrier ⊆ Set.range C.disc.framing ∧
      G.openCapsCarrier ⊆ C.disc.framing '' handleInterior ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ i, (G.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (G.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G.childB i)) := by
  obtain ⟨G, hCar, hSeam, hOpenSub, hfA, hfB⟩ :=
    SwarmV5.swarm_guide_stage2_branch_of_embedded_cap C hInj hb_sub hOpen_lower
  have hBody_sub : G.bodyCarrier ⊆ Set.range C.disc.framing := subset_union_left.trans hCar
  have hThick_sub : G.stage.toThickened.thickening ⊆ Set.range C.disc.framing := by
    rw [← SwarmV5.swarmGuide_height1_bodyCarrier_eq G]; exact hBody_sub
  have hV3B : Sub24V3BStageClearAt G.stage R_out K_bB :=
    sub24_07B_v3bStageClear_of_openThick_disj G.stage hRout
      (hOpen_bB.mono_left (sdiff_subset_sdiff_left hThick_sub))
  have hTop {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (C_top : SmoothCap4D b')
      (hFram : Set.range C_top.disc.framing ⊆ Set.range C.disc.framing)
      (hInner : C_top.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆ G.openCapsCarrier) :
      CdxUltra25TopCapGood (sep := sep) C_top := by
    have hCore : Set.range C_top.disc.core ⊆ Set.range C.disc.framing :=
      C_top.disc.range_core_subset.trans hFram
    have hCapBdy (m : Qv.Q.S.κ) :
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        v0AllCapBdy Qv := fun _ h => Set.mem_iUnion.mpr ⟨m, h⟩
    have hClearBdy (m : Qv.Q.S.κ) := hOpen_capBdy.mono (hInner.trans hOpenSub) (hCapBdy m)
    have hExt (m : Qv.Q.S.κ) := (hClear_exact m).mono_left hCore
    have hNS (m : Qv.Q.S.κ) := (hExt m).mono_right
      (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m))
    have hMB (m : Qv.Q.S.κ) : Disjoint (Set.range C_top.disc.core) (Set.range (sep.M_B1 m).disc.core) :=
      (hExt m).mono_right Set.subset_union_right
    have hNe (m : Qv.Q.S.κ) (u v : ClosedD2) (h : C_top.disc.core u = (sep.M_B1 m).disc.core v) : False :=
      Set.disjoint_left.mp (hMB m) ⟨u, rfl⟩ ⟨v, h.symm⟩
    exact ⟨hSmall.mono hFram, hClearBdy, hNS,
      fun m u v h => (hNe m u v h).elim, fun m u v h => (hNe m u v h).elim,
      fun m => ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
        (v0Stage4Obs Qv) ∅ C_top (sep.M_B1 m) (hMB m)).choose⟩⟩
  refine ⟨G, hV3B, hBody_sub, hOpenSub, hSeam, hfA, hfB, fun i => ?_, fun i => ?_⟩
  · apply hTop (G.childA i)
    · exact ((extra05_height1_childFraming_sub G).1 i).trans
        ((Set.union_subset Set.subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G)).trans hCar)
    · rintro _ ⟨u, hu, rfl⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)
  · apply hTop (G.childB i)
    · exact ((extra05_height1_childFraming_sub G).2 i).trans
        ((Set.union_subset Set.subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G)).trans hCar)
    · rintro _ ⟨u, hu, rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)

/-! ## Section 2: Direct `V3B` Stage-2 Handoff & `V0Round1WitnessV2` Assembly (Zero `hOpen_bB`!) -/

set_option maxHeartbeats 1200000 in
/-- **Direct `V3B` Stage-2 Handoff + `V0Round1WitnessV2` + Global `Sub24V3BStageClearAt`**:
Assembles ANY family of pre-built `.parallelTorus` height-1 gropes `G_par x` (carrying
`Sub24V3BStageClearAt (G_par x).stage R_out (v6StepDKbB Qv)` — ZERO `hOpen_bB`!) into:
1. A literal `S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)`
   preserving EVERY `.parallelTorus` branch `S2_r1.GA k j = G_par ⟨k, ⟨.inl j, h⟩⟩` and
   `S2_r1.GB k j = G_par ⟨k, ⟨.inr j, h⟩⟩` EXACTLY (no stock `ofMultiPuncturedBase` rebuild!),
2. A literal `W2 : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1`,
3. `Sub24V3BStageClearAt (S2_r1.GA l j).stage R_out (v6StepDKbB Qv)` and
   `Sub24V3BStageClearAt (S2_r1.GB l j).stage R_out (v6StepDKbB Qv)` for ALL `(l, j)`
   (both `.parallelTorus` and `.localFill`)! -/
theorem sub24_07C_direct_v3b_stage2_and_witnessV2
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {R_out : ℝ} (hRout : (1 / 4 : ℝ) ≤ R_out)
    (G_par : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
    (hSeam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      (G_par x).bodyCarrier ∩ (S1.T x.1).stage.toThickened.thickening =
        Set.range (extra05E_sub25_parBdry x).map)
    (hV3B : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Sub24V3BStageClearAt (G_par x).stage R_out (v6StepDKbB Qv))
    (hFinA : ∀ x i, ((G_par x).childA i).disc.doublePoints.Finite)
    (hFinB : ∀ x i, ((G_par x).childB i).disc.doublePoints.Finite)
    (hGoodA : ∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childA i))
    (hGoodB : ∀ x i, CdxUltra25TopCapGood (sep := sep) ((G_par x).childB i))
    (hBody_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (G_par x).bodyCarrier)
    (hBranch_small : ∀ x, HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)
      ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier))
    (parBodies_pw :
      Pairwise fun (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) =>
        Disjoint (G_par x).bodyCarrier (G_par y).bodyCarrier)
    (parBody_disj_foreign_stage1 : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (l : Qv.Q.S.κ), x.1 ≠ l →
      Disjoint (G_par x).bodyCarrier (S1.T l).stage.toThickened.thickening)
    (par_disj_localFill : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier) (s2bLocalFillGropeUnion S1))
    (parOpenCaps_disj_stage1 : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (l : Qv.Q.S.κ),
      Disjoint (G_par x).openCapsCarrier (S1.T l).stage.toThickened.thickening)
    (parOpenCaps_disj_otherParBodies :
      ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), x ≠ y →
        Disjoint (G_par x).openCapsCarrier (G_par y).bodyCarrier)
    (parOwnCollar : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
        ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf))
    (parForeignCollar : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (l : Qv.Q.S.κ), x.1 ≠ l →
      Disjoint ((G_par x).bodyCarrier ∪ (G_par x).openCapsCarrier)
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (G_par x).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (G_par x).bodyCarrier ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) ∧
      (∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
        Sub24V3BStageClearAt (S2_r1.GA l j).stage R_out (v6StepDKbB Qv) ∧
        Sub24V3BStageClearAt (S2_r1.GB l j).stage R_out (v6StepDKbB Qv)) ∧
      (∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
        (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
        S2_r1.GA k j = G_par ⟨k, ⟨.inl j, h⟩⟩ ∧
        S2_r1.GB k j = G_par ⟨k, ⟨.inr j, h⟩⟩) := by
  have hStage1_props (k : Qv.Q.S.κ) :
      (S1.T k).stage.toThickened.thickening =
        S1.B.swarmRetainedBase S1.ρ k ∪ ⋃ j, (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisA (j.cast (sep.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisAMap p)) ∧
      (∀ (j : Fin (S1.C k).g) (p : attachingRegion),
        ((S1.T k).stage.toThickened.basisB (j.cast (sep.hG_eq k).symm)).map p =
          (S1.t k).torusMap j (torusBasisBMap p)) := by
    obtain ⟨_, hTh, hA, hB⟩ := S1.stage1_basis_props k
    exact ⟨hTh, hA, hB⟩
  have hLoopLe : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      SwarmV5.swarmGuidePieceRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <|
      (show extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]).trans <|
      (extra05E_r1Cap_le_topCapRadius η_fill t).trans <|
      (extra05_topCap_le_branchSub η_fill t).trans
        (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)
  have hLoop_le_body : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05E_r1BodyRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t).trans <|
      (show (1 / 1000 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
        chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t by
        linarith [(chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t]).trans
        (chainControlRadius_le_self _ (by omega) t)
  have hLoop_le_r1Cap : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1CapRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <| by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]
  -- Build per-(k,j) branch pair preserving `G_par` identically on `.parallelTorus`
  let locBall (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) : Set M :=
    (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (sep.hG_eq k))‖ < (S1.δ k).1 (j.cast (sep.hG_eq k)) ∧
      (p.2 : Euc 2) ∈ OpenD2})
  have hBuild (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) :
      ∃ (GA : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisA j) 1)
        (GB : SmoothModelGrope4D ((S1.T k).stage.toThickened.basisB j) 1),
        GA.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening = Set.range ((S1.T k).stage.toThickened.basisA j).map ∧
        GB.bodyCarrier ∩ (S1.T k).stage.toThickened.thickening = Set.range ((S1.T k).stage.toThickened.basisB j).map ∧
        (∀ h : S1.isParTorus k (j.cast (sep.hG_eq k)),
          GA = G_par ⟨k, ⟨.inl j, h⟩⟩ ∧ GB = G_par ⟨k, ⟨.inr j, h⟩⟩) ∧
        (¬ S1.isParTorus k (j.cast (sep.hG_eq k)) →
          GA.bodyCarrier ⊆ locBall k j ∧ GB.bodyCarrier ⊆ locBall k j ∧
          GA.openCapsCarrier ⊆ locBall k j ∧ GB.openCapsCarrier ⊆ locBall k j ∧
          Disjoint GA.carrier GB.carrier ∧
          Disjoint GA.openCapsCarrier (S1.T k).stage.toThickened.thickening ∧
          Disjoint GB.openCapsCarrier (S1.T k).stage.toThickened.thickening ∧
          GA.carrier ⊆ s2bLocalFillGropeUnion S1 ∧ GB.carrier ⊆ s2bLocalFillGropeUnion S1) ∧
        (∀ l, (GA.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GA.childB l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childA l).disc.doublePoints.Finite) ∧
        (∀ l, (GB.childB l).disc.doublePoints.Finite) := by
    let j0 : Fin (S1.C k).g := j.cast (sep.hG_eq k)
    have hcast : j0.cast (sep.hG_eq k).symm = j := Fin.ext rfl
    by_cases hpar : S1.isParTorus k j0
    · refine ⟨G_par ⟨k, ⟨.inl j, hpar⟩⟩, G_par ⟨k, ⟨.inr j, hpar⟩⟩,
        hSeam ⟨k, ⟨.inl j, hpar⟩⟩, hSeam ⟨k, ⟨.inr j, hpar⟩⟩,
        fun _ => ⟨rfl, rfl⟩, fun hn => False.elim (hn hpar),
        hFinA _, hFinB _, hFinA _, hFinB _⟩
    · obtain ⟨hTh, hA_eq, hB_eq⟩ := hStage1_props k
      cases hk : S1.kind k j0 with
      | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill V fill htor_eq hret hoth _ _ _ =>
        have hbA : fill.bA = (S1.T k).stage.toThickened.basisA j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbA_map p; have h2 := hA_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        have hbB : fill.bB = (S1.T k).stage.toThickened.basisB j := by
          apply framedDiskBoundary_ext_map; funext p
          have h1 := fill.hbB_map p; have h2 := hB_eq j0 p
          rw [hcast, htor_eq] at h2; exact h1.trans h2.symm
        let GA := SwarmV5.grope1CastBoundary hbA fill.GA
        let GB := SwarmV5.grope1CastBoundary hbB fill.GB
        have hGA_car : GA.carrier = fill.GA.carrier := SwarmV5.grope1CastBoundary_carrier hbA fill.GA
        have hGB_car : GB.carrier = fill.GB.carrier := SwarmV5.grope1CastBoundary_carrier hbB fill.GB
        have hGA_body : GA.bodyCarrier = fill.GA.bodyCarrier := SwarmV5.grope1CastBoundary_bodyCarrier hbA fill.GA
        have hGB_body : GB.bodyCarrier = fill.GB.bodyCarrier := SwarmV5.grope1CastBoundary_bodyCarrier hbB fill.GB
        have hGA_open : GA.openCapsCarrier = fill.GA.openCapsCarrier := SwarmV5.grope1CastBoundary_openCapsCarrier hbA fill.GA
        have hGB_open : GB.openCapsCarrier = fill.GB.openCapsCarrier := SwarmV5.grope1CastBoundary_openCapsCarrier hbB fill.GB
        refine ⟨GA, GB, ?_, ?_, fun h => False.elim (hpar h),
          fun _ => ⟨hGA_body ▸ (subset_union_left.trans fill.hGA_sub),
            hGB_body ▸ (subset_union_left.trans fill.hGB_sub),
            hGA_open ▸ ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub),
            hGB_open ▸ ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub),
            by rw [hGA_car, hGB_car]; exact fill.hGA_GB_disj, ?_, ?_, ?_, ?_⟩,
          SwarmV5.grope1CastBoundary_finiteA hbA fill.GA fill.hGA_finA,
          SwarmV5.grope1CastBoundary_finiteB hbA fill.GA fill.hGA_finB,
          SwarmV5.grope1CastBoundary_finiteA hbB fill.GB fill.hGB_finA,
          SwarmV5.grope1CastBoundary_finiteB hbB fill.GB fill.hGB_finB⟩
        · rw [hGA_body, hTh]
          refine subset_antisymm ?_ (fun y hy => ⟨by rw [← hGA_body]; exact (GA.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy, hTh ▸ (S1.T k).stage.toThickened.basisA_subset j hy⟩)
          rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGA_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GA.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGA_seam, hbA] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGA_sub (Or.inl hyB)) hyTor).elim
        · rw [hGB_body, hTh]
          refine subset_antisymm ?_ (fun y hy => ⟨by rw [← hGB_body]; exact (GB.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy, hTh ▸ (S1.T k).stage.toThickened.basisB_subset j hy⟩)
          rintro y ⟨hyB, hyRet | hyTorU⟩
          · exact (Set.disjoint_left.mp hret (fill.hGB_sub (Or.inl hyB)) hyRet).elim
          · rcases mem_iUnion.mp hyTorU with ⟨l, hyTor⟩
            by_cases hlj : l = j0
            · rw [hlj, htor_eq] at hyTor
              have hmem : y ∈ fill.GB.bodyCarrier ∩ fill.torusMap '' modelPuncturedTorus4D := ⟨hyB, hyTor⟩
              rw [fill.hGB_seam, hbB] at hmem; exact hmem
            · exact (Set.disjoint_left.mp (hoth l hlj) (fill.hGB_sub (Or.inl hyB)) hyTor).elim
        · rw [hGA_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGA_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GA).trans fill.hGA_sub)
        · rw [hGB_open, hTh]
          refine Disjoint.union_right (hret.mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub))
            (disjoint_iUnion_right.mpr fun l => ?_)
          by_cases hlj : l = j0
          · rw [hlj, htor_eq]; exact fill.hGB_openCaps_disj_torus
          · exact (hoth l hlj).mono_left ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier fill.GB).trans fill.hGB_sub)
        · rw [hGA_car]; intro y hy; refine mem_iUnion.mpr ⟨⟨k, j0⟩, ?_⟩; simp only [hk]; exact Or.inl hy
        · rw [hGB_car]; intro y hy; refine mem_iUnion.mpr ⟨⟨k, j0⟩, ?_⟩; simp only [hk]; exact Or.inr hy
  choose GA GB hSeamA hSeamB hParEq hLocProps hfAA hfAB hfBA hfBB using hBuild
  have hOpenAvoidSelf : ∀ {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (G : SmoothModelGrope4D b' 1), Disjoint G.openCapsCarrier G.bodyCarrier := fun G => by
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inl r)).mono_right (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_left.mpr fun r =>
        (G.child_openCaps_disj_body (.inr r)).mono_right (subset_union_left.trans subset_union_left))
  have hBodyPw : Pairwise fun (x y : Σ k : Qv.Q.S.κ,
      Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) =>
        Disjoint
          (Sum.elim (fun j => (GA x.1 j).bodyCarrier) (fun j => (GB x.1 j).bodyCarrier) x.2)
          (Sum.elim (fun j => (GA y.1 j).bodyCarrier) (fun j => (GB y.1 j).bodyCarrier) y.2) := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
    let j₁ := Sum.elim id id i₁; let j₂ := Sum.elim id id i₂
    by_cases hp1 : S1.isParTorus k₁ (j₁.cast (sep.hG_eq k₁)) <;>
      by_cases hp2 : S1.isParTorus k₂ (j₂.cast (sep.hG_eq k₂))
    · have hne' : (⟨k₁, ⟨i₁, hp1⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) ≠ ⟨k₂, ⟨i₂, hp2⟩⟩ := by
        intro h; have hk : k₁ = k₂ := congrArg Sigma.fst h; subst hk
        have hi : i₁ = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2); subst hi; exact hne rfl
      have hdisj := @parBodies_pw ⟨k₁, ⟨i₁, hp1⟩⟩ ⟨k₂, ⟨i₂, hp2⟩⟩ hne'
      rcases i₁ with a | a <;> rcases i₂ with b | b
      · simp only [Sum.elim_inl]; rw [(hParEq k₁ a hp1).1, (hParEq k₂ b hp2).1]; exact hdisj
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k₁ a hp1).1, (hParEq k₂ b hp2).2]; exact hdisj
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k₁ a hp1).2, (hParEq k₂ b hp2).1]; exact hdisj
      · simp only [Sum.elim_inr]; rw [(hParEq k₁ a hp1).2, (hParEq k₂ b hp2).2]; exact hdisj
    · rcases i₁ with a | a <;> rcases i₂ with b | b
      · simp only [Sum.elim_inl]; rw [(hParEq k₁ a hp1).1]
        exact (par_disj_localFill ⟨k₁, ⟨.inl a, hp1⟩⟩).mono subset_union_left
          (subset_union_left.trans (hLocProps k₂ b hp2).2.2.2.2.2.2.2.1)
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k₁ a hp1).1]
        exact (par_disj_localFill ⟨k₁, ⟨.inl a, hp1⟩⟩).mono subset_union_left
          (subset_union_left.trans (hLocProps k₂ b hp2).2.2.2.2.2.2.2.2)
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k₁ a hp1).2]
        exact (par_disj_localFill ⟨k₁, ⟨.inr a, hp1⟩⟩).mono subset_union_left
          (subset_union_left.trans (hLocProps k₂ b hp2).2.2.2.2.2.2.2.1)
      · simp only [Sum.elim_inr]; rw [(hParEq k₁ a hp1).2]
        exact (par_disj_localFill ⟨k₁, ⟨.inr a, hp1⟩⟩).mono subset_union_left
          (subset_union_left.trans (hLocProps k₂ b hp2).2.2.2.2.2.2.2.2)
    · rcases i₁ with a | a <;> rcases i₂ with b | b
      · simp only [Sum.elim_inl]; rw [(hParEq k₂ b hp2).1]
        exact (par_disj_localFill ⟨k₂, ⟨.inl b, hp2⟩⟩).symm.mono
          (subset_union_left.trans (hLocProps k₁ a hp1).2.2.2.2.2.2.2.1) subset_union_left
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k₂ b hp2).2]
        exact (par_disj_localFill ⟨k₂, ⟨.inr b, hp2⟩⟩).symm.mono
          (subset_union_left.trans (hLocProps k₁ a hp1).2.2.2.2.2.2.2.1) subset_union_left
      · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k₂ b hp2).1]
        exact (par_disj_localFill ⟨k₂, ⟨.inl b, hp2⟩⟩).symm.mono
          (subset_union_left.trans (hLocProps k₁ a hp1).2.2.2.2.2.2.2.2) subset_union_left
      · simp only [Sum.elim_inr]; rw [(hParEq k₂ b hp2).2]
        exact (par_disj_localFill ⟨k₂, ⟨.inr b, hp2⟩⟩).symm.mono
          (subset_union_left.trans (hLocProps k₁ a hp1).2.2.2.2.2.2.2.2) subset_union_left
    · by_cases hkj : (⟨k₁, j₁.cast (sep.hG_eq k₁)⟩ : Σ k, Fin (S1.C k).g) = ⟨k₂, j₂.cast (sep.hG_eq k₂)⟩
      · have hk : k₁ = k₂ := congrArg Sigma.fst hkj; subst hk
        have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
        rcases i₁ with a | a <;> rcases i₂ with b | b
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
        · dsimp only [j₁, j₂] at hj; subst hj
          exact (hLocProps k₁ a hp1).2.2.2.2.1.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj
          exact (hLocProps k₁ a hp1).2.2.2.2.1.symm.mono subset_union_left subset_union_left
        · dsimp only [j₁, j₂] at hj; subst hj; exact False.elim (hne rfl)
      · have hloc := S1.localFill_pw k₁ (j₁.cast (sep.hG_eq k₁)) k₂ (j₂.cast (sep.hG_eq k₂)) hkj
        cases hk1 : S1.kind k₁ (j₁.cast (sep.hG_eq k₁)) with
        | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
        | localFill =>
          cases hk2 : S1.kind k₂ (j₂.cast (sep.hG_eq k₂)) with
          | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
          | localFill =>
            simp only [hk1, hk2] at hloc
            rcases i₁ with a | a <;> rcases i₂ with b | b
            · exact hloc.mono (hLocProps k₁ a hp1).1 (hLocProps k₂ b hp2).1
            · exact hloc.mono (hLocProps k₁ a hp1).1 (hLocProps k₂ b hp2).2.1
            · exact hloc.mono (hLocProps k₁ a hp1).2.1 (hLocProps k₂ b hp2).1
            · exact hloc.mono (hLocProps k₁ a hp1).2.1 (hLocProps k₂ b hp2).2.1
  let S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill) :=
    { GA := GA, GB := GB, seamA := hSeamA, seamB := hSeamB
      branchBodiesDisjoint_global := hBodyPw
      branchBodyDisjointForeignStage1 := fun k l hkl i => by
        let j := Sum.elim id id i
        by_cases hpar : S1.isParTorus k (j.cast (sep.hG_eq k))
        · rcases i with a | a
          · simp only [Sum.elim_inl]; rw [(hParEq k a hpar).1]; exact parBody_disj_foreign_stage1 ⟨k, ⟨.inl a, hpar⟩⟩ l hkl
          · simp only [Sum.elim_inr]; rw [(hParEq k a hpar).2]; exact parBody_disj_foreign_stage1 ⟨k, ⟨.inr a, hpar⟩⟩ l hkl
        · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j.cast (sep.hG_eq k))
          cases hk : S1.kind k (j.cast (sep.hG_eq k)) with
          | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
          | localFill =>
            simp only [hk] at hlf; rw [(hStage1_props l).1]
            rcases i with a | a
            · exact hlf.mono_left (hLocProps k a hpar).1
            · exact hlf.mono_left (hLocProps k a hpar).2.1
      openCapsAvoidAllBodies := fun k l i => by
        let j₁ := Sum.elim id id i
        by_cases hp1 : S1.isParTorus k (j₁.cast (sep.hG_eq k))
        · have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
              (S1.T l).stage.toThickened.thickening := by
            rcases i with a | a
            · simp only [Sum.elim_inl]; rw [(hParEq k a hp1).1]; exact parOpenCaps_disj_stage1 ⟨k, ⟨.inl a, hp1⟩⟩ l
            · simp only [Sum.elim_inr]; rw [(hParEq k a hp1).2]; exact parOpenCaps_disj_stage1 ⟨k, ⟨.inr a, hp1⟩⟩ l
          have hOther : ∀ (i₂ : Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus),
              Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
                (Sum.elim (fun j => (GA l j).bodyCarrier) (fun j => (GB l j).bodyCarrier) i₂) := by
            intro i₂; let j₂ := Sum.elim id id i₂
            by_cases hp2 : S1.isParTorus l (j₂.cast (sep.hG_eq l))
            · by_cases heq : (⟨k, ⟨i, hp1⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) = ⟨l, ⟨i₂, hp2⟩⟩
              · have hk : k = l := congrArg Sigma.fst heq; subst hk
                have hi : i = i₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2); subst hi
                rcases i with a | a; exact hOpenAvoidSelf (GA k a); exact hOpenAvoidSelf (GB k a)
              · have hdisj := parOpenCaps_disj_otherParBodies ⟨k, ⟨i, hp1⟩⟩ ⟨l, ⟨i₂, hp2⟩⟩ heq
                rcases i with a | a <;> rcases i₂ with b | b
                · simp only [Sum.elim_inl]; rw [(hParEq k a hp1).1, (hParEq l b hp2).1]; exact hdisj
                · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k a hp1).1, (hParEq l b hp2).2]; exact hdisj
                · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k a hp1).2, (hParEq l b hp2).1]; exact hdisj
                · simp only [Sum.elim_inr]; rw [(hParEq k a hp1).2, (hParEq l b hp2).2]; exact hdisj
            · rcases i with a | a <;> rcases i₂ with b | b
              · simp only [Sum.elim_inl]; rw [(hParEq k a hp1).1]
                exact (par_disj_localFill ⟨k, ⟨.inl a, hp1⟩⟩).mono subset_union_right
                  (subset_union_left.trans (hLocProps l b hp2).2.2.2.2.2.2.2.1)
              · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k a hp1).1]
                exact (par_disj_localFill ⟨k, ⟨.inl a, hp1⟩⟩).mono subset_union_right
                  (subset_union_left.trans (hLocProps l b hp2).2.2.2.2.2.2.2.2)
              · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq k a hp1).2]
                exact (par_disj_localFill ⟨k, ⟨.inr a, hp1⟩⟩).mono subset_union_right
                  (subset_union_left.trans (hLocProps l b hp2).2.2.2.2.2.2.2.1)
              · simp only [Sum.elim_inr]; rw [(hParEq k a hp1).2]
                exact (par_disj_localFill ⟨k, ⟨.inr a, hp1⟩⟩).mono subset_union_right
                  (subset_union_left.trans (hLocProps l b hp2).2.2.2.2.2.2.2.2)
          exact Disjoint.union_right (Disjoint.union_right hS1
            (disjoint_iUnion_right.mpr fun j => hOther (.inl j)))
            (disjoint_iUnion_right.mpr fun j => hOther (.inr j))
        · have hS1 : Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
              (S1.T l).stage.toThickened.thickening := by
            by_cases hkl : k = l
            · subst hkl; rcases i with a | a
              · exact (hLocProps k a hp1).2.2.2.2.2.1
              · exact (hLocProps k a hp1).2.2.2.2.2.2.1
            · have hlf := S1.localFill_disj_foreign_stage1 k l hkl (j₁.cast (sep.hG_eq k))
              cases hk1 : S1.kind k (j₁.cast (sep.hG_eq k)) with
              | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
              | localFill =>
                simp only [hk1] at hlf; rw [(hStage1_props l).1]
                rcases i with a | a
                · exact hlf.mono_left (hLocProps k a hp1).2.2.1
                · exact hlf.mono_left (hLocProps k a hp1).2.2.2.1
          have hLoc_other : ∀ (i₂ : Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus),
              Disjoint (Sum.elim (fun j => (GA k j).openCapsCarrier) (fun j => (GB k j).openCapsCarrier) i)
                (Sum.elim (fun j => (GA l j).bodyCarrier) (fun j => (GB l j).bodyCarrier) i₂) := by
            intro i₂; let j₂ := Sum.elim id id i₂
            by_cases hp2 : S1.isParTorus l (j₂.cast (sep.hG_eq l))
            · rcases i with a | a <;> rcases i₂ with b | b
              · simp only [Sum.elim_inl]; rw [(hParEq l b hp2).1]
                exact (par_disj_localFill ⟨l, ⟨.inl b, hp2⟩⟩).symm.mono
                  ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocProps k a hp1).2.2.2.2.2.2.2.1)
                  subset_union_left
              · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq l b hp2).2]
                exact (par_disj_localFill ⟨l, ⟨.inr b, hp2⟩⟩).symm.mono
                  ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocProps k a hp1).2.2.2.2.2.2.2.1)
                  subset_union_left
              · simp only [Sum.elim_inl, Sum.elim_inr]; rw [(hParEq l b hp2).1]
                exact (par_disj_localFill ⟨l, ⟨.inl b, hp2⟩⟩).symm.mono
                  ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocProps k a hp1).2.2.2.2.2.2.2.2)
                  subset_union_left
              · simp only [Sum.elim_inr]; rw [(hParEq l b hp2).2]
                exact (par_disj_localFill ⟨l, ⟨.inr b, hp2⟩⟩).symm.mono
                  ((SwarmV5.swarmGuide_height1_openCaps_subset_carrier _).trans (hLocProps k a hp1).2.2.2.2.2.2.2.2)
                  subset_union_left
            · by_cases hkj : (⟨k, j₁.cast (sep.hG_eq k)⟩ : Σ m, Fin (S1.C m).g) = ⟨l, j₂.cast (sep.hG_eq l)⟩
              · have hk : k = l := congrArg Sigma.fst hkj; subst hk
                have hj : j₁ = j₂ := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj hkj).2))
                rcases i with a | a <;> rcases i₂ with b | b
                · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GA k a)
                · dsimp only [j₁, j₂] at hj; subst hj
                  exact (hLocProps k a hp1).2.2.2.2.1.mono (SwarmV5.swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
                · dsimp only [j₁, j₂] at hj; subst hj
                  exact (hLocProps k a hp1).2.2.2.2.1.symm.mono (SwarmV5.swarmGuide_height1_openCaps_subset_carrier _) subset_union_left
                · dsimp only [j₁, j₂] at hj; subst hj; exact hOpenAvoidSelf (GB k a)
              · have hloc := S1.localFill_pw k (j₁.cast (sep.hG_eq k)) l (j₂.cast (sep.hG_eq l)) hkj
                cases hk1 : S1.kind k (j₁.cast (sep.hG_eq k)) with
                | parallelTorus => exact False.elim (hp1 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk1]))
                | localFill =>
                  cases hk2 : S1.kind l (j₂.cast (sep.hG_eq l)) with
                  | parallelTorus => exact False.elim (hp2 (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk2]))
                  | localFill =>
                    simp only [hk1, hk2] at hloc
                    rcases i with a | a <;> rcases i₂ with b | b
                    · exact hloc.mono (hLocProps k a hp1).2.2.1 (hLocProps l b hp2).1
                    · exact hloc.mono (hLocProps k a hp1).2.2.1 (hLocProps l b hp2).2.1
                    · exact hloc.mono (hLocProps k a hp1).2.2.2.1 (hLocProps l b hp2).1
                    · exact hloc.mono (hLocProps k a hp1).2.2.2.1 (hLocProps l b hp2).2.1
          exact Disjoint.union_right (Disjoint.union_right hS1
            (disjoint_iUnion_right.mpr fun j => hLoc_other (.inl j)))
            (disjoint_iUnion_right.mpr fun j => hLoc_other (.inr j))
      finiteAA := hfAA, finiteAB := hfAB, finiteBA := hfBA, finiteBB := hfBB
      branchOwnCollar := fun k i => by
        let j := Sum.elim id id i
        by_cases hpar : S1.isParTorus k (j.cast (sep.hG_eq k))
        · rcases i with a | a
          · simp only [Sum.elim_inl]; rw [(hParEq k a hpar).1]; exact parOwnCollar ⟨k, ⟨.inl a, hpar⟩⟩
          · simp only [Sum.elim_inr]; rw [(hParEq k a hpar).2]; exact parOwnCollar ⟨k, ⟨.inr a, hpar⟩⟩
        · cases hk : S1.kind k (j.cast (sep.hG_eq k)) with
          | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
          | localFill _ _ _ _ _ hown _ _ =>
            rcases i with a | a
            · exact hown.mono_left (union_subset (hLocProps k a hpar).1 (hLocProps k a hpar).2.2.1)
            · exact hown.mono_left (union_subset (hLocProps k a hpar).2.1 (hLocProps k a hpar).2.2.2.1)
      branchForeignCollar := fun k l hkl i => by
        let j := Sum.elim id id i
        by_cases hpar : S1.isParTorus k (j.cast (sep.hG_eq k))
        · rcases i with a | a
          · simp only [Sum.elim_inl]; rw [(hParEq k a hpar).1]; exact parForeignCollar ⟨k, ⟨.inl a, hpar⟩⟩ l hkl
          · simp only [Sum.elim_inr]; rw [(hParEq k a hpar).2]; exact parForeignCollar ⟨k, ⟨.inr a, hpar⟩⟩ l hkl
        · cases hk : S1.kind k (j.cast (sep.hG_eq k)) with
          | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
          | localFill _ _ _ _ _ _ hfor _ =>
            rcases i with a | a
            · exact (hfor l hkl.symm).mono_left (union_subset (hLocProps k a hpar).1 (hLocProps k a hpar).2.2.1)
            · exact (hfor l hkl.symm).mono_left (union_subset (hLocProps k a hpar).2.1 (hLocProps k a hpar).2.2.2.1)
      branchSmall := fun k i => by
        let j := Sum.elim id id i
        by_cases hpar : S1.isParTorus k (j.cast (sep.hG_eq k))
        · rcases i with a | a
          · simp only [Sum.elim_inl]; rw [(hParEq k a hpar).1]; exact hBranch_small ⟨k, ⟨.inl a, hpar⟩⟩
          · simp only [Sum.elim_inr]; rw [(hParEq k a hpar).2]; exact hBranch_small ⟨k, ⟨.inr a, hpar⟩⟩
        · cases hk : S1.kind k (j.cast (sep.hG_eq k)) with
          | parallelTorus => exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
          | localFill _ _ _ _ _ _ _ hsm =>
            rcases i with a | a
            · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono
                (union_subset (hLocProps k a hpar).1 (hLocProps k a hpar).2.2.1)
            · exact (hasControlDiameter_mono_radius hLoopLe hsm).mono
                (union_subset (hLocProps k a hpar).2.1 (hLocProps k a hpar).2.2.2.1) }
  -- Local-fill ball clearances
  have hLocBall_diam (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (locBall l j) := by
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill _ _ _ _ _ _ _ hsm => exact hsm
  have hLocBall_clear_Zextra (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      Disjoint (locBall l j) (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) := by
    have hkj := hClear.2.2.2.1 l (j.cast (sep.hG_eq l))
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hkj
      exact hkj.1.mono (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le)))
        (subset_union_left.trans subset_union_left)
  have hLocBall_clear_exact (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) (m : Qv.Q.S.κ) :
      Disjoint (locBall l j) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (sep.hM1_clear_localFill_closed m l (j.cast (sep.hG_eq l)) hnp).mono
      (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le))) subset_union_right
  have hCapBdy_sub_outCaps (m : Qv.Q.S.κ) :
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        outCaps.toF3S2.clean.carrierUnion := by
    have hA : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capA m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capA m).disc.agrees_boundary p⟩
    have hB : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capB m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capB m).disc.agrees_boundary p⟩
    exact (union_subset_union hA hB).trans
      (Set.subset_iUnion (fun k =>
        Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
        Set.range (outCaps.toF3S2.clean.capB k).disc.framing) m)
  have hKbB_sub_outCaps : v6StepDKbB Qv ⊆ outCaps.toF3S2.clean.carrierUnion :=
    Set.iUnion_subset fun m => Set.subset_union_right.trans (hCapBdy_sub_outCaps m)
  have hExact_sub_NS (m : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
    extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)
  have hExact_sub_MB (m : Qv.Q.S.κ) :
      Set.range (sep.M_B1 m).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := subset_union_right
  -- Top-cap properties for every `t : Extra05TopCapIdx S2_r1`
  have hTop_all (t : Extra05TopCapIdx S2_r1) : CdxUltra25TopCapGood (sep := sep) (extra05_topCap S2_r1 t) := by
    rcases t with ⟨l, j, branchIsB, capIsB, i⟩
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · cases branchIsB <;> cases capIsB
      · change CdxUltra25TopCapGood (sep := sep) ((GA l j).childA i)
        exact (fun (G0 : SmoothModelGrope4D ((S1.T l).stage.toThickened.basisA j) 1)
          (h : G0 = G_par ⟨l, ⟨.inl j, hpar⟩⟩) (i' : Fin G0.stage.toThickened.genus) =>
            (by subst h; exact hGoodA ⟨l, ⟨.inl j, hpar⟩⟩ i' :
              CdxUltra25TopCapGood (sep := sep) (G0.childA i'))) (GA l j) (hParEq l j hpar).1 i
      · change CdxUltra25TopCapGood (sep := sep) ((GA l j).childB i)
        exact (fun (G0 : SmoothModelGrope4D ((S1.T l).stage.toThickened.basisA j) 1)
          (h : G0 = G_par ⟨l, ⟨.inl j, hpar⟩⟩) (i' : Fin G0.stage.toThickened.genus) =>
            (by subst h; exact hGoodB ⟨l, ⟨.inl j, hpar⟩⟩ i' :
              CdxUltra25TopCapGood (sep := sep) (G0.childB i'))) (GA l j) (hParEq l j hpar).1 i
      · change CdxUltra25TopCapGood (sep := sep) ((GB l j).childA i)
        exact (fun (G0 : SmoothModelGrope4D ((S1.T l).stage.toThickened.basisB j) 1)
          (h : G0 = G_par ⟨l, ⟨.inr j, hpar⟩⟩) (i' : Fin G0.stage.toThickened.genus) =>
            (by subst h; exact hGoodA ⟨l, ⟨.inr j, hpar⟩⟩ i' :
              CdxUltra25TopCapGood (sep := sep) (G0.childA i'))) (GB l j) (hParEq l j hpar).2 i
      · change CdxUltra25TopCapGood (sep := sep) ((GB l j).childB i)
        exact (fun (G0 : SmoothModelGrope4D ((S1.T l).stage.toThickened.basisB j) 1)
          (h : G0 = G_par ⟨l, ⟨.inr j, hpar⟩⟩) (i' : Fin G0.stage.toThickened.genus) =>
            (by subst h; exact hGoodB ⟨l, ⟨.inr j, hpar⟩⟩ i' :
              CdxUltra25TopCapGood (sep := sep) (G0.childB i'))) (GB l j) (hParEq l j hpar).2 i
    · have hFram_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.framing ⊆ locBall l j := by
        cases branchIsB <;> cases capIsB
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i).trans
            (union_subset (hLocProps l j hpar).1 (hLocProps l j hpar).2.2.1)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i).trans
            (union_subset (hLocProps l j hpar).1 (hLocProps l j hpar).2.2.1)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i).trans
            (union_subset (hLocProps l j hpar).2.1 (hLocProps l j hpar).2.2.2.1)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i).trans
            (union_subset (hLocProps l j hpar).2.1 (hLocProps l j hpar).2.2.2.1)
      have hCore_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core ⊆ locBall l j :=
        ((extra05_topCap S2_r1 _).disc.range_core_subset).trans hFram_sub
      have hMB_disj (m : Qv.Q.S.κ) :
          Disjoint (Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core)
            (Set.range (sep.M_B1 m).disc.core) :=
        (hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m)
      have hNoHit (m : Qv.Q.S.κ) (u v : ClosedD2)
          (h : (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core u = (sep.M_B1 m).disc.core v) : False :=
        Set.disjoint_left.mp (hMB_disj m) ⟨u, rfl⟩ ⟨v, h.symm⟩
      exact ⟨(hasControlDiameter_mono_radius hLoop_le_r1Cap (hLocBall_diam l j hpar)).mono hFram_sub,
        fun m => (hLocBall_clear_Zextra l j hpar).mono
          ((Set.image_subset_range _ _).trans hCore_sub)
          ((hCapBdy_sub_outCaps m).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_NS m),
        fun m u v h => (hNoHit m u v h).elim,
        fun m u v h => (hNoHit m u v h).elim,
        fun m => ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
          (v0Stage4Obs Qv) ∅ (extra05_topCap S2_r1 _) (sep.M_B1 m) (hMB_disj m)).choose⟩⟩
  -- Closed `Z_fill_r2` via `extra05E_closed_Zfill_of_pairings`
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 =>
      Set.range (extra05_topCap S2_r1 t).disc.core := by
    let a₀ : attachingRegion := extra05E_baseAttPt
    let brCar (t : Extra05TopCapIdx S2_r1) : Set M :=
      match t with
      | ⟨l, j, false, _, _⟩ => (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier
      | ⟨l, j, true, _, _⟩ => (S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier
    have hBr_lf : LocallyFinite brCar := by
      refine extra05E_lf_of_finite_fiber_and_control (η := SwarmV5.swarmGuidePieceRadius η_fill) P.continuous_r P.proper_r
        (fun t : Extra05TopCapIdx S2_r1 => t.1) (fun l => ?_)
        (extra05E_stage1_thickening_lf S1) (fun t => ?_) (fun t => ?_)
      · let Fib := Σ (j : Fin (S1.T l).stage.toThickened.genus) (branchIsB : Bool) (_capIsB : Bool),
          Fin (if branchIsB then (S2_r1.GB l j).stage.toThickened.genus
               else (S2_r1.GA l j).stage.toThickened.genus)
        let f : Fib → Extra05TopCapIdx S2_r1 := fun q => ⟨l, q⟩
        have : Finite Fib := inferInstance
        refine (Set.finite_range f).subset ?_
        rintro ⟨l', q⟩ hl'
        change l' = l at hl'; subst hl'; exact ⟨q, rfl⟩
      · rcases t with ⟨l, j, false | true, _, _⟩
        · exact ⟨((S1.T l).stage.toThickened.basisA j).map a₀,
            Or.inl (((S2_r1.GA l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
        · exact ⟨((S1.T l).stage.toThickened.basisB j).map a₀,
            Or.inl (((S2_r1.GB l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
      · rcases t with ⟨l, j, false | true, _, _⟩
        · exact S2_r1.branchSmall l (.inl j)
        · exact S2_r1.branchSmall l (.inr j)
    refine hBr_lf.subset fun t => ?_
    rcases t with ⟨l, j, false | true, false | true, i⟩
    · exact ((S2_r1.GA l j).childA i).disc.range_core_subset.trans ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i)
    · exact ((S2_r1.GA l j).childB i).disc.range_core_subset.trans ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i)
    · exact ((S2_r1.GB l j).childA i).disc.range_core_subset.trans ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i)
    · exact ((S2_r1.GB l j).childB i).disc.range_core_subset.trans ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i)
  have hMB_core_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.core :=
    (extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset
  obtain ⟨Z_fill_r2, hZfill_cl, hZfill_disj, hTop_pair⟩ :=
    extra05E_closed_Zfill_of_pairings (extra05_topCap S2_r1) sep.M_B1 P.orient
      P.continuous_r P.proper_r (extra05_r1CapRadius η_fill)
      hTop_lf hMB_core_lf (fun t m => (hTop_all t).2.2.2.2.2 m)
  have hWhit_le_r1Cap : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t := fun t => by
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
    linarith [(extra05_r1CapRadius η_fill).pos t]
  have hRetBase_outCaps : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) outCaps.toF3S2.clean.carrierUnion :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_left.trans subset_union_left)
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  -- Per-(l, j) body properties + `Sub24V3BStageClearAt` (for BOTH `.parallelTorus` AND `.localFill`!)
  have hBody_props (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (∀ k, Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
            Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GA l j).bodyCarrier ∧
       HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GB l j).bodyCarrier) ∧
      (Sub24V3BStageClearAt (S2_r1.GA l j).stage R_out (v6StepDKbB Qv) ∧
       Sub24V3BStageClearAt (S2_r1.GB l j).stage R_out (v6StepDKbB Qv)) := by
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · change (∀ k, Disjoint (GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
            Disjoint (GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
        (∀ m, Disjoint ((GA l j).bodyCarrier ∪ (GB l j).bodyCarrier)
          ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
        (HasControlDiameter r (extra05E_r1BodyRadius η_fill) (GA l j).bodyCarrier ∧
         HasControlDiameter r (extra05E_r1BodyRadius η_fill) (GB l j).bodyCarrier) ∧
        (Sub24V3BStageClearAt (GA l j).stage R_out (v6StepDKbB Qv) ∧
         Sub24V3BStageClearAt (GB l j).stage R_out (v6StepDKbB Qv))
      rw [(hParEq l j hpar).1, (hParEq l j hpar).2]
      exact ⟨fun k => ⟨hExact ⟨l, ⟨.inl j, hpar⟩⟩ k, hExact ⟨l, ⟨.inr j, hpar⟩⟩ k⟩,
        fun m => Disjoint.union_left (hCresc ⟨l, ⟨.inl j, hpar⟩⟩ m) (hCresc ⟨l, ⟨.inr j, hpar⟩⟩ m),
        ⟨hBody_small ⟨l, ⟨.inl j, hpar⟩⟩, hBody_small ⟨l, ⟨.inr j, hpar⟩⟩⟩,
        ⟨hV3B ⟨l, ⟨.inl j, hpar⟩⟩, hV3B ⟨l, ⟨.inr j, hpar⟩⟩⟩⟩
    · have hLB_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) (locBall l j) :=
        hasControlDiameter_mono_radius hLoop_le_body (hLocBall_diam l j hpar)
      have hLB_bB : Disjoint (locBall l j) (v6StepDKbB Qv) :=
        (hLocBall_clear_Zextra l j hpar).mono_right (hKbB_sub_outCaps.trans (subset_union_left.trans subset_union_left))
      have hThA : (S2_r1.GA l j).stage.toThickened.thickening ⊆ locBall l j := by
        rw [← SwarmV5.swarmGuide_height1_bodyCarrier_eq]; exact (hLocProps l j hpar).1
      have hThB : (S2_r1.GB l j).stage.toThickened.thickening ⊆ locBall l j := by
        rw [← SwarmV5.swarmGuide_height1_bodyCarrier_eq]; exact (hLocProps l j hpar).2.1
      refine ⟨fun k => ⟨(hLocBall_clear_exact l j hpar k).mono_left (hLocProps l j hpar).1,
          (hLocBall_clear_exact l j hpar k).mono_left (hLocProps l j hpar).2.1⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono
          (union_subset (hLocProps l j hpar).1 (hLocProps l j hpar).2.1)
          ((Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans
            subset_union_right),
        ⟨hLB_diam.mono (hLocProps l j hpar).1, hLB_diam.mono (hLocProps l j hpar).2.1⟩,
        ⟨sub24_07B_v3bStageClear_of_openThick_disj (S2_r1.GA l j).stage hRout
            (hLB_bB.mono_left (sdiff_subset.trans hThA)),
         sub24_07B_v3bStageClear_of_openThick_disj (S2_r1.GB l j).stage hRout
            (hLB_bB.mono_left (sdiff_subset.trans hThB))⟩⟩
  refine ⟨S2_r1, ⟨{
    M_B := sep.M_B1
    validMB := extra05E_validCapBV2_mono hWhit_le_r1Cap sep.validMB1
    hTor_clear_exact := fun k l j => (sep.hM1_clear_stage1Tor k l j).mono_right subset_union_right
    hRetBase_clear_MB := fun k l => (sep.hM1_clear_retBase k l).mono_right subset_union_right
    hRetBase_clear_foreignNeckSlab := fun m l hml =>
      extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml
    hRetBase_clear_capBdy := fun m l =>
      extra05E_retBase_clear_capBdy_of_outCaps outCaps.toF3S2 hRetBase_outCaps m l
    hS2Body_clear_exact := fun k l j => (hBody_props l j).1 k
    hS2Body_clear_crescent := fun m l j => (hBody_props l j).2.1 m
    hMB_inner_clear_crescent := sep.hMB1_inner_clear_crescent
    hMB_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
    hTop_inner_clear_capBdy := fun t m => (hTop_all t).2.1 m
    hMB_finDP := sep.hMB1_finDP
    hMB_dp_inner := sep.hMB1_dp_inner
    hMB_finCross := sep.hMB1_finCross
    hMB_cross_inner := sep.hMB1_cross_inner
    hBody_small := fun l j => (hBody_props l j).2.2.1
    hTop_small := fun t => (hTop_all t).1
    hTop_clear_neckSlab := fun k t => (hTop_all t).2.2.1 k
    hTop_hit_inner := fun k t => (hTop_all t).2.2.2.1 k
    hTop_hit_transv := fun k t => (hTop_all t).2.2.2.2.1 k
    Z_fill_r2 := Z_fill_r2
    hZfill_closed := hZfill_cl
    hZfill_disj := hZfill_disj
    hTop_pair := fun k t => hTop_pair t k }⟩,
    fun l j => (hBody_props l j).2.2.2,
    fun k j h => hParEq k j h⟩

omit [SecondCountableTopology M] in
/-- Exact 4-field conversion from `Sub24V3BStageClearAt st R_out K_bB` (any `R_out ≤ 3/4`,
e.g. `1/2` or `3/4`) to compiled `CdxAstraV3B_01B4.CdxAstraV3BStagePaths st K_bB`. -/
lemma sub24_07C_to_cdxAstraV3BStagePaths
    {K' : Set M} {b : FramedDiskBoundary M K'} {st : SmoothModelSurfaceStage4D b}
    {R_out : ℝ} (hR : R_out ≤ 3 / 4) {K_bB : Set M}
    (h : Sub24V3BStageClearAt st R_out K_bB) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := h.hTor_clear
  hOuter_clear := fun u v hu_ge hu_lt => h.hOuter_clear u v (hR.trans hu_ge) hu_lt
  hFiber_iff := h.hFiber_iff
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨α, hα0, hα1, hαP⟩ := h.hPath_clear u₀ u₁ hu₀.1 hu₁.1 hu₀.2 hu₁.2 h0 h1
    exact ⟨α, hα0, hα1, fun s => ⟨⟨(hαP s).1, (hαP s).2.1⟩, (hαP s).2.2⟩⟩

#print axioms sub24_07C_to_cdxAstraV3BStagePaths
#print axioms sub24_07C_puncturedGrope1_of_outerAnnulus
#print axioms sub24_07C_embeddedGrope1_of_openClear
#print axioms sub24_07C_direct_v3b_stage2_and_witnessV2

end Poincare4DModern.Core
