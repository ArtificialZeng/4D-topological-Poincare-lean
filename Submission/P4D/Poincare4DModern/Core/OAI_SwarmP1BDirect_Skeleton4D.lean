import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIPreparedGeometricTowerAssemblyV3_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1B_Level4Separation4D
import Submission.P4D.OAI.DifferentialTopology.Handles.ExtendStage

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Direct Pillar 1B Phase-A Architecture & Compiled Skeleton (`OAI_SwarmP1BDirect_Skeleton4D`)

Proves the **frozen** intermediate proposition
`Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3` (and hence frozen
`Poincare4DModern.Core.hP1B_v3` via `hP1B_v3_of_preparedGeometricTowerAssembly`) from **4 exact,
mathematically true, non-vacuous, BKKPR-grounded intermediate propositions**
(`P1BDirectStep1` .. `P1BDirectStep4`):

1. **`P1BDirectStep1`** (*BKKPR Prop. 17.3 [Lemmas 17.4–17.5], Lemma 17.7, §15.2.4–15.2.5;
   Freedman–Quinn §2.3.1–2.3.2 & §2.10.2–2.10.3*):
   Controlled grope height raising `2 → 6` and 2-color Even/Odd `r`-shell sequential contraction
   `6 → 4` into pairwise-disjoint height-4 smooth model capped gropes `G4 k` inside
   pairwise-disjoint `δ_out`-controlled open rooms `U k ⊆ OG.obstacleWExtᶜ`, preserving Stage 1
   and `Q.dual k`, with mutually disjoint, generic, triple-free, balanced Stage-4 grope caps.
2. **`P1BDirectStep2`** (*BKKPR Ch. 13.2 smooth realization, Prop. 17.8(2), Remark 17.10*):
   Per-index realization of each isolated `G4 k` as a re-rooted 5-level OAI body chart `T5 k`
   (`[.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped]`), PLUS controlled `ε₁`-small,
   body-clear, obstacle-clear, framed, balanced Level-6 tower caps obtained quantitatively from
   **`OG.one_connected_compl_eta`** (the sole source of ambient `π₁`-nullity; ZERO reliance on
   `InessentialIn V V`) and tubed off all 5-level bodies via `Q.dual` (`H`, `D_merid`,
   `l4Seam_balanced_closedDual_sphere`). Intersections among Level-6 tower caps are permitted.
3. **`P1BDirectStep3`** (*BKKPR Prop. 18.1, Lemmas 18.2, 18.3, 18.4; Freedman–Quinn Prop. 3.6.1*):
   Controlled tower-cap separation via Stage-2 transverse gropes `F^1_+, E^2_-` and mutually
   disjoint parallel copies `Σ^+, Σ^-` (allowing Level-5 `(-)`-side grope caps to update inside
   `U k` while preserving Levels 1–4 and the fixed root collar), producing updated 5-level towers
   `T5' k` and mutually disjoint balanced Level-6 outlet disks `F6 k t` inside locally finite
   `ε_int`-controlled seam-relative allowed rooms `Ω k` with pairwise-disjoint compact pre-carriers.
4. **`P1BDirectStep4`** (*Per-index Level-6 resolution & smooth chart grafting; 6-level analogue
   of `swarm_exists_inward_fixedCollar_seamRelative`*):
   Purely local, per-index resolution of the separated Level-6 disks into smooth `.partiallyCapped`
   stages grafted onto `T5' k`, yielding a 6-level `[.uncapped, .uncapped, .uncapped, .uncapped,
   .partiallyCapped, .partiallyCapped]` inward tower chart + fixed product collar.

Additionally, this module **proves unconditionally** (zero `sorry`):
- **`p1bDirect_fourLevel_of_extended`**: reduces ANY extended-pattern inward tower chart
  (`.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped])`, in particular
  6-level `ps = [.uncapped, .uncapped]`) + fixed product collar directly to frozen 4-level
  `OAIInwardTowerChart M` (`Tower.cappingPattern`) + `OAIWhitneyFixedCollar` via vendored OAI's
  `Tower.Admissible.extend_over_pair` and normal-fiber collar thinning `oaiCollarNormalThin`.
- **`swarm_p1bDirect_prepared_of_skeleton`** and **`swarm_p1bDirect_hP1B_v3_of_skeleton`**.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Scale Ladder, Patterns, Bundled Frozen Input & Grope Leaf Caps -/

section ScaleAndInput

abbrev p1bEpsW (ε : ControlRadius) : ControlRadius := chainControlRadius ε 3 (by omega)
abbrev p1bEpsInt (ε : ControlRadius) : ControlRadius := chainControlRadius (p1bEpsW ε) 3 (by omega)
abbrev p1bEpsT (ε : ControlRadius) : ControlRadius := chainControlRadius (p1bEpsInt ε) 3 (by omega)
abbrev p1bEps1 (ε : ControlRadius) : ControlRadius := chainControlRadius (p1bEpsT ε) 3 (by omega)
abbrev p1bEtaFill (ε : ControlRadius) : ControlRadius := chainControlRadius (p1bEps1 ε) 4 (by omega)
abbrev p1bEta0 (ε : ControlRadius) : ControlRadius :=
  chainControlRadius (chainControlRadius (p1bEtaFill ε) 3 (by omega)) 5 (by omega)
abbrev p1bDeltaOut (ε : ControlRadius) : ControlRadius := chainControlRadius (p1bEta0 ε) 2 (by omega)

/-- 5-level OAI body pattern for a height-4 capped grope with mutually disjoint balanced caps. -/
abbrev p1bFiveLevelPattern : List StageType :=
  [.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped]

/-- 6-level OAI tower pattern (definitionally `.uncapped :: ((.uncapped :: [.uncapped, .uncapped]
++ [.partiallyCapped]) ++ [.partiallyCapped])`). -/
abbrev p1bSixLevelPattern : List StageType :=
  [.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped, .partiallyCapped]

/-- Exact lossless bundle of every input field of frozen `P1BPreparedGeometricTowerAssemblyV3`. -/
structure P1BDirectPreparedData
    (ε : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)) where
  N₀ : OG.κ → Set M
  hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW
  hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius (p1bDeltaOut ε)) (N₀ k)
  G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)
  hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k
  hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k)
  hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)
  hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (range (OG.outerCollar k₂).collarMap)
  hBody_pw : Pairwise (fun k₁ k₂ =>
    Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
  hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier
  hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (G_W k).stage1.toThickened.intSet
  Q : P1BGeometricHandoffV3 OG N₀ G_W
  H : OG.κ → C(ClosedD2 × ClosedD2, M)
  hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
    H k (boundaryS1ToD2 z, v) =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1))
  hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k)
  hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt
  hH_body : ∀ k (v : ClosedD2),
    range (fun u : ClosedD2 => H k (u, v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
      range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z, v))
  hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening
  hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening
  hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier
  hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap)
  W : OG.κ → Set Euc4
  inv : OG.κ → M → Euc4
  hW_open : ∀ k, IsOpen (W k)
  hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k
  hW_sub : ∀ k, W k ⊆ Q.collarDomain k
  hW_inj : ∀ k, InjOn (Q.collarExt k) (W k)
  hW_image : ∀ k, IsOpen (Q.collarExt k '' W k)
  hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k)
  hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z
  hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y
  hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1
  CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus), SmoothCap4D ((G_W k).stage1.toThickened.basisA j)
  CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus), SmoothCap4D ((G_W k).stage1.toThickened.basisB j)
  hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k
  hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k
  hCA_disj : ∀ k j, Disjoint ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W k).stage1.toThickened.thickening
  hCB_disj : ∀ k j, Disjoint ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W k).stage1.toThickened.thickening
  hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)
  hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)
  hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  hNlf : LocallyFinite N₀
  hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
    ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map)
  D_merid : OG.κ → ClosedD2 → C(ClosedD2, M)
  hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D_merid k v (boundaryS1ToD2 z) =
    (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1))
  hD_sub : ∀ k v, range (D_merid k v) ⊆ interior (N₀ k)
  hD_obs : ∀ k v, Disjoint (range (D_merid k v)) OG.obstacleWExt
  hD_proper : ∀ k v, Disjoint ((D_merid k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
    (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
  hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D_merid k v)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  hD_caps : ∀ k v l, Disjoint (range (D_merid k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier
  hD_col : ∀ k v, Disjoint (range (D_merid k v)) (range (OG.outerCollar k).collarMap)
  Cgen : ∀ k, V3PreparedTransverseCaps Q k
  Ncopy : OG.κ → Set M
  hNcopy_sub : ∀ k, Ncopy k ⊆ N₀ k
  hNcopy_foreign : ∀ k l, k ≠ l → Disjoint (Ncopy k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  hFactory : ∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (Ncopy k)

/-- Recursive index type for the top-stage caps of an arbitrary-height `SmoothModelGrope4D b h`. -/
def GropeLeafCapIndex {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} : ∀ {h : ℕ} {b : FramedDiskBoundary M K}, SmoothModelGrope4D b h → Type
  | 0, _, _ => Unit
  | _ + 1, _, G =>
    Σ j : Fin G.stage.toThickened.genus, GropeLeafCapIndex (G.childA j) ⊕ GropeLeafCapIndex (G.childB j)

/-- Framed attaching boundary of each top-stage cap of a `SmoothModelGrope4D b h`. -/
def gropeLeafBoundary {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} : ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      GropeLeafCapIndex G → FramedDiskBoundary M K
  | 0, b, _, _ => b
  | _ + 1, _, G, ⟨j, Sum.inl i⟩ => gropeLeafBoundary (G.childA j) i
  | _ + 1, _, G, ⟨j, Sum.inr i⟩ => gropeLeafBoundary (G.childB j) i

/-- Extract the top-stage `SmoothCap4D` at leaf index `i` of a `SmoothModelGrope4D b h`. -/
def gropeLeafCap {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} : ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) (i : GropeLeafCapIndex G),
      SmoothCap4D (gropeLeafBoundary G i)
  | 0, _, C, () => C
  | _ + 1, _, G, ⟨j, Sum.inl i⟩ => gropeLeafCap (G.childA j) i
  | _ + 1, _, G, ⟨j, Sum.inr i⟩ => gropeLeafCap (G.childB j) i

end ScaleAndInput

/-! ## Section 2 — Unconditional Extended-Pattern → 4-Level OAI Tower Reduction -/

section ExtendedToFourLevel

/-- Generalized `OAIInwardTowerChart` carrying an arbitrary stage-level pattern `pat`. -/
structure OAIInwardTowerChartWithLevels (M : Type) [TopologicalSpace M] (pat : List StageType) where
  V : Set M
  W : Set complexTwoSpace
  U : Set complexTwoSpace
  chart : V ≃ₜ W
  openV : IsOpen V
  openW : IsOpen W
  openU : IsOpen U
  U_sub : U ⊆ W
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels pat
  inward : InwardBoundary tower.attachingBoundary U
  interior_sub : tower.interiorSupport ⊆ U
  boundary_sub : MapsTo tower.attachingBoundary.chart attachingCircle W

def OAIInwardTowerChartWithLevels.lift {M : Type} [TopologicalSpace M] {pat : List StageType}
    (C : OAIInwardTowerChartWithLevels M pat) (z : C.W) : M := C.chart.symm z

def OAIInwardTowerChartWithLevels.inwardImage {M : Type} [TopologicalSpace M] {pat : List StageType}
    (C : OAIInwardTowerChartWithLevels M pat) : Set M := C.lift '' {z : C.W | z.1 ∈ C.U}

/-- Generalized `OAIWhitneyFixedCollar` matching `OAIInwardTowerChartWithLevels M pat`. -/
structure OAIWhitneyFixedCollarWithLevels {M : Type} [MetricSpace M] {K : Set M}
    {pat : List StageType} (b : FramedDiskBoundary M K) (A oldInner : Set M)
    (C : OAIInwardTowerChartWithLevels M pat) where
  innerBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D innerBoundary b
  collar_sub : range collar.collarMap ⊆ A
  clear : Disjoint (collar.collarMap '' outerCollarOuterHalf) C.inwardImage
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1 / 2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
    ∃ h : C.tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1) ∈ C.W,
      collar.collarMap p = C.lift ⟨_, h⟩
  old_inner_far : oldInner ⊆ collar.collarMap '' {p : outerCollarAnnulus |
    (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}

/-- Normal-fiber-only thinning on `outerCollarAnnulus`: fixes `p.1.1` everywhere, rescales normal
fibers by `ρ / R` on `{‖u‖ ≤ 1/2}`, and equals `id` on `{3/4 ≤ ‖u‖}`. -/
def oaiCollarNormalThin (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R)
    (p : outerCollarAnnulus) : outerCollarAnnulus :=
  have hv := oaiCollarNormal_bounds hρ hR hρR ‖(p.1.1 : Euc2)‖
  ⟨(p.1.1, ⟨oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hv.1]
    exact (mul_le_mul_of_nonneg_left (norm_le_one_of_closedD2 p.1.2) hv.1.le).trans
      (by simpa using hv.2)⟩), p.2⟩

private lemma oaiCollarNormalThin_embedding {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) :
    IsEmbedding (oaiCollarNormalThin ρ R hρ hR hρR) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  apply Topology.IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    have hu : Continuous (fun p : outerCollarAnnulus => (p.1.1 : Euc2)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hv : Continuous (fun p : outerCollarAnnulus => (p.1.2 : Euc2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact ((continuous_oaiCollarNormal ρ R).comp hu.norm).smul hv
  · intro p q heq
    have hu : p.1.1 = q.1.1 := by
      simpa [oaiCollarNormalThin] using congrArg (fun a : outerCollarAnnulus => a.1.1) heq
    apply Subtype.ext; apply Prod.ext hu; apply Subtype.ext
    have hv := congrArg (fun a : outerCollarAnnulus => a.1.2.1) heq
    change oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1 =
      oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖ • q.1.2.1 at hv
    rw [hu] at hv
    exact smul_right_injective _ (oaiCollarNormal_bounds hρ hR hρR _).1.ne' hv

private lemma oaiCollarNormalThin_image_interior {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) :
    oaiCollarNormalThin ρ R hρ hR hρR '' oaiCollarInterior =
      {q : outerCollarAnnulus |
        (1 / 4 : ℝ) < ‖(q.1.1 : Euc2)‖ ∧ ‖(q.1.1 : Euc2)‖ < 1 ∧
        ‖(q.1.2 : Euc2)‖ < oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖} := by
  ext q; constructor
  · rintro ⟨p, hp, rfl⟩
    have hn := (oaiCollarNormal_bounds hρ hR hρR ‖(p.1.1 : Euc2)‖).1
    refine ⟨hp.1, hp.2.1, ?_⟩
    change ‖oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1‖ < _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn]
    exact (mul_lt_mul_of_pos_left hp.2.2 hn).trans_eq (mul_one _)
  · intro hq
    have hq' : (1 / 4 : ℝ) < ‖(q.1.1 : Euc2)‖ ∧ ‖(q.1.1 : Euc2)‖ < 1 ∧
        ‖(q.1.2 : Euc2)‖ < oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖ := hq
    have hn := (oaiCollarNormal_bounds hρ hR hρR ‖(q.1.1 : Euc2)‖).1
    have hv : ‖(oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖)⁻¹ • q.1.2.1‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_lt_iff₀ hn, mul_one]
      exact hq'.2.2
    let p : outerCollarAnnulus :=
      ⟨(q.1.1, ⟨(oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖)⁻¹ • q.1.2.1, mem_closedBall_zero_iff.mpr hv.le⟩), q.2⟩
    refine ⟨p, ⟨hq'.1, hq'.2.1, hv⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext; · rfl
    · apply Subtype.ext
      change oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖ •
        ((oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖)⁻¹ • q.1.2.1) = q.1.2.1
      exact smul_inv_smul₀ hn.ne' _

private lemma oaiCollarNormalThin_image_interior_open {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) :
    IsOpen (oaiCollarNormalThin ρ R hρ hR hρR '' oaiCollarInterior) := by
  rw [oaiCollarNormalThin_image_interior hρ hR hρR]
  have hu : Continuous (fun q : outerCollarAnnulus => ‖(q.1.1 : Euc2)‖) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm
  have hv : Continuous (fun q : outerCollarAnnulus => ‖(q.1.2 : Euc2)‖) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm
  exact (isOpen_lt continuous_const hu).inter
    ((isOpen_lt hu continuous_const).inter (isOpen_lt hv ((continuous_oaiCollarNormal ρ R).comp hu)))

private lemma oaiCollarNormalThin_interior_subset {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) :
    oaiCollarNormalThin ρ R hρ hR hρR '' oaiCollarInterior ⊆ oaiCollarInterior := by
  rw [oaiCollarNormalThin_image_interior hρ hR hρR]
  intro q hq; exact ⟨hq.1, hq.2.1, hq.2.2.trans_le (oaiCollarNormal_bounds hρ hR hρR _).2⟩

private lemma oaiCollarNormalThin_fixed_far {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R)
    (p : outerCollarAnnulus) (hp : (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖) :
    oaiCollarNormalThin ρ R hρ hR hρR p = p := by
  apply Subtype.ext; apply Prod.ext; · rfl
  · apply Subtype.ext
    change oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1 = p.1.2.1
    rw [oaiCollarNormal_geThreeQuarter hp, one_smul]

/-- **Unconditional Extended-Pattern → 4-Level `Tower.cappingPattern` Reduction
(`p1bDirect_fourLevel_of_extended`)**:
Given ANY inward tower chart whose tower has levels
`.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped])` (in particular
6-level `ps = [.uncapped, .uncapped]`) and a fixed product collar, applies vendored OAI's
`Tower.Admissible.extend_over_pair` and `oaiCollarNormalThin` to produce a literal frozen 4-level
`OAIInwardTowerChart M` (`Tower.cappingPattern`) and `OAIWhitneyFixedCollar` on the same `V, W, U, A`. -/
theorem p1bDirect_fourLevel_of_extended
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {A oldInner : Set M} {ps : List StageType}
    (C_ext : OAIInwardTowerChartWithLevels M
      (.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped])))
    (F_ext : OAIWhitneyFixedCollarWithLevels b A oldInner C_ext) :
    ∃ C : OAIInwardTowerChart M,
      C.V = C_ext.V ∧ Nonempty (OAIWhitneyFixedCollar b A oldInner C) := by
  obtain ⟨Y, hY_adm, hY_int, hY_germ, hY_lev⟩ :=
    C_ext.admissible.extend_over_pair C_ext.openU C_ext.interior_sub C_ext.levels
      [.partiallyCapped, .partiallyCapped]
  have hY_inward : InwardBoundary Y.attachingBoundary C_ext.U := by
    intro z hz
    filter_upwards [hY_germ.filter_mono (nhds_le_nhdsSet hz), C_ext.inward z hz] with x hx hIn
    rwa [hx]
  have hY_bdy : MapsTo Y.attachingBoundary.chart attachingCircle C_ext.W := fun z hz => by
    rw [hY_germ.eqOn_attachingCircle hz]; exact C_ext.boundary_sub hz
  let C : OAIInwardTowerChart M :=
    { V := C_ext.V, W := C_ext.W, U := C_ext.U, chart := C_ext.chart,
      openV := C_ext.openV, openW := C_ext.openW, openU := C_ext.openU, U_sub := C_ext.U_sub,
      tower := Y, admissible := hY_adm, levels := hY_lev,
      inward := hY_inward, interior_sub := hY_int, boundary_sub := hY_bdy }
  obtain ⟨G_eq, hG_open, hAtt_sub, hG_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp hY_germ
  obtain ⟨δ, hδ_pos, hThick_sub⟩ :=
    isCompact_attachingCircle.exists_thickening_subset_open hG_open hAtt_sub
  let ρ₀ : ℝ := min F_ext.R (min (1 / 2 : ℝ) (min (1 - 2 * F_ext.t₀) (δ / 4)))
  have hρ₀_pos : 0 < ρ₀ :=
    lt_min F_ext.R_pos (lt_min (by norm_num) (lt_min (by linarith [F_ext.t₀_lt]) (by positivity)))
  have hρ₀_R : ρ₀ ≤ F_ext.R := min_le_left _ _
  have hρ₀_half : ρ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀_δ : ρ₀ ≤ δ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let H := oaiCollarNormalThin ρ₀ F_ext.R hρ₀_pos F_ext.R_pos hρ₀_R
  let c := F_ext.collar.collarMap ∘ H
  have hc_emb : IsEmbedding c :=
    F_ext.collar.isEmbedding.comp (oaiCollarNormalThin_embedding hρ₀_pos F_ext.R_pos hρ₀_R)
  have hc_sub : range c ⊆ A := (range_comp_subset_range H F_ext.collar.collarMap).trans F_ext.collar_sub
  have hc_open : IsOpen (c '' oaiCollarInterior) := by
    rw [image_comp]
    let S := H '' oaiCollarInterior
    have hS := oaiCollarNormalThin_image_interior_open hρ₀_pos F_ext.R_pos hρ₀_R
    have hSsub := oaiCollarNormalThin_interior_subset hρ₀_pos F_ext.R_pos hρ₀_R
    obtain ⟨O, hOo, hpre⟩ := F_ext.collar.isEmbedding.isInducing.isOpen_iff.mp hS
    have hpre' : F_ext.collar.collarMap ⁻¹' O = S := hpre
    have heq : F_ext.collar.collarMap '' S = O ∩ (F_ext.collar.collarMap '' oaiCollarInterior) := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨?_, ⟨p, hSsub hp, rfl⟩⟩
        have hh : p ∈ F_ext.collar.collarMap ⁻¹' O := hpre'.symm ▸ hp
        exact hh
      · rintro ⟨hy, ⟨p, hp, rfl⟩⟩
        have hh : p ∈ F_ext.collar.collarMap ⁻¹' O := hy
        exact ⟨p, hpre' ▸ hh, rfl⟩
    change IsOpen (F_ext.collar.collarMap '' S); rw [heq]
    exact hOo.inter F_ext.collar.isOpen_collarInt
  let bn : FramedDiskBoundary M K :=
    { map := c ∘ oaiSeamPoint, isEmbedding := hc_emb.comp oaiSeamPoint_embedding,
      disjoint_obstacle := F_ext.collar.disjoint_K.mono_left
        (by intro x hx; rcases hx with ⟨p, rfl⟩; exact ⟨H (oaiSeamPoint p), rfl⟩) }
  let cn : OuterWhitneyCollar4D bn b :=
    { hK_sub := Subset.rfl, collarMap := c, isEmbedding := hc_emb, isOpen_collarInt := hc_open,
      seam_eq := fun _ => rfl,
      outer_eq := fun p => by
        have hp : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        let q : outerCollarAnnulus := ⟨p.1, by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [hp]; norm_num⟩
        change F_ext.collar.collarMap (H q) = b.map p
        dsimp only [H]
        rw [oaiCollarNormalThin_fixed_far hρ₀_pos F_ext.R_pos hρ₀_R q
          (by change (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [hp]; norm_num)]
        exact F_ext.collar.outer_eq p
      disjoint_K := F_ext.collar.disjoint_K.mono_left (range_comp_subset_range _ _) }
  have hClear : Disjoint (cn.collarMap '' outerCollarOuterHalf) C.inwardImage :=
    F_ext.clear.mono_left (by rintro _ ⟨p, hp, rfl⟩; exact ⟨H p, hp, rfl⟩)
  let t₀' : ℝ := max F_ext.t₀ ((1 - ρ₀) / 2)
  refine ⟨C, rfl, ⟨{
    innerBoundary := bn, collar := cn, collar_sub := hc_sub, clear := hClear,
    R := ρ₀, R_pos := hρ₀_pos, t₀ := t₀', t₀_lt := max_lt F_ext.t₀_lt (by linarith),
    product_eq := fun p hlo hhi => by
      obtain ⟨hW, hEq⟩ := F_ext.product_eq (H p) ((le_max_left _ _).trans hlo) hhi
      have hnorm_v : F_ext.R • oaiEuc2Iso (H p).1.2.1 = ρ₀ • oaiEuc2Iso p.1.2.1 := by
        change F_ext.R • oaiEuc2Iso (oaiCollarNormal ρ₀ F_ext.R ‖(p.1.1 : Euc2)‖ • p.1.2.1) = _
        rw [oaiCollarNormal_leHalf hhi, map_smul, smul_smul, mul_div_cancel₀ _ F_ext.R_pos.ne']
      let z_pt : complexTwoSpace := ((2 : ℝ) • oaiEuc2Iso p.1.1.1, ρ₀ • oaiEuc2Iso p.1.2.1)
      have hz_pair : ((2 : ℝ) • oaiEuc2Iso (H p).1.1.1, F_ext.R • oaiEuc2Iso (H p).1.2.1) = z_pt :=
        Prod.ext rfl hnorm_v
      have hz1_norm : ‖z_pt.1‖ = 2 * ‖(p.1.1 : Euc2)‖ := by
        change ‖(2 : ℝ) • oaiEuc2Iso p.1.1.1‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), LinearIsometryEquiv.norm_map]
      have hz1_lo : 1 - ρ₀ ≤ ‖z_pt.1‖ := by have := (le_max_right F_ext.t₀ ((1 - ρ₀) / 2)).trans hlo; linarith
      have hz1_hi : ‖z_pt.1‖ ≤ 1 := by linarith
      have hz1_pos : 0 < ‖z_pt.1‖ := by linarith
      have hz2_norm : ‖z_pt.2‖ ≤ ρ₀ := by
        change ‖ρ₀ • oaiEuc2Iso p.1.2.1‖ ≤ ρ₀
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, LinearIsometryEquiv.norm_map]
        exact (mul_le_mul_of_nonneg_left (norm_le_one_of_closedD2 p.1.2) hρ₀_pos.le).trans_eq (mul_one _)
      let q_att : complexTwoSpace := (‖z_pt.1‖⁻¹ • z_pt.1, 0)
      have hq_mem : q_att ∈ attachingCircle := by
        rw [attachingCircle_iff]
        refine ⟨?_, rfl⟩
        change ‖‖z_pt.1‖⁻¹ • z_pt.1‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz1_pos), inv_mul_cancel₀ hz1_pos.ne']
      have hdist_fst : dist z_pt.1 q_att.1 ≤ ρ₀ := by
        rw [dist_eq_norm]; change ‖z_pt.1 - ‖z_pt.1‖⁻¹ • z_pt.1‖ ≤ ρ₀
        rw [show z_pt.1 - ‖z_pt.1‖⁻¹ • z_pt.1 = (1 - ‖z_pt.1‖⁻¹) • z_pt.1 by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by have := (one_le_inv₀ hz1_pos).mpr hz1_hi; linarith)]
        have hcalc : -(1 - ‖z_pt.1‖⁻¹) * ‖z_pt.1‖ = 1 - ‖z_pt.1‖ := by
          have hne := hz1_pos.ne'; field_simp [hne]; ring
        linarith
      have hdist_lt : dist z_pt q_att < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by linarith, ?_⟩
        change dist z_pt.2 0 < δ; rw [dist_zero_right]; linarith
      have hz_eq : Y.attachingBoundary.chart z_pt = C_ext.tower.attachingBoundary.chart z_pt :=
        hG_eq (hThick_sub (Metric.mem_thickening_iff.mpr ⟨q_att, hq_mem, hdist_lt⟩))
      have hW_Y : Y.attachingBoundary.chart z_pt ∈ C.W := by rw [hz_eq, ← hz_pair]; exact hW
      refine ⟨hW_Y, ?_⟩
      change F_ext.collar.collarMap (H p) = C.lift ⟨Y.attachingBoundary.chart z_pt, hW_Y⟩
      rw [hEq]; apply congrArg C.lift; apply Subtype.ext
      exact (hz_eq.trans (congrArg C_ext.tower.attachingBoundary.chart hz_pair.symm)).symm
    old_inner_far := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := F_ext.old_inner_far hy
      refine ⟨p, hp, ?_⟩
      change F_ext.collar.collarMap (H p) = F_ext.collar.collarMap p
      dsimp only [H]; rw [oaiCollarNormalThin_fixed_far hρ₀_pos F_ext.R_pos hρ₀_R p hp.1]
  }⟩⟩

end ExtendedToFourLevel

/-! ## Section 3 — The 4 Exact BKKPR-Grounded Intermediate Propositions (`P1BDirectStep1..4`) -/

section IntermediateSteps

section DataTypes
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-! ### Step 1 Data: Pairwise-Disjoint Height-4 Capped Gropes (`P1BDirectHeight4GropeFamily`)
**BKKPR / FQ Citations**: BKKPR Prop. 17.3 (p. 260), Lemma 17.4 (p. 260), Lemma 17.5 (p. 261),
§15.2.4–15.2.5 (pp. 240–242), Lemma 17.7 (p. 263); FQ §2.3.1–2.3.2 (pp. 42–43) & §2.10 (pp. 53–55). -/
structure P1BDirectHeight4GropeFamily (D : P1BDirectPreparedData ε P OG) where
  G4 : ∀ k : OG.κ, SmoothModelGrope4D (OG.b_W k) 4
  stage1_eq : ∀ k, (G4 k).stage = (D.G_W k).stage1
  U : OG.κ → Set M
  U_open : ∀ k, IsOpen (U k)
  U_pw : Pairwise (fun k l => Disjoint (U k) (U l))
  U_sub_ext : ∀ k, U k ⊆ OG.obstacleWExtᶜ
  U_small : ∀ k, HasControlDiameter r (p1bDeltaOut ε) (U k)
  U_lf : LocallyFinite (fun k => U k ∪ range (OG.outerCollar k).collarMap)
  carrier_sdiff_sub : ∀ k, SmoothModelGrope4D.carrier (h := 4) (G4 k) \ range (OG.b_W k).map ⊆ U k
  dual_outside_patch_clear : ∀ k,
    Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      (SmoothModelGrope4D.carrier (h := 4) (G4 k))
  dual_higher_clear : ∀ k j,
    Disjoint (range (D.Q.dual k).framing)
      (SmoothModelGrope4D.carrier (h := 3) ((G4 k).childA j) ∪
       SmoothModelGrope4D.carrier (h := 3) ((G4 k).childB j))
  dual_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (range (D.Q.dual k).framing) (SmoothModelGrope4D.carrier (h := 4) (G4 l))
  cap_pw : Pairwise (fun a b : Σ k : OG.κ, GropeLeafCapIndex (G4 k) =>
    Disjoint (range (gropeLeafCap (G4 a.1) a.2).disc.framing)
      (range (gropeLeafCap (G4 b.1) b.2).disc.framing))
  cap_open_body : ∀ k (i : GropeLeafCapIndex (G4 k)) l,
    Disjoint ((gropeLeafCap (G4 k) i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (SmoothModelGrope4D.bodyCarrier (h := 4) (G4 l))
  cap_self_transverse : ∀ k (i : GropeLeafCapIndex (G4 k)),
    ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      IsManifoldTransverseAt 4
        (discCoreMap4D (gropeLeafCap (G4 k) i).disc)
        (discCoreMap4D (gropeLeafCap (G4 k) i).disc) u v
  cap_self_finite : ∀ k (i : GropeLeafCapIndex (G4 k)),
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (gropeLeafCap (G4 k) i).disc.core p.1 = (gropeLeafCap (G4 k) i).disc.core p.2}.Finite
  cap_no_triple : ∀ k (i : GropeLeafCapIndex (G4 k)),
    ∀ u v w : ClosedD2,
      (gropeLeafCap (G4 k) i).disc.core u = (gropeLeafCap (G4 k) i).disc.core v →
      (gropeLeafCap (G4 k) i).disc.core u = (gropeLeafCap (G4 k) i).disc.core w →
      u = v ∨ u = w ∨ v = w
  cap_balanced : ∀ k (i : GropeLeafCapIndex (G4 k)),
    discSelfInterSignSum P.orient (gropeLeafCap (G4 k) i).disc = 0

/-! ### Step 2 Data: Re-Rooted 5-Level OAI Body & Controlled 1-Storey Tower Caps
**BKKPR Citations**: Ch. 13.2 smooth realization (`StandardBodyTower4D` `d = 4` +
`RerootedActualChart4D`), Prop. 17.8(2) (p. 264), Remark 17.10 (pp. 265–267).
**Controlled Nullhomotopy Source**: **`OG.one_connected_compl_eta`** ONLY (zero `InessentialIn V V`). -/
structure P1BDirectRerootedFiveLevel (D : P1BDirectPreparedData ε P OG)
    (U : OG.κ → Set M) (k : OG.κ) where
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels p1bFiveLevelPattern
  W : Set complexTwoSpace
  Φ : complexTwoSpace → M
  chart : (Φ '' W) ≃ₜ W
  openW : IsOpen W
  openV : IsOpen (Φ '' W)
  chart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  regular : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  injective : InjOn Φ W
  L : Set complexTwoSpace
  compactL : IsCompact L
  base_sub : tower.support ∪ L ⊆ W
  image_sub : Φ '' W ⊆ U k
  innerBoundary : FramedDiskBoundary M OG.obstacleW
  collar : OuterWhitneyCollar4D innerBoundary (OG.b_W k)
  collar_sub_stage1 : range collar.collarMap ⊆ (D.G_W k).stage1.toThickened.thickening
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1 / 2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
    let z := tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)
    z ∈ L ∧ Φ z = collar.collarMap p
  old_inner_far : (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
    collar.collarMap '' {p : outerCollarAnnulus |
      (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  base_clear : Disjoint (Φ '' tower.interiorSupport) (collar.collarMap '' outerCollarClosedHalf)
  D_o : tower.Terminal → ambientSelfMap
  U_mod : tower.Terminal → Set complexTwoSpace
  D_diffeo : ∀ t, DiffeoOn (D_o t) (zeroSlice closedUnitDisk)
  D_germ : ∀ t, SameBoundaryGerm (D_o t) (tower.terminalBoundary t).chart
  model_open : ∀ t, IsOpen (U_mod t)
  model_disk : ∀ t, D_o t '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod t
  model_avoid : ∀ t, Disjoint (U_mod t) (tower.support ∪ L)
  model_pair : Pairwise (fun t s => Disjoint (U_mod t) (U_mod s))

def P1BDirectRerootedFiveLevel.baseCarrier {D : P1BDirectPreparedData ε P OG}
    {U : OG.κ → Set M} {k : OG.κ} (T5 : P1BDirectRerootedFiveLevel D U k) : Set M :=
  T5.Φ '' (T5.tower.support ∪ T5.L) ∪ range T5.collar.collarMap

lemma P1BDirectRerootedFiveLevel.isCompact_baseCarrier {D : P1BDirectPreparedData ε P OG}
    {U : OG.κ → Set M} {k : OG.κ} (T5 : P1BDirectRerootedFiveLevel D U k) :
    IsCompact T5.baseCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  exact ((T5.tower.compact_support.union T5.compactL).image_of_continuousOn
    (T5.smooth.continuousOn.mono T5.base_sub)).union (isCompact_range T5.collar.isEmbedding.continuous)

/-- Controlled 1-storey capped tower: pairwise-disjoint 5-level body charts `T5 k` plus
body-clear, obstacle-clear, framed, balanced, `ε₁`-controlled Level-6 tower caps `cap6 k t`
(mutual intersections among `cap6` are explicitly permitted). -/
structure P1BDirectOneStoreyCappedTower (D : P1BDirectPreparedData ε P OG)
    (H4 : P1BDirectHeight4GropeFamily D) where
  T5 : ∀ k, P1BDirectRerootedFiveLevel D H4.U k
  cap6 : ∀ k (t : (T5 k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T5 k).tower.terminalBoundary t) (T5 k).Φ ((T5 k).D_o t) ((T5 k).U_mod t)
  cap6_open_disj_base : ∀ k (t : (T5 k).tower.Terminal) l,
    Disjoint ((cap6 k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (T5 l).baseCarrier
  cap6_foreign_base : ∀ k (t : (T5 k).tower.Terminal) l, k ≠ l →
    Disjoint (range (cap6 k t).disc.disc.framing) (T5 l).baseCarrier
  cap6_disj_obs : ∀ k (t : (T5 k).tower.Terminal),
    Disjoint (range (cap6 k t).disc.disc.framing) OG.obstacleWExt
  cap6_small : ∀ k (t : (T5 k).tower.Terminal),
    HasControlDiameter r (p1bEps1 ε) (range (cap6 k t).disc.disc.framing)

/-! ### Step 3 Data: Globally Separated 6-Level Pre-Carriers (`P1BDirectSeparatedSixLevelPreData`)
**BKKPR / FQ Citations**: BKKPR Prop. 18.1 (pp. 273–274, 278–280), Lemma 18.2 (p. 274),
Lemma 18.3 (pp. 274–275), Lemma 18.4 (pp. 275–278); Freedman–Quinn Prop. 3.6.1 (pp. 65–67).
Allows `T5'` to update Level-5 `(-)`-side grope caps inside `H4.U k` (preserving Levels 1–4 and
the fixed collar), avoiding any fixed-Level-5 over-constraint. -/
structure P1BDirectSeparatedSixLevelPreData (D : P1BDirectPreparedData ε P OG)
    (H4 : P1BDirectHeight4GropeFamily D) where
  T5' : ∀ k, P1BDirectRerootedFiveLevel D H4.U k
  F6 : ∀ k (t : (T5' k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T5' k).tower.terminalBoundary t) (T5' k).Φ ((T5' k).D_o t) ((T5' k).U_mod t)
  Ω : OG.κ → Set M
  openΩ : ∀ k, IsOpen (Ω k)
  chart_sub_Ω : ∀ k, (T5' k).Φ '' ((T5' k).tower.support ∪ (T5' k).L) ⊆ Ω k
  core_sub_Ω : ∀ k (t : (T5' k).tower.Terminal), range (F6 k t).disc.disc.core ⊆ Ω k
  Ω_allowed : ∀ k, Ω k ∪ range (T5' k).collar.collarMap ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ
  Ω_small : ∀ k, HasControlDiameter r (p1bEpsInt ε) (Ω k ∪ range (T5' k).collar.collarMap)
  Ω_lf : LocallyFinite (fun k => Ω k ∪ range (T5' k).collar.collarMap)
  V_t : ∀ k, (T5' k).tower.Terminal → Set M
  V_open : ∀ k t, IsOpen (V_t k t)
  V_avoid_base : ∀ k t, Disjoint (V_t k t) ((T5' k).Φ '' ((T5' k).tower.support ∪ (T5' k).L))
  V_pair : ∀ k, Pairwise (fun t s => Disjoint (V_t k t) (V_t k s))
  V_collar : ∀ k t, Disjoint (V_t k t) ((T5' k).collar.collarMap '' outerCollarClosedHalf)
  V_obs : ∀ k t, Disjoint (V_t k t) OG.obstacleWExt
  disk_interior : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F6 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t k t
  preCarrier_pw : Pairwise (fun k l =>
    Disjoint
      ((T5' k).baseCarrier ∪ ⋃ t : (T5' k).tower.Terminal, range (F6 k t).disc.disc.core)
      ((T5' l).baseCarrier ∪ ⋃ t : (T5' l).tower.Terminal, range (F6 l t).disc.disc.core))

def P1BDirectSeparatedSixLevelPreData.preCarrier {D : P1BDirectPreparedData ε P OG}
    {H4 : P1BDirectHeight4GropeFamily D} (S : P1BDirectSeparatedSixLevelPreData D H4)
    (k : OG.κ) : Set M :=
  (S.T5' k).baseCarrier ∪ ⋃ t : (S.T5' k).tower.Terminal, range (S.F6 k t).disc.disc.core

lemma P1BDirectSeparatedSixLevelPreData.isCompact_preCarrier {D : P1BDirectPreparedData ε P OG}
    {H4 : P1BDirectHeight4GropeFamily D} (S : P1BDirectSeparatedSixLevelPreData D H4)
    (k : OG.κ) : IsCompact (S.preCarrier k) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : Finite (S.T5' k).tower.Terminal := inferInstance
  exact (S.T5' k).isCompact_baseCarrier.union
    (isCompact_iUnion fun t => isCompact_range (S.F6 k t).disc.disc.core.continuous)

end DataTypes

/-! ### Step 4 Data: Local 5-Level + Level-6 Disk Packet (`P1BDirectFiveLevelLocalPrep`) -/
structure P1BDirectFiveLevelLocalPrep
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (b : FramedDiskBoundary M K) (oldInner Obs : Set M) where
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels p1bFiveLevelPattern
  W₀ : Set complexTwoSpace
  Φ : complexTwoSpace → M
  openW : IsOpen W₀
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W₀
  regular : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  inj : InjOn Φ W₀
  L : Set complexTwoSpace
  compactL : IsCompact L
  base_sub : tower.support ∪ L ⊆ W₀
  innerBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D innerBoundary b
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1 / 2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
    let z := tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)
    z ∈ L ∧ Φ z = collar.collarMap p
  old_inner_far : oldInner ⊆ collar.collarMap '' {p : outerCollarAnnulus |
    (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  base_clear : Disjoint (Φ '' tower.interiorSupport) (collar.collarMap '' outerCollarClosedHalf)
  D_o : tower.Terminal → ambientSelfMap
  U_mod : tower.Terminal → Set complexTwoSpace
  V_t : tower.Terminal → Set M
  model_open : ∀ t, IsOpen (U_mod t)
  model_avoid : ∀ t, Disjoint (U_mod t) (tower.support ∪ L)
  model_pair : Pairwise (fun t s => Disjoint (U_mod t) (U_mod s))
  room_open : ∀ t, IsOpen (V_t t)
  room_avoid : ∀ t, Disjoint (V_t t) (Φ '' (tower.support ∪ L))
  room_pair : Pairwise (fun t s => Disjoint (V_t t) (V_t s))
  room_collar : ∀ t, Disjoint (V_t t) (collar.collarMap '' outerCollarClosedHalf)
  room_obstacle : ∀ t, Disjoint (V_t t) Obs
  F : ∀ t, SwarmLevel4OutletDisk orient Obs (tower.terminalBoundary t) Φ (D_o t) (U_mod t)
  disk_interior : ∀ t (u : Euc2), ‖u‖ < 1 → (F t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t

/-- **Intermediate Proposition 1 (`P1BDirectStep1`)**: Controlled grope height raising `2 → 6`
and 2-color Even/Odd sequential contraction `6 → 4` into pairwise-disjoint `δ_out`-controlled
height-4 smooth model capped gropes with mutually disjoint balanced Stage-4 caps
(BKKPR Prop. 17.3, Lemmas 17.4–17.5, Lemma 17.7; FQ §2.3 & §2.10). -/
def P1BDirectStep1 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG),
    Nonempty (P1BDirectHeight4GropeFamily D)

/-- **Intermediate Proposition 2 (`P1BDirectStep2`)**: Per-index 5-level OAI body realization and
controlled `ε₁`-small body-clear 1-storey tower caps via `OG.one_connected_compl_eta` and
`Q.dual` (BKKPR Ch. 13.2, Prop. 17.8(2), Remark 17.10). -/
def P1BDirectStep2 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H4 : P1BDirectHeight4GropeFamily D),
    Nonempty (P1BDirectOneStoreyCappedTower D H4)

/-- **Intermediate Proposition 3 (`P1BDirectStep3`)**: Controlled tower-cap separation via
Stage-2 transverse gropes and mutually disjoint parallel copies into updated 5-level towers
plus globally pairwise-disjoint balanced Level-6 disks inside locally finite `ε_int`-controlled
seam-relative rooms (BKKPR Prop. 18.1, Lemmas 18.2–18.4; FQ Prop. 3.6.1). -/
def P1BDirectStep3 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H4 : P1BDirectHeight4GropeFamily D)
    (_C1 : P1BDirectOneStoreyCappedTower D H4),
    Nonempty (P1BDirectSeparatedSixLevelPreData D H4)

/-- **Intermediate Proposition 4 (`P1BDirectStep4`)**: Purely local per-index Level-6 resolution
and smooth chart grafting into a 6-level `OAIInwardTowerChartWithLevels M p1bSixLevelPattern`
and fixed product collar (6-level analogue of `swarm_exists_inward_fixedCollar_seamRelative`). -/
def P1BDirectStep4 : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K Obs : Set M} {orient : SmoothOrientation4D M} {b : FramedDiskBoundary M K} {oldInner : Set M}
    (T5 : P1BDirectFiveLevelLocalPrep orient b oldInner Obs)
    {U_room : Set M} (_hU : IsOpen U_room)
    (_hChart : T5.Φ '' (T5.tower.support ∪ T5.L) ⊆ U_room)
    (_hCore : ∀ t, range (T5.F t).disc.disc.core ⊆ U_room),
    ∃ C6 : OAIInwardTowerChartWithLevels M p1bSixLevelPattern,
      C6.V ⊆ U_room ∧
      Nonempty (OAIWhitneyFixedCollarWithLevels b (U_room ∪ range T5.collar.collarMap) oldInner C6)

end IntermediateSteps

/-! ## Section 4 — Global Seam-Relative Assembly & Frozen Target Reductions -/

section MasterAssembly

section PerFamily
variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H4 : P1BDirectHeight4GropeFamily D}

def P1BDirectSeparatedSixLevelPreData.toLocalPrep
    (S : P1BDirectSeparatedSixLevelPreData D H4) (k : OG.κ) :
    P1BDirectFiveLevelLocalPrep P.orient (OG.b_W k)
      ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleWExt where
  tower := (S.T5' k).tower; admissible := (S.T5' k).admissible; levels := (S.T5' k).levels
  W₀ := (S.T5' k).W; Φ := (S.T5' k).Φ; openW := (S.T5' k).openW
  smooth := (S.T5' k).smooth; regular := (S.T5' k).regular; inj := (S.T5' k).injective
  L := (S.T5' k).L; compactL := (S.T5' k).compactL; base_sub := (S.T5' k).base_sub
  innerBoundary := (S.T5' k).innerBoundary; collar := (S.T5' k).collar
  R := (S.T5' k).R; R_pos := (S.T5' k).R_pos; t₀ := (S.T5' k).t₀; t₀_lt := (S.T5' k).t₀_lt
  product_eq := (S.T5' k).product_eq; old_inner_far := (S.T5' k).old_inner_far
  base_clear := (S.T5' k).base_clear
  D_o := (S.T5' k).D_o; U_mod := (S.T5' k).U_mod; V_t := S.V_t k
  model_open := (S.T5' k).model_open; model_avoid := (S.T5' k).model_avoid
  model_pair := (S.T5' k).model_pair
  room_open := S.V_open k; room_avoid := S.V_avoid_base k; room_pair := S.V_pair k
  room_collar := S.V_collar k; room_obstacle := S.V_obs k
  F := S.F6 k; disk_interior := S.disk_interior k

/-- Global seam-relative open-room separation (`swarm_level4_separate_rooms`), per-index 6-level
chart realization (`P1BDirectStep4`), and unconditional 6-level → 4-level reduction
(`p1bDirect_fourLevel_of_extended`). -/
theorem p1bDirect_assembly_of_separatedSixLevel
    (S : P1BDirectSeparatedSixLevelPreData D H4) (h4 : P1BDirectStep4) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ D.N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r (p1bEpsInt ε) (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  have hSub (k : OG.κ) : S.preCarrier k ⊆ S.Ω k ∪ range (S.T5' k).collar.collarMap :=
    union_subset
      (union_subset ((S.chart_sub_Ω k).trans subset_union_left) subset_union_right)
      (iUnion_subset fun t => (S.core_sub_Ω k t).trans subset_union_left)
  obtain ⟨A_sep, hAo, hPA, _, hAp, _⟩ := swarm_level4_separate_rooms
    S.preCarrier (fun _ => univ) S.isCompact_preCarrier
    (S.Ω_lf.subset hSub) S.preCarrier_pw (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let U_room (k : OG.κ) : Set M := S.Ω k ∩ A_sep k
  have hUo (k : OG.κ) : IsOpen (U_room k) := (S.openΩ k).inter (hAo k)
  have hChart (k : OG.κ) :
      (S.toLocalPrep k).Φ '' ((S.toLocalPrep k).tower.support ∪ (S.toLocalPrep k).L) ⊆ U_room k :=
    fun x hx => ⟨S.chart_sub_Ω k hx, hPA k (Or.inl (Or.inl hx))⟩
  have hCore (k : OG.κ) (t : (S.toLocalPrep k).tower.Terminal) :
      range ((S.toLocalPrep k).F t).disc.disc.core ⊆ U_room k :=
    fun x hx => ⟨S.core_sub_Ω k t hx, hPA k (Or.inr (mem_iUnion.mpr ⟨t, hx⟩))⟩
  choose C6 hC6_sub hF6 using fun k => h4 (S.toLocalPrep k) (hUo k) (hChart k) (hCore k)
  choose C hC_V hFixed using fun k =>
    p1bDirect_fourLevel_of_extended (ps := [.uncapped, .uncapped]) (C6 k) (Classical.choice (hF6 k))
  let A_out (k : OG.κ) : Set M := U_room k ∪ range (S.T5' k).collar.collarMap
  have hA_sep (k : OG.κ) : A_out k ⊆ A_sep k :=
    union_subset inter_subset_right (fun x hx => hPA k (Or.inl (Or.inr hx)))
  have hA_Ω (k : OG.κ) : A_out k ⊆ S.Ω k ∪ range (S.T5' k).collar.collarMap :=
    union_subset_union inter_subset_left Subset.rfl
  refine ⟨A_out,
    fun i j hij => (hAp hij).mono ((hA_sep i).trans subset_closure) ((hA_sep j).trans subset_closure),
    fun k => (hA_Ω k).trans (S.Ω_allowed k),
    fun k => (S.Ω_small k).mono (hA_Ω k),
    C, fun k => (hC_V k ▸ hC6_sub k).trans subset_union_left, hFixed⟩

end PerFamily

/-- **Top-Level Phase-A Skeleton Theorem (`swarm_p1bDirect_prepared_of_skeleton`)**:
Assembles `P1BDirectStep1` .. `P1BDirectStep4` and the unconditional 6-level → 4-level OAI
reduction into literal frozen `Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3`. -/
theorem swarm_p1bDirect_prepared_of_skeleton
    (h1 : P1BDirectStep1) (h2 : P1BDirectStep2) (h3 : P1BDirectStep3) (h4 : P1BDirectStep4) :
    Poincare4DModern.Core.P1BPreparedGeometricTowerAssemblyV3 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D_merid hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol Cgen
    Ncopy hNsub hNforeign hFactory
  let D : P1BDirectPreparedData ε P OG :=
    { N₀, hN₀_disj, hN₀_small, G_W, hGW_sub, hGW_int, hN₀_outer, hN₀_other, hBody_pw,
      hCapBody_cross, hInner_GW, Q,
      H, hH_bdy := hHbdy, hH_sub := hHsub, hH_obs := hHobs, hH_body := hHbody,
      hH_highA := hHA, hH_highB := hHB, hH_foreign := hHforeign, hH_caps := hHcaps, hH_col := hHcol,
      W, inv, hW_open := hWo, hW_contains := hWcontains, hW_sub := hWsub, hW_inj := hWinj,
      hW_image := hWimage, hInv_smooth := hinvcd, hInv_left := hinvl, hInv_right := hinvr,
      hInv_collar := hinvcol,
      CA, CB, hCA_sub := hCA, hCB_sub := hCB, hCA_disj := hCAd, hCB_disj := hCBd,
      hCA_int := hCAi, hCB_int := hCBi, hCA_cross := hCAx, hCB_cross := hCBx,
      hNlf := hlf, hRelative := hrel,
      D_merid, hD_bdy := hDbdy, hD_sub := hDsub, hD_obs := hDobs, hD_proper := hDproper,
      hD_foreign := hDforeign, hD_caps := hDcaps, hD_col := hDcol,
      Cgen, Ncopy, hNcopy_sub := hNsub, hNcopy_foreign := hNforeign, hFactory }
  obtain ⟨H4⟩ := h1 ε P OG D
  obtain ⟨C1⟩ := h2 ε P OG D H4
  obtain ⟨S6⟩ := h3 ε P OG D H4 C1
  exact p1bDirect_assembly_of_separatedSixLevel S6 h4

/-- **Literal Frozen `hP1B_v3` Reduction (`swarm_p1bDirect_hP1B_v3_of_skeleton`)**:
Feeds `swarm_p1bDirect_prepared_of_skeleton` directly into frozen
`hP1B_v3_of_preparedGeometricTowerAssembly`. -/
theorem swarm_p1bDirect_hP1B_v3_of_skeleton
    (h1 : P1BDirectStep1) (h2 : P1BDirectStep2) (h3 : P1BDirectStep3) (h4 : P1BDirectStep4) :
    Poincare4DModern.Core.hP1B_v3 :=
  hP1B_v3_of_preparedGeometricTowerAssembly (swarm_p1bDirect_prepared_of_skeleton h1 h2 h3 h4)

end MasterAssembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bDirect_fourLevel_of_extended
#print axioms Poincare4DModern.Core.p1bDirect_assembly_of_separatedSixLevel
#print axioms Poincare4DModern.Core.swarm_p1bDirect_prepared_of_skeleton
#print axioms Poincare4DModern.Core.swarm_p1bDirect_hP1B_v3_of_skeleton
