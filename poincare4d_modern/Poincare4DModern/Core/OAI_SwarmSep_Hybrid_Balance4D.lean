import Poincare4DModern.Core.OAI_SwarmSep_Hybrid_HandleCross4D
import Poincare4DModern.Core.OAI_SwarmSep_AltBdyTwist_SingleGrope4D
import Poincare4DModern.Core.OAI_SwarmSep_ThinBodySep4D
import Poincare4DModern.Core.OAI_SwarmSep_ExteriorStage24D

/-!
# Hybrid ThinBody + ExteriorCollar + ExteriorTorus + HandleCross Balancing (`OAI_SwarmSep_Hybrid_Balance4D`)

Combines the gated Body-Thinning suite (`OAI_SwarmSep_ThinBodyModel4D`, `ThinBodyHandoff4D`,
`ThinBodySep4D`), the exterior collar and linking-torus engines (`OAI_SwarmSep_ExteriorCollar4D`,
`OAI_SwarmSep_ExteriorTorus4D`, `OAI_SwarmSep_ExteriorStage24D`), our cross-balanced handle
contraction (`OAI_SwarmSep_Hybrid_CrossOffset4D`, `OAI_SwarmSep_Hybrid_HandleCross4D`), and the
single-grope alternating-boundary balancing engine built directly on top of it
(`OAI_SwarmSep_AltBdyTwist_SingleGrope4D`) to unconditionally resolve **Gap 3**
(`discSelfInterSignSum = 0` on every Stage-2 cap, with NO embeddedness or disjoint-dual hypothesis
and NEVER touching `Q.dual`) and **Gap 1's exterior-collar standardization** on **BOTH** the
original V3 handoff `(G_W, Q)` and the radially thinned handoff `(G_W_thin, Q_thin)`:

1. **`hybrid_v3_grope_replaceCaps_balanced`**: Unconditionally replaces the Stage-2 top caps of
   every grope `G_W k` in place with jointly transverse, jointly finite, jointly triple-free,
   **algebraically balanced (`discSelfInterSignSum = 0`)** smooth caps `D k i` inside
   `interior (N₀ k) ∩ OG.obstacleWExtᶜ`, keeping `stage1`, `stage2A`, `stage2B`, `bodyCarrier`,
   `height2CapBoundary`, and `Q.dual` **100% unchanged**, and packaging `Cgen_bal : ∀ k, V3PreparedTransverseCaps Q_bal k`.
2. **`hybrid_thinBody_origCaps_balanced_in_surgeryOpen`**: Runs `P1BGeometricHandoffV3.exists_thinBodyHandoff`
   on the balanced family `(G_W_bal, Q_bal, Cgen_bal)`, producing a radially thinned handoff
   `(G_W_thin, Q_thin)` in which EVERY **balanced** (`discSelfInterSignSum = 0`) original-boundary
   top cap — including its ENTIRE attaching region `{‖u‖ = 1, ‖v‖ ≤ 1}` — AND every root linking-annulus
   shell `(G_W k).stage1.torusMap j '' modelLinkAnnShell4D` sit **100% strictly inside
   `sepSurgeryOpen Q_thin k`** (avoiding `OG.obstacleWExt`, ALL thinned bodies, and ALL duals `Q_thin.dual l`).
3. **`hybrid_thinBody_standardizedExtCollar_in_surgeryOpen`**: Directly applies
   `exists_v3_standardized_extCollar_cap` to any body/dual/obstacle-clear cap on the **thinned**
   boundary `height2CapBoundary (G_W_thin k) i`, placing its entire standardized exterior collar
   `extBasisModel4D` (`{1 - δ/4 ≤ ‖p.1‖ < 1}`) strictly inside `sepSurgeryOpen Q_thin k` while
   preserving all double points, transverse signs, finiteness, triple-freeness, and `discSelfInterSignSum`.
4. **`hybrid_thinBody_allCaps_balanced_jointGeneric_ST`** &
   **`hybrid_thinBody_allCaps_balanced_stdExtCollar_ST`**: Unconditionally balances ALL Stage-2
   top caps directly on `G_W_thin`'s thinned boundaries `height2CapBoundary (G_W_thin k) i`
   (`∀ k i, discSelfInterSignSum P.orient (D_thin k i).disc = 0`), jointly transverse/finite/triple-free,
   body-clear for ALL `G_W_thin l`, dual-clear for ALL `Q_thin.dual l`, obstacle-clear, inside
   `interior (N₀ k)`, and equipped with standardized exterior collars strictly inside
   `sepSurgeryOpen Q_thin k`!
5. **`hybrid_v3_cap_balanced_avoid_ST`**: Obstacle-respecting (`Z_avoid`-avoiding) arbitrary-step
   `discSelfInterSignSum = 0` balancing (with NO disjoint-dual hypothesis!) inside `U_amb \ Z_avoid`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

section HybridBalance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

omit [SecondCountableTopology M] in
private lemma hybBal_dp_open {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    (D : SmoothCap4D b) {x y : ClosedD2} (hxy : x ≠ y) (hEq : D.disc.core x = D.disc.core y) :
    (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2 := by
  suffices hs : ∀ a c : ClosedD2, a ≠ c → D.disc.core a = D.disc.core c → (a : Euc2) ∈ OpenD2 from
    ⟨hs x y hxy hEq, hs y x hxy.symm hEq.symm⟩
  intro a c hac hEq'
  rw [OpenD2, mem_ball_zero_iff]
  by_contra h
  have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt h)
  exact hac (Subtype.ext (D.zeroSheetPush_boundary_unique ha c.2
    ((D.zeroSheetPush_eq_core a).trans (hEq'.trans (D.zeroSheetPush_eq_core c).symm))).symm)

/-- **Helper**: Replace the 4 Stage-2 cap families of a `SmoothModelHeight2Grope4D b` while keeping
`stage1`, `stage2A`, and `stage2B` (hence `bodyCarrier` and all `height2CapBoundary`) definitionally
identical! -/
abbrev SmoothModelHeight2Grope4D.withCaps {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    (G : SmoothModelHeight2Grope4D b)
    (D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
    (hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite) :
    SmoothModelHeight2Grope4D b where
  stage1 := G.stage1
  stage2A := G.stage2A
  stage2B := G.stage2B
  stage2A_inter_stage1 := G.stage2A_inter_stage1
  stage2B_inter_stage1 := G.stage2B_inter_stage1
  stage2_pw_disjoint := G.stage2_pw_disjoint
  capAA j l := (D ⟨Sum.inl j, Sum.inl l⟩).disc
  capAB j l := (D ⟨Sum.inl j, Sum.inr l⟩).disc
  capBA j l := (D ⟨Sum.inr j, Sum.inl l⟩).disc
  capBB j l := (D ⟨Sum.inr j, Sum.inr l⟩).disc
  cap_open_disjoint_body :=
    ⟨fun j l => hD_body ⟨Sum.inl j, Sum.inl l⟩,
     fun j l => hD_body ⟨Sum.inl j, Sum.inr l⟩,
     fun j l => hD_body ⟨Sum.inr j, Sum.inl l⟩,
     fun j l => hD_body ⟨Sum.inr j, Sum.inr l⟩⟩
  cap_bij_fderiv :=
    ⟨fun j l => (D ⟨Sum.inl j, Sum.inl l⟩).bij_fderiv,
     fun j l => (D ⟨Sum.inl j, Sum.inr l⟩).bij_fderiv,
     fun j l => (D ⟨Sum.inr j, Sum.inl l⟩).bij_fderiv,
     fun j l => (D ⟨Sum.inr j, Sum.inr l⟩).bij_fderiv⟩
  cap_dp_open :=
    ⟨fun j l _ _ hxy hEq => hybBal_dp_open (D ⟨Sum.inl j, Sum.inl l⟩) hxy hEq,
     fun j l _ _ hxy hEq => hybBal_dp_open (D ⟨Sum.inl j, Sum.inr l⟩) hxy hEq,
     fun j l _ _ hxy hEq => hybBal_dp_open (D ⟨Sum.inr j, Sum.inl l⟩) hxy hEq,
     fun j l _ _ hxy hEq => hybBal_dp_open (D ⟨Sum.inr j, Sum.inr l⟩) hxy hEq⟩
  cap_finite_dp :=
    ⟨fun j l => hD_fin ⟨Sum.inl j, Sum.inl l⟩,
     fun j l => hD_fin ⟨Sum.inl j, Sum.inr l⟩,
     fun j l => hD_fin ⟨Sum.inr j, Sum.inl l⟩,
     fun j l => hD_fin ⟨Sum.inr j, Sum.inr l⟩⟩

omit [SecondCountableTopology M] in
private lemma hybBal_withCaps_capsCarrier {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    (G : SmoothModelHeight2Grope4D b)
    (D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
    (hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite) :
    (G.withCaps D hD_body hD_fin).toEmbeddedCappedGrope4D.capsCarrier ⊆
      ⋃ i : Height2CapIndex G, range (D i).disc.framing := by
  rintro x (hA | hB)
  · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
    · rcases mem_iUnion.mp hAA with ⟨l, hl⟩
      exact mem_iUnion.mpr ⟨⟨Sum.inl j, Sum.inl l⟩, hl⟩
    · rcases mem_iUnion.mp hAB with ⟨l, hl⟩
      exact mem_iUnion.mpr ⟨⟨Sum.inl j, Sum.inr l⟩, hl⟩
  · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
    · rcases mem_iUnion.mp hBA with ⟨l, hl⟩
      exact mem_iUnion.mpr ⟨⟨Sum.inr j, Sum.inl l⟩, hl⟩
    · rcases mem_iUnion.mp hBB with ⟨l, hl⟩
      exact mem_iUnion.mpr ⟨⟨Sum.inr j, Sum.inr l⟩, hl⟩

omit [SecondCountableTopology M] in
private lemma hybBal_withCaps_carrier_sub {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    (G : SmoothModelHeight2Grope4D b)
    (D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
    (hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite) :
    (G.withCaps D hD_body hD_fin).toEmbeddedCappedGrope4D.carrier ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier ∪ ⋃ i : Height2CapIndex G, range (D i).disc.framing := by
  rintro x ((hs1 | hA) | hB)
  · exact Or.inl (Or.inl (Or.inl hs1))
  · rcases mem_iUnion.mp hA with ⟨j, (hb | hAA) | hAB⟩
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)))
    · rcases mem_iUnion.mp hAA with ⟨l, hl⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨Sum.inl j, Sum.inl l⟩, hl⟩)
    · rcases mem_iUnion.mp hAB with ⟨l, hl⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨Sum.inl j, Sum.inr l⟩, hl⟩)
  · rcases mem_iUnion.mp hB with ⟨j, (hb | hBA) | hBB⟩
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩))
    · rcases mem_iUnion.mp hBA with ⟨l, hl⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨Sum.inr j, Sum.inl l⟩, hl⟩)
    · rcases mem_iUnion.mp hBB with ⟨l, hl⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨Sum.inr j, Sum.inr l⟩, hl⟩)

private def hybBal_idxFromWithCaps {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    {G : SmoothModelHeight2Grope4D b}
    {D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i)}
    {hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier}
    {hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite}
    (i : Height2CapIndex (G.withCaps D hD_body hD_fin)) : Height2CapIndex G :=
  match i with
  | ⟨Sum.inl j, c⟩ => ⟨Sum.inl j, c⟩
  | ⟨Sum.inr j, c⟩ => ⟨Sum.inr j, c⟩

private def hybBal_idxToWithCaps {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    {G : SmoothModelHeight2Grope4D b}
    {D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i)}
    {hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier}
    {hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite}
    (i : Height2CapIndex G) : Height2CapIndex (G.withCaps D hD_body hD_fin) :=
  match i with
  | ⟨Sum.inl j, c⟩ => ⟨Sum.inl j, c⟩
  | ⟨Sum.inr j, c⟩ => ⟨Sum.inr j, c⟩

private def hybBal_capWithCaps {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    {G : SmoothModelHeight2Grope4D b}
    (D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
    (hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite)
    (i : Height2CapIndex (G.withCaps D hD_body hD_fin)) :
    SmoothCap4D (height2CapBoundary (G.withCaps D hD_body hD_fin) i) :=
  match i with
  | ⟨Sum.inl j, Sum.inl l⟩ => D ⟨Sum.inl j, Sum.inl l⟩
  | ⟨Sum.inl j, Sum.inr l⟩ => D ⟨Sum.inl j, Sum.inr l⟩
  | ⟨Sum.inr j, Sum.inl l⟩ => D ⟨Sum.inr j, Sum.inl l⟩
  | ⟨Sum.inr j, Sum.inr l⟩ => D ⟨Sum.inr j, Sum.inr l⟩

omit [SecondCountableTopology M] in
private lemma hybBal_idxFromWithCaps_inj {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    {G : SmoothModelHeight2Grope4D b}
    {D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i)}
    {hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier}
    {hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite}
    {i j : Height2CapIndex (G.withCaps D hD_body hD_fin)}
    (h : hybBal_idxFromWithCaps i = hybBal_idxFromWithCaps j) : i = j := by
  have hlr : ∀ x : Height2CapIndex (G.withCaps D hD_body hD_fin),
      hybBal_idxToWithCaps (hybBal_idxFromWithCaps x) = x := fun x => by
    rcases x with ⟨bx, cx⟩; cases bx <;> rfl
  rw [← hlr i, ← hlr j, h]

omit [SecondCountableTopology M] in
private lemma hybBal_capWithCaps_eq_disc {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    (G : SmoothModelHeight2Grope4D b)
    (D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
    (hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite)
    (i : Height2CapIndex (G.withCaps D hD_body hD_fin)) (p : StandardHandle) :
    (hybBal_capWithCaps D hD_body hD_fin i).disc.framing p =
      (height2CapDisc (G.withCaps D hD_body hD_fin) i).framing p := by
  rcases i with ⟨br, c⟩; cases br <;> cases c <;> rfl

omit [SecondCountableTopology M] in
private lemma hybBal_capWithCaps_framing {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    {G : SmoothModelHeight2Grope4D b}
    (D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
    (hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite)
    (i : Height2CapIndex (G.withCaps D hD_body hD_fin)) :
    (hybBal_capWithCaps D hD_body hD_fin i).disc.framing = (D (hybBal_idxFromWithCaps i)).disc.framing ∧
    (hybBal_capWithCaps D hD_body hD_fin i).disc.extMap = (D (hybBal_idxFromWithCaps i)).disc.extMap ∧
    (hybBal_capWithCaps D hD_body hD_fin i).disc.core = (D (hybBal_idxFromWithCaps i)).disc.core := by
  rcases i with ⟨br, c⟩; cases br <;> cases c <;> exact ⟨rfl, rfl, rfl⟩

omit [SecondCountableTopology M] in
private lemma hybBal_capWithCaps_to_range {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    {G : SmoothModelHeight2Grope4D b}
    (D : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
    (hD_body : ∀ i, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_fin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).disc.core p.1 = (D i).disc.core p.2}.Finite)
    (i : Height2CapIndex G) :
    range (D i).disc.framing =
      range (hybBal_capWithCaps D hD_body hD_fin (hybBal_idxToWithCaps i)).disc.framing := by
  rcases i with ⟨br, c⟩; cases br <;> cases c <;> rfl

/-- **Unconditional In-Place Balanced Cap Replacement Across All `k : OG.κ`
(`hybrid_v3_grope_replaceCaps_balanced`)**:
Given ANY V3 handoff `(G_W, Q)` under standard controls (NO embeddedness or disjoint-dual hypothesis!),
constructs `G_W_bal`, `Q_bal`, and `Cgen_bal : ∀ k, V3PreparedTransverseCaps Q_bal k` such that:
- `stage1`, `stage2A`, `stage2B`, `bodyCarrier`, and `Q.dual` are **definitionally identical**;
- every cap `(Cgen_bal k).cap i` is **algebraically balanced**
  (`discSelfInterSignSum P.orient ((Cgen_bal k).cap i).disc = 0`);
- within every grope `k`, the family is jointly transverse, jointly finite, and jointly triple-free;
- all standard V3 containment and clearance hypotheses (`hGW_sub`, `hGW_int`, `hBody_pw`,
  `hCapBody_cross`, `hInner_GW`) hold verbatim on `(G_W_bal, Q_bal)`. -/
theorem hybrid_v3_grope_replaceCaps_balanced
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ k₁ l, Disjoint (N₀ k₁) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ l, k₁ ≠ l → Disjoint (N₀ k₁) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hlf : LocallyFinite N₀) :
    ∃ (D : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
      (hD_body_self : ∀ k i, Disjoint ((D k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
      (hD_fin_self : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D k i).disc.core p.1 = (D k i).disc.core p.2}.Finite)
      (Q_bal : P1BGeometricHandoffV3 OG N₀ (fun k => (G_W k).withCaps (D k) (hD_body_self k) (hD_fin_self k)))
      (Cgen_bal : ∀ k, V3PreparedTransverseCaps Q_bal k),
      (∀ k, Q_bal.dual k = Q.dual k) ∧
      (∀ k (i : Height2CapIndex (G_W k)), ∃ j : Height2CapIndex ((G_W k).withCaps (D k) (hD_body_self k) (hD_fin_self k)),
        range (D k i).disc.framing = range ((Cgen_bal k).cap j).disc.framing) ∧
      (∀ k, ((G_W k).withCaps (D k) (hD_body_self k) (hD_fin_self k)).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, ((G_W k).withCaps (D k) (hD_body_self k) (hD_fin_self k)).toEmbeddedCappedGrope4D.carrier \
        range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      Pairwise (fun k₁ k₂ =>
        Disjoint ((G_W k₁).withCaps (D k₁) (hD_body_self k₁) (hD_fin_self k₁)).toEmbeddedCappedGrope4D.bodyCarrier
          ((G_W k₂).withCaps (D k₂) (hD_body_self k₂) (hD_fin_self k₂)).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint ((G_W k₁).withCaps (D k₁) (hD_body_self k₁) (hD_fin_self k₁)).toEmbeddedCappedGrope4D.capsCarrier
          ((G_W k₂).withCaps (D k₂) (hD_body_self k₂) (hD_fin_self k₂)).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        ((G_W k).withCaps (D k) (hD_body_self k) (hD_fin_self k)).stage1.toThickened.intSet) ∧
      (∀ k i, range (D k i).disc.framing ⊆ altBdySingleGropeRoom Q k) ∧
      (∀ k i l, Disjoint ((D k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k i l, Disjoint (range (D k i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ k i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D k i).disc.core x = (D k j).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (D k i).disc) (discCoreMap4D (D k j).disc) x.1 y.1 ≠ 0) ∧
      (∀ k i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (D k i).disc.core p.1 = (D k j).disc.core p.2}.Finite) ∧
      (∀ k i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
        (D k i).disc.core x = (D k j).disc.core y → (D k i).disc.core x ≠ (D k l).disc.core z) ∧
      (∀ k i, discSelfInterSignSum P.orient (D k i).disc = 0) := by
  classical
  have hEach : ∀ k : OG.κ,
      ∃ D : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ i, range (D i).disc.framing ⊆ altBdySingleGropeRoom Q k) ∧
        (∀ i, range (D i).disc.framing ⊆ N₀ k) ∧
        (∀ i, (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
        (∀ i, (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) ∧
        (∀ i l, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ i l, k ≠ l → Disjoint (range (D i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ i l, Disjoint (range (D i).disc.framing) (range (Q.dual l).framing)) ∧
        (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D i).disc.core x = (D j).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (D i).disc) (discCoreMap4D (D j).disc) x.1 y.1 ≠ 0) ∧
        (∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
          (D i).disc.core p.1 = (D j).disc.core p.2}.Finite) ∧
        (∀ i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
          (D i).disc.core x = (D j).disc.core y → (D i).disc.core x ≠ (D l).disc.core z) ∧
        (∀ i, discSelfInterSignSum P.orient (D i).disc = 0) := fun k => by
    let Cgen_k := Classical.choice (Q.exists_preparedTransverseCaps
      hN₀_disj hN₀_outer hN₀_other hGW_sub hGW_int hCapBody_cross hlf k)
    let Ctf_k := Classical.choice (Cgen_k.exists_preparedTripleFreeCaps)
    exact exists_v3_singleGrope_allCaps_balanced_4d Q hN₀_disj hN₀_outer hN₀_other
      hGW_sub hGW_int hBody_pw hlf k Cgen_k Ctf_k
  choose D hD_room hD_sub hD_openInt hD_openExt hD_body hD_for hD_dual hD_sign hD_fin hD_nt hD_bal using hEach
  have hD_body_self : ∀ k i, Disjoint ((D k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier := fun k i => hD_body k i k
  have hD_fin_self : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (D k i).disc.core p.1 = (D k i).disc.core p.2}.Finite := fun k i =>
    (hD_fin k i i).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩
  let G_bal : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k) :=
    fun k => (G_W k).withCaps (D k) (hD_body_self k) (hD_fin_self k)
  let Q_bal : P1BGeometricHandoffV3 OG N₀ G_bal :=
    { dual := Q.dual
      dual_regular := Q.dual_regular
      dual_sub := Q.dual_sub
      hitBase := Q.hitBase
      hitSphere := Q.hitSphere
      patchRadius := Q.patchRadius
      patchRadius_pos := Q.patchRadius_pos
      hit_room := Q.hit_room
      hit_avoids_punctures := Q.hit_avoids_punctures
      patch := Q.patch
      patch_embedding := Q.patch_embedding
      patch_center := Q.patch_center
      product_patch := Q.product_patch
      hit_eq := Q.hit_eq
      hit_unique := Q.hit_unique
      hit_preimage_unique := Q.hit_preimage_unique
      hit_transverse := Q.hit_transverse
      hit_sign := Q.hit_sign
      dual_outside_patch_clear := Q.dual_outside_patch_clear
      dual_higherA_clear := Q.dual_higherA_clear
      dual_higherB_clear := Q.dual_higherB_clear
      dual_foreign_body_clear := Q.dual_foreign_body_clear
      dual_caps_clear := fun k l =>
        (disjoint_iUnion_right.mpr fun i => (hD_dual l i k).symm).mono_right
          (hybBal_withCaps_capsCarrier (G_W l) (D l) (hD_body_self l) (hD_fin_self l))
      dual_protected_collar_clear := Q.dual_protected_collar_clear
      collarDomain := Q.collarDomain
      collarExt := Q.collarExt
      collarDomain_open := Q.collarDomain_open
      collarDomain_contains := Q.collarDomain_contains
      collarExt_smooth := Q.collarExt_smooth
      collarExt_regular := Q.collarExt_regular
      collarExt_eq := Q.collarExt_eq
      diskReparam := Q.diskReparam
      diskReparam_cd := Q.diskReparam_cd
      diskReparam_inv_cd := Q.diskReparam_inv_cd
      diskReparam_closed := Q.diskReparam_closed
      diskReparam_boundary := Q.diskReparam_boundary
      collar_inward_match := Q.collar_inward_match
      collar_inward_clear_punctures := Q.collar_inward_clear_punctures }
  let Cgen_bal : ∀ k, V3PreparedTransverseCaps Q_bal k := fun k =>
    { cap := hybBal_capWithCaps (D k) (hD_body_self k) (hD_fin_self k)
      r_col := fun _ => 1 / 2
      r_lt := fun _ => by norm_num
      collar_eq := fun i p _ => hybBal_capWithCaps_eq_disc (G_W k) (D k) (hD_body_self k) (hD_fin_self k) i p
      cap_sub := fun i => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).1]
        exact hD_sub k _
      cap_open_int := fun i => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).1]
        exact hD_openInt k _
      cap_open_ext := fun i => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).1]
        exact hD_openExt k _
      cap_open_body := fun i l => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).1]
        exact hD_body k _ l
      cap_foreign_body := fun i l hkl => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).1]
        exact hD_for k _ l hkl
      cap_dual := fun i l => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).1]
        exact hD_dual k _ l
      cap_self_transverse := fun i x hx y hy hxy hEq => by
        have hfe := (hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).2.1
        rw [hfe] at hEq ⊢
        have hEq' : (D k (hybBal_idxFromWithCaps i)).disc.core ⟨x, hx⟩ =
            (D k (hybBal_idxFromWithCaps i)).disc.core ⟨y, hy⟩ := by
          change (D k _).disc.framing (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (D k _).disc.framing (⟨y, hy⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← (D k _).disc.extMap_eq, ← (D k _).disc.extMap_eq]; exact hEq
        exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          (hD_sign k _ _ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg (fun q => (q.2 : Euc2)) h)) hEq')) hEq
      cap_self_finite := fun i => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).2.2]
        exact hD_fin_self k _
      cap_pair_transverse := fun i j hij x hx y hy hEq => by
        have hfei := (hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).2.1
        have hfej := (hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) j).2.1
        rw [hfei, hfej] at hEq ⊢
        have hij' : hybBal_idxFromWithCaps i ≠ hybBal_idxFromWithCaps j :=
          fun h => hij (hybBal_idxFromWithCaps_inj h)
        have hEq' : (D k (hybBal_idxFromWithCaps i)).disc.core ⟨x, hx⟩ =
            (D k (hybBal_idxFromWithCaps j)).disc.core ⟨y, hy⟩ := by
          change (D k _).disc.framing (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (D k _).disc.framing (⟨y, hy⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← (D k _).disc.extMap_eq, ← (D k _).disc.extMap_eq]; exact hEq
        exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          (hD_sign k _ _ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hij' (congrArg Prod.fst h)) hEq')) hEq
      cap_pair_finite := fun i j hij => by
        rw [(hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) i).2.2,
            (hybBal_capWithCaps_framing (D k) (hD_body_self k) (hD_fin_self k) j).2.2]
        have hij' : hybBal_idxFromWithCaps i ≠ hybBal_idxFromWithCaps j :=
          fun h => hij (hybBal_idxFromWithCaps_inj h)
        exact (hD_fin k _ _).subset fun p hp => ⟨fun h => hij' (congrArg Prod.fst h), hp⟩ }
  refine ⟨D, hD_body_self, hD_fin_self, Q_bal, Cgen_bal,
    fun _ => rfl,
    fun k i => ⟨hybBal_idxToWithCaps i, hybBal_capWithCaps_to_range (D k) (hD_body_self k) (hD_fin_self k) i⟩,
    ?_, ?_, hBody_pw, ?_, hInner_GW,
    hD_room, hD_body, hD_dual, hD_sign, hD_fin, hD_nt, hD_bal⟩
  · intro k x hx
    rcases hybBal_withCaps_carrier_sub (G_W k) (D k) (hD_body_self k) (hD_fin_self k) hx with hb | hc
    · exact hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hb)
    · rcases mem_iUnion.mp hc with ⟨i, hi⟩
      exact hD_sub k i hi
  · intro k x ⟨hx, hnb⟩
    rcases hybBal_withCaps_carrier_sub (G_W k) (D k) (hD_body_self k) (hD_fin_self k) hx with hb | hc
    · exact hGW_int k ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hb, hnb⟩
    · rcases mem_iUnion.mp hc with ⟨i, hi⟩
      exact (hD_room k i hi).1.1
  · intro k₁ k₂ hne
    exact (disjoint_iUnion_left.mpr fun i => hD_for k₁ i k₂ hne).mono_left
      (hybBal_withCaps_capsCarrier (G_W k₁) (D k₁) (hD_body_self k₁) (hD_fin_self k₁))

/-- **Gap 1 Exterior-Collar Standardization Directly Inside `sepSurgeryOpen Q_thin k`
(`hybrid_thinBody_standardizedExtCollar_in_surgeryOpen`)**:
For ANY body-clear, dual-clear, obstacle-clear cap `D` attached to a thinned boundary
`height2CapBoundary (G_W_thin k) i` inside `interior (N₀ k)`, standardizes its outer collar via
`ExteriorCollar4D` (`exists_v3_standardized_extCollar_cap`) so that:
- on `{1 - δ/4 ≤ ‖p.1‖}`, `D_std` equals the exact polar exterior basis model
  `S_thin.torusMap h (extBasisModel4D side (collarLinMap Λ (handleToEuc4 p)))`;
- the ENTIRE open exterior collar `{1 - δ ≤ ‖p.1‖ ∧ ‖p.1‖ < 1}` lies **strictly inside
  `sepSurgeryOpen Q_thin k`** (avoiding `OG.obstacleWExt`, ALL thinned bodies `(G_W_thin l).bodyCarrier`,
  and ALL dual framings `(Q_thin.dual l).framing`), AND avoids any closed set `A_avoid` disjoint from
  `range (height2CapBoundary (G_W_thin k) i).map`;
- every double point, transverse sign, finiteness, triple-freeness, and `discSelfInterSignSum`
  is preserved **identically**! -/
theorem hybrid_thinBody_standardizedExtCollar_in_surgeryOpen
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_small : ∀ l, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ l))
    (hN₀_outer : ∀ k₁ l, Disjoint (N₀ k₁) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ l, k₁ ≠ l → Disjoint (N₀ k₁) (range (OG.outerCollar l).collarMap))
    (hThin_sub : ∀ l, (G_W_thin l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hThin_int : ∀ l, (G_W_thin l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hThin_body_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W_thin k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W_thin k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hlf : LocallyFinite N₀)
    (k : OG.κ) (i : Height2CapIndex (G_W_thin k))
    (D : SmoothCap4D (height2CapBoundary (G_W_thin k) i))
    (hD_open_int : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k))
    (hD_open_ext : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ)
    (hD_open_body : ∀ l, Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_dual : ∀ l, Disjoint (range D.disc.framing) (range (Q_thin.dual l).framing))
    (A_avoid : Set M) (hA_closed : IsClosed A_avoid)
    (hA_disj : Disjoint A_avoid (range (height2CapBoundary (G_W_thin k) i).map)) :
    ∃ (D_std : SmoothCap4D (height2CapBoundary (G_W_thin k) i)) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → D_std.disc.framing p = D.disc.framing p) ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        D_std.disc.framing p =
          (height2BranchStage (G_W_thin k) i.1).torusMap (height2CapHandle (G_W_thin k) i)
            (extBasisModel4D (height2CapSide (G_W_thin k) i) (collarLinMap Λ (handleToEuc4 p)))) ∧
      range D_std.disc.framing ⊆ N₀ k ∧
      D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ sepSurgeryOpen Q_thin k ∧
      D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k) ∧
      (∀ l, Disjoint (range D_std.disc.framing) (range (Q_thin.dual l).framing)) ∧
      (∀ l, Disjoint (D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖}) A_avoid ∧
      InjOn D_std.disc.framing {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ∧
      (∀ x y : ClosedD2, x ≠ y → (D_std.disc.core x = D_std.disc.core y ↔ D.disc.core x = D.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → D_std.disc.core x = D_std.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_std.disc) (discCoreMap4D D_std.disc) x.1 y.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1) ∧
      discSelfInterSignSum P.orient D_std.disc = discSelfInterSignSum P.orient D.disc := by
  let U_k : Set M := altBdySingleGropeRoom Q_thin k
  have hUk_open : IsOpen U_k := isOpen_altBdySingleGropeRoom Q_thin hThin_sub hlf k
  have hUk_core : extCoreBody (G_W_thin k) ⊆ U_k :=
    extCoreBody_subset_altBdySingleGropeRoom Q_thin hN₀_disj hN₀_outer hN₀_other
      hThin_sub hThin_int hThin_body_pw k
  have hD_open_Uk : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_k := by
    intro x hx
    refine ⟨⟨hD_open_int hx, hD_open_ext hx⟩, ?_⟩
    rintro (hDu | hFo)
    · rcases mem_iUnion.mp hDu with ⟨l, hl⟩
      exact Set.disjoint_left.mp (hD_dual l) (image_subset_range _ _ hx) hl
    · rcases mem_iUnion.mp hFo with ⟨⟨l, _⟩, hl⟩
      exact Set.disjoint_left.mp (hD_open_body l) hx hl
  obtain ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ1, hIn, hCol, _hRng, hOpen, hStd_body, hAv, _, hInj,
      hDP, hSgn, hSum⟩ :=
    exists_v3_standardized_extCollar_cap k i D hD_open_body U_k hUk_open hUk_core
      (altBdySingleGropeRoom_disjoint_obstacleW Q_thin k)
      (fun l hlk => altBdySingleGropeRoom_disjoint_foreign_body Q_thin hlk)
      hD_open_Uk A_avoid hA_closed hA_disj
  have hN0_band : N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    small_set_subset_sepShellBand (hN₀_small k) (hThin_sub k (sepGropeAnchor_mem_carrier G_W_thin k))
  have hOpen_int : D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k) :=
    hOpen.trans (sdiff_subset.trans inter_subset_left)
  have hRng_Uk : range D_std.disc.framing ⊆ U_k :=
    (sepCap_range_subset_open_union_boundary D_std).trans
      (union_subset hOpen ((height2CapBoundary_subset_extCoreBody (G_W_thin k) i).trans hUk_core))
  refine ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ1, hIn, hCol,
    hRng_Uk.trans (sdiff_subset.trans (inter_subset_left.trans interior_subset)),
    fun x hx => ⟨⟨hN0_band (interior_subset (hOpen_int hx)), (hOpen hx).1.2⟩, by
      rintro (hB | hDu)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hStd_body l) hx hl
      · rcases mem_iUnion.mp hDu with ⟨l, hl⟩
        exact Set.disjoint_left.mp (altBdySingleGropeRoom_disjoint_dual Q_thin k l) (hOpen hx) hl⟩,
    hOpen_int,
    fun l => (altBdySingleGropeRoom_disjoint_dual Q_thin k l).mono_left hRng_Uk,
    hStd_body, hAv, hInj, hDP, fun x y => hSgn P.orient x y, hSum P.orient⟩

/-- **Hybrid Unconditional Balanced Original Caps Strictly Inside `sepSurgeryOpen Q_thin`
(`hybrid_thinBody_origCaps_balanced_in_surgeryOpen`)**:
Combines `hybrid_v3_grope_replaceCaps_balanced` (Gap 3 closed unconditionally via `ExteriorCollar4D`
+ `ExteriorTorus4D` + `Hybrid_HandleCross4D` + `AltBdyTwist`) with `exists_thinBodyHandoff`
(AGY #6 body thinning), producing `(G_W_thin, Q_thin)` together with **balanced
(`discSelfInterSignSum = 0`)**, within-grope jointly transverse/finite/triple-free original-boundary
top caps `D_orig k i : SmoothCap4D (height2CapBoundary (G_W k) i)` whose **entire full frames
(including attaching boundaries `{‖u‖ = 1, ‖v‖ ≤ 1}`)** sit inside `sepSurgeryOpen Q_thin k`! -/
theorem hybrid_thinBody_origCaps_balanced_in_surgeryOpen
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀) :
    ∃ (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
      (D_orig : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i)),
      (∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W_thin k).stage1.toThickened.intSet) ∧
      (∀ k, Q_thin.dual k = Q.dual k) ∧
      -- Full-frame (including `‖u‖ = 1` attaching boundary!) containment in `sepSurgeryOpen Q_thin k`:
      (∀ k i, range (D_orig k i).disc.framing ⊆ sepSurgeryOpen Q_thin k) ∧
      (∀ k i, range (D_orig k i).disc.framing ⊆ interior (N₀ k)) ∧
      -- Root linking-annulus shells inside `sepSurgeryOpen Q_thin k`:
      (∀ k (j : Fin (G_W k).stage1.toThickened.genus),
        (G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k) ∧
      -- Original-body clearance on `OpenD2` + foreign-body clearance on full frame:
      (∀ k i l, Disjoint ((D_orig k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k i l, k ≠ l → Disjoint (range (D_orig k i).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      -- Within-grope joint transversality, finiteness, triple-freeness, and EXACT balance `= 0`:
      (∀ k i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D_orig k i).disc.core x = (D_orig k j).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (D_orig k i).disc)
          (discCoreMap4D (D_orig k j).disc) x.1 y.1 ≠ 0) ∧
      (∀ k i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (D_orig k i).disc.core p.1 = (D_orig k j).disc.core p.2}.Finite) ∧
      (∀ k i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
        (D_orig k i).disc.core x = (D_orig k j).disc.core y →
          (D_orig k i).disc.core x ≠ (D_orig k l).disc.core z) ∧
      (∀ k i, discSelfInterSignSum P.orient (D_orig k i).disc = 0) := by
  obtain ⟨D, hD_bs, hD_fs, Q_bal, Cgen_bal, hQb_dual, hCb_eq, hGb_sub, hGb_int, hGb_pw,
      hGb_cb, _hGb_in, hD_room, hD_body, _hD_dual, hD_sign, hD_fin, hD_nt, hD_bal⟩ :=
    hybrid_v3_grope_replaceCaps_balanced Q hN₀_disj hN₀_outer hN₀_other
      hGW_sub hGW_int hBody_pw hCapBody_cross hInner_GW hNlf
  obtain ⟨G_W_thin, Q_thin, hT_sub, hT_int, hT_pw, hT_cb, hT_in, hT_dual, hOrig_open, hShell_open⟩ :=
    Q_bal.exists_thinBodyHandoff hN₀_disj hN₀_small hGb_sub hGb_int hN₀_outer hN₀_other
      hGb_pw hGb_cb hNlf Cgen_bal
  refine ⟨G_W_thin, Q_thin, D, hT_sub, hT_int, hT_pw, hT_cb, hT_in,
    fun k => (hT_dual k).trans (hQb_dual k),
    fun k i => by
      obtain ⟨j, hj⟩ := hCb_eq k i
      rw [hj]; exact hOrig_open k j,
    fun k i => (hD_room k i).trans (sdiff_subset.trans inter_subset_left),
    hShell_open,
    hD_body,
    fun k i l hkl => (altBdySingleGropeRoom_disjoint_foreign_body Q hkl.symm).mono_left (hD_room k i),
    hD_sign, hD_fin, hD_nt, hD_bal⟩

/-- **Unconditional All-Grope Balancing Directly on the Thinned Boundaries `b_thin`
(`hybrid_thinBody_allCaps_balanced_jointGeneric_ST`)**:
For ANY thinned V3 handoff `(G_W_thin, Q_thin)`, unconditionally constructs Stage-2 top caps
`D_thin k i : SmoothCap4D (height2CapBoundary (G_W_thin k) i)` for **every `k : OG.κ` and every
`i : Height2CapIndex (G_W_thin k)`** that are simultaneously:
- **algebraically balanced** (`discSelfInterSignSum P.orient (D_thin k i).disc = 0`),
- **within-grope jointly transverse, jointly finite, and jointly triple-free**,
- **body-clear** on `OpenD2` against ALL `(G_W_thin l).bodyCarrier` (including `l = k`),
- **foreign-body-clear** on full frame (`k ≠ l`),
- **dual-clear** on full frame against ALL `(Q_thin.dual l).framing`,
- **obstacle-clear** (`OG.obstacleWExtᶜ`) and strictly inside `interior (N₀ k)` (with open
  interiors strictly inside `sepSurgeryOpen Q_thin k`)! -/
theorem hybrid_thinBody_allCaps_balanced_jointGeneric_ST
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hThin_int : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hThin_body_pw : Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hThin_capBody : ∀ k l, k ≠ l → Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hNlf : LocallyFinite N₀) :
    ∃ D_thin : ∀ k (i : Height2CapIndex (G_W_thin k)), SmoothCap4D (height2CapBoundary (G_W_thin k) i),
      (∀ k i, range (D_thin k i).disc.framing ⊆ altBdySingleGropeRoom Q_thin k) ∧
      (∀ k i, range (D_thin k i).disc.framing ⊆ N₀ k) ∧
      (∀ k i, (D_thin k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        sepSurgeryOpen Q_thin k) ∧
      (∀ k i, (D_thin k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ k i, (D_thin k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) ∧
      (∀ k i l, Disjoint ((D_thin k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k i l, k ≠ l → Disjoint (range (D_thin k i).disc.framing)
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k i l, Disjoint (range (D_thin k i).disc.framing) (range (Q_thin.dual l).framing)) ∧
      (∀ k i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D_thin k i).disc.core x = (D_thin k j).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (D_thin k i).disc)
          (discCoreMap4D (D_thin k j).disc) x.1 y.1 ≠ 0) ∧
      (∀ k i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (D_thin k i).disc.core p.1 = (D_thin k j).disc.core p.2}.Finite) ∧
      (∀ k i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
        (D_thin k i).disc.core x = (D_thin k j).disc.core y →
          (D_thin k i).disc.core x ≠ (D_thin k l).disc.core z) ∧
      (∀ k i, discSelfInterSignSum P.orient (D_thin k i).disc = 0) := by
  classical
  have hEach : ∀ k : OG.κ,
      ∃ D : ∀ i : Height2CapIndex (G_W_thin k), SmoothCap4D (height2CapBoundary (G_W_thin k) i),
        (∀ i, range (D i).disc.framing ⊆ altBdySingleGropeRoom Q_thin k) ∧
        (∀ i, range (D i).disc.framing ⊆ N₀ k) ∧
        (∀ i, (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
        (∀ i, (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) ∧
        (∀ i l, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ i l, k ≠ l → Disjoint (range (D i).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ i l, Disjoint (range (D i).disc.framing) (range (Q_thin.dual l).framing)) ∧
        (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D i).disc.core x = (D j).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (D i).disc) (discCoreMap4D (D j).disc) x.1 y.1 ≠ 0) ∧
        (∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
          (D i).disc.core p.1 = (D j).disc.core p.2}.Finite) ∧
        (∀ i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
          (D i).disc.core x = (D j).disc.core y → (D i).disc.core x ≠ (D l).disc.core z) ∧
        (∀ i, discSelfInterSignSum P.orient (D i).disc = 0) := fun k => by
    let Cg := Classical.choice (Q_thin.exists_preparedTransverseCaps
      hN₀_disj hN₀_outer hN₀_other hThin_sub hThin_int hThin_capBody hNlf k)
    let Ct := Classical.choice Cg.exists_preparedTripleFreeCaps
    exact exists_v3_singleGrope_allCaps_balanced_4d Q_thin hN₀_disj hN₀_outer hN₀_other
      hThin_sub hThin_int hThin_body_pw hNlf k Cg Ct
  choose D hRoom hSub hInt hExt hBody hFor hDual hSign hFin hNt hBal using hEach
  refine ⟨D, hRoom, hSub, ?_, hInt, hExt, hBody, hFor, hDual, hSign, hFin, hNt, hBal⟩
  intro k i x hx
  have hN0_band : N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    small_set_subset_sepShellBand (hN₀_small k) (hThin_sub k (sepGropeAnchor_mem_carrier G_W_thin k))
  refine ⟨⟨hN0_band (interior_subset (hInt k i hx)), hExt k i hx⟩, ?_⟩
  rintro (hB | hDu)
  · rcases mem_iUnion.mp hB with ⟨l, hl⟩
    exact Set.disjoint_left.mp (hBody k i l) hx hl
  · rcases mem_iUnion.mp hDu with ⟨l, hl⟩
    exact Set.disjoint_left.mp (hDual k i l) (image_subset_range _ _ hx) hl

/-- **Unconditional Balanced & Exterior-Collar-Standardized Caps on `G_W_thin`
(`hybrid_thinBody_allCaps_balanced_stdExtCollar_ST`)**:
Upgrades every cap `(k, i)` of `hybrid_thinBody_allCaps_balanced_jointGeneric_ST` with an explicit
standardized polar exterior collar `extBasisModel4D` strictly inside `sepSurgeryOpen Q_thin k`
while keeping `discSelfInterSignSum = 0`, self-transversality, finiteness, triple-freeness, and
all body/dual/obstacle clearances! -/
theorem hybrid_thinBody_allCaps_balanced_stdExtCollar_ST
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hThin_int : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hThin_body_pw : Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hThin_capBody : ∀ k l, k ≠ l → Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hNlf : LocallyFinite N₀) :
    ∃ (D_std : ∀ k (i : Height2CapIndex (G_W_thin k)), SmoothCap4D (height2CapBoundary (G_W_thin k) i))
      (δ Λ : ∀ k, Height2CapIndex (G_W_thin k) → ℝ),
      (∀ k i, 0 < δ k i ∧ δ k i ≤ 1 / 8 ∧ 0 < Λ k i ∧ Λ k i ≤ 1 / 2) ∧
      (∀ k i (p : StandardHandle), 1 - δ k i / 4 ≤ ‖(p.1 : Euc2)‖ →
        (D_std k i).disc.framing p =
          (height2BranchStage (G_W_thin k) i.1).torusMap (height2CapHandle (G_W_thin k) i)
            (extBasisModel4D (height2CapSide (G_W_thin k) i) (collarLinMap (Λ k i) (handleToEuc4 p)))) ∧
      (∀ k i, range (D_std k i).disc.framing ⊆ N₀ k) ∧
      (∀ k i, (D_std k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        sepSurgeryOpen Q_thin k) ∧
      (∀ k i, (D_std k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ k i l, Disjoint ((D_std k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k i l, Disjoint (range (D_std k i).disc.framing) (range (Q_thin.dual l).framing)) ∧
      (∀ k i (x y : ClosedD2), x ≠ y → (D_std k i).disc.core x = (D_std k i).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (D_std k i).disc)
          (discCoreMap4D (D_std k i).disc) x.1 y.1 ≠ 0) ∧
      (∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (D_std k i).disc.core p.1 = (D_std k i).disc.core p.2}.Finite) ∧
      (∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (D_std k i).disc.core x = (D_std k i).disc.core y →
          (D_std k i).disc.core x ≠ (D_std k i).disc.core z) ∧
      (∀ k i, discSelfInterSignSum P.orient (D_std k i).disc = 0) := by
  classical
  obtain ⟨D, _, _, _, hInt, hExt, hBody, _, hDual, hSign, hFin, hNt, hBal⟩ :=
    hybrid_thinBody_allCaps_balanced_jointGeneric_ST Q_thin hN₀_disj hN₀_small hN₀_outer
      hN₀_other hThin_sub hThin_int hThin_body_pw hThin_capBody hNlf
  have hStd := fun k i =>
    hybrid_thinBody_standardizedExtCollar_in_surgeryOpen Q_thin hN₀_disj hN₀_small hN₀_outer
      hN₀_other hThin_sub hThin_int hThin_body_pw hNlf k i (D k i) (hInt k i) (hExt k i)
      (hBody k i) (hDual k i) ∅ isClosed_empty (Set.empty_disjoint _)
  choose Ds δ Λ hδ0 hδ8 hΛ0 hΛ1 _ hCol hSub hOpenS hOpenI hDualS hBodyS _ _ hDP hSgn hSum using hStd
  refine ⟨Ds, δ, Λ, fun k i => ⟨hδ0 k i, hδ8 k i, hΛ0 k i, hΛ1 k i⟩,
    hCol, hSub, hOpenS, hOpenI, hBodyS, hDualS, ?_, ?_, ?_, fun k i => (hSum k i).trans (hBal k i)⟩
  · intro k i x y hxy hEq
    rw [hSgn k i x y hxy hEq]
    exact hSign k i i x y (fun h => hxy (congrArg Prod.snd h)) ((hDP k i x y hxy).mp hEq)
  · intro k i
    exact (hFin k i i).subset fun p hp =>
      ⟨fun h => hp.1 (congrArg Prod.snd h), (hDP k i p.1 p.2 hp.1).mp hp.2⟩
  · intro k i x y z hxy hxz hyz h1 h2
    exact hNt k i i i x y z
      (fun h => hxy (congrArg Prod.snd h))
      (fun h => hxz (congrArg Prod.snd h))
      (fun h => hyz (congrArg Prod.snd h))
      ((hDP k i x y hxy).mp h1) ((hDP k i x z hxz).mp h2)

/-- **Obstacle-Avoiding Arbitrary-Step Balancing (NO Disjoint-Dual Assumption!)
(`hybrid_v3_cap_balanced_avoid_ST`)**:
Balances ANY Stage-2 top cap `D_self` (even when `D_self` and `D_dual` are arbitrary intersecting
immersed caps!) to `discSelfInterSignSum P.orient D_bal.disc = 0` inside `U_amb \ Z_avoid`,
strictly avoiding any prescribed closed obstacle `Z_avoid` disjoint from `extCoreBody (G_W k)`,
`range D_dual.disc.framing`, and `range D_self.disc.framing`! -/
theorem hybrid_v3_cap_balanced_avoid_ST
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : extCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (Z_avoid : Set M) (hZ_closed : IsClosed Z_avoid)
    (hZ_core : Disjoint Z_avoid (extCoreBody (G_W k)))
    (hZ_dual : Disjoint Z_avoid (range D_dual.disc.framing))
    (hZ_self : Disjoint Z_avoid (range D_self.disc.framing)) :
    ∃ D_bal : SmoothCap4D (height2CapBoundary (G_W k) i),
      range D_bal.disc.framing ⊆ U_amb ∧
      D_bal.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_bal.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_bal.disc.framing) Z_avoid ∧
      (∀ x y : ClosedD2, x ≠ y → D_bal.disc.core x = D_bal.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_bal.disc) (discCoreMap4D D_bal.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_bal.disc.core p.1 = D_bal.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_bal.disc.core x = D_bal.disc.core y → D_bal.disc.core x ≠ D_bal.disc.core z) ∧
      discSelfInterSignSum P.orient D_bal.disc = 0 := by
  let U_z : Set M := U_amb \ Z_avoid
  obtain ⟨D_bal, hRng, hOpen, hBody, hSign, hFin, hNt, hBal⟩ :=
    exists_v3_stage2_cap_balanced_4d k i D_self D_dual hSelf_body hDual_body
      hSelf_sign hSelf_fin hSelf_nt hDual_sign hDual_fin hDual_nt
      U_z (hUamb_open.sdiff hZ_closed)
      (fun x hx => ⟨hUamb_core hx, fun hz => Set.disjoint_left.mp hZ_core hz hx⟩)
      (hUamb_K.mono_left sdiff_subset)
      (fun l hlk => (hUamb_foreign l hlk).mono_left sdiff_subset)
      (fun x hx => ⟨hSelf_open_U hx, fun hz => Set.disjoint_left.mp hZ_self hz (image_subset_range _ _ hx)⟩)
      (fun x hx => ⟨hDual_open_U hx, fun hz => Set.disjoint_left.mp hZ_dual hz (image_subset_range _ _ hx)⟩)
  exact ⟨D_bal, hRng.trans sdiff_subset, hOpen.trans sdiff_subset, hBody,
    disjoint_sdiff_left.mono_left hRng, hSign, hFin, hNt, hBal⟩

end HybridBalance

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.hybrid_v3_grope_replaceCaps_balanced
#print axioms Poincare4DModern.Core.hybrid_thinBody_standardizedExtCollar_in_surgeryOpen
#print axioms Poincare4DModern.Core.hybrid_thinBody_origCaps_balanced_in_surgeryOpen
#print axioms Poincare4DModern.Core.hybrid_thinBody_allCaps_balanced_jointGeneric_ST
#print axioms Poincare4DModern.Core.hybrid_thinBody_allCaps_balanced_stdExtCollar_ST
#print axioms Poincare4DModern.Core.hybrid_v3_cap_balanced_avoid_ST
