# CHAIN — Complete Decomposition from Proved I3 Results to `i3GeometryW R`

Frozen target (`H1HandleTargetR2.lean`):
```lean
def i3GeometryW (R : OriginalRealization U) : Prop :=
  improvementGeometry R 2 (seqProg (stepW i3Allowed))
-- i.e.
∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
  InvUpTo 2 n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
  ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
    ∃ b, h ≤ b ∧ seqProg (stepW i3Allowed) (band R m b) X N (fun Y _ => InvUpTo 3 n Y)
```
where `i3Allowed : Mode → Placement → ℕ → Prop := fun _ _ k => k ≤ 2` and
`InvUpTo 3 n Y ↔ Inv1 Y ∧ Inv2 Y ∧ Inv3 Y`, with
`Inv3 Y := RelativePi1Zero (Y ∩ sideSet U .bottom) Y inter_subset_left ∧ RelativePi1Zero (Y ∩ sideSet U .top) Y inter_subset_left`.

---

## 1. Architecture of the Reduction (`d = 1`, Deterministic Step Count `L`)

A key constraint of `improvementGeometry R 2 (seqProg (stepW i3Allowed))` is quantifier order:
1. The margin `d : ℕ` is fixed once for `R` (`d = 1` suffices).
2. The upper band bound `b ≥ h` and step count `L : ℕ` must be fixed **before** running `iterProg (stepW i3Allowed) L (band R m b) X N`, and every step must quantify universally over **all** `Res : HandleResultR2 X N mode S O` (not only `HandleModel.tail`).

The reduction handles both constraints cleanly:
1. **At the initial tail `X`** (`X ⊆ {f > level (m+1)}`, `originalTail R h ⊆ X`, `InvUpTo 2 n X`):
   - **L1** produces a finite family `(side, p, q, γ)` (`Fin N`) generating relative `π₁` of `(X, X ∩ sideSet U s)` on both sides (`GeneratesRelPi1 X side p q γ`).
   - Proved **I3a** (`finite_original_side_homotopies_in_band`) runs **once** at `d = 1`, producing a single `b ≥ h`, side paths `δ`, and homotopies `Δ` in `band R m b`.
   - **L3** produces strict-interior lower paths `(p', q', lower)` (homotopic to whiskered `γ` in `X ∩ band R m b`) and a **pairwise disjoint** family `D : TransverseDiskFamily R m b X N side p' q' lower` of smooth embedded 2-disks in `band R m b` transverse to `frontier X`, with finite cut-component count `c = D.cutCount`.
   - **Proved algebra (in `I3AReduction`)**: Whisker cancellation (`I3Collar.homotopic_unwhisker`) transfers `GeneratesRelPi1 X side p q γ` to `GeneratesRelPi1 X side p' q' lower`.
2. **Deterministic induction on `c = D.cutCount` (setting `L = c`)**:
   - **Base `c = 0`**: `D.cutCount = 0` means every `D.read i '' closedBall 0 1` is disjoint from `frontier X`. Since `lower i` lies in `interior X` and `closedBall 0 1` is connected, every entire disk `D.read i '' closedBall 0 1` lies in `X`. Thus every `lower i` is homotopic in `X` to `upper i ⊆ X ∩ sideSet U (side i)`. **Proved induction on `RelGenerated`** yields `Inv3 X`, hence `InvUpTo 3 n X` in `0` steps.
   - **Step `c + 1 → c`**: **L4** extracts ONE innermost sub-disk/half-disk of `D` as a single `HandleSiteR2 X N mode` (`k = 2`, placement `.interior` or `.mixed s`, `mode = .attach` if sub-disk interior is in `Xᶜ`, `.subtract` if in `interior X`) together with an open neighborhood `O ⊆ band R m b` whose closure isolates the sub-disk + a collar in `D` on the opposite side of `frontier X`, and misses all `lower j` and all other disks `D.read j`.
     - For **every** `Res : HandleResultR2 X N mode (fun _ : Fin 1 => S) O`:
       - Inside `O`: `Res.core_done` + `Res.nested` puts `D ∩ closure O` entirely in `interior Res.tail` (attach) or `Res.tailᶜ` (subtract), so **zero new frontier intersections** can be created in `D` even for an arbitrary `HandleResultR2`.
       - Outside `closure O`: `Res.outside` forces `Res.tail = X` on `(closure O)ᶜ`, so `Res.neat.ρ` has the same regular level set and positive-scalar proportional differential `d(Res.neat.ρ) = λ · d(N.ρ)` (`λ > 0`), preserving transversality and strictly reducing `cutCount` from `c + 1` to `c`.
       - **L5** preserves `InvUpTo 2 n Res.tail`.
       - **L6** preserves `GeneratesRelPi1 Res.tail side p' q' lower` (since `lower` is untouched outside `O`).
     - Applying the induction hypothesis at `c` closes `iterProg (stepW i3Allowed) (c + 1)`.

---

## 2. Shared Definitions Frozen in `I3AStatements.lean`

### 2.1 Relative-`π₁` path-groupoid generation
```lean
inductive RelGenerated (X : Set (W U)) (s : Side) {k : ℕ}
    (side : Fin k → Side) (p q : Fin k → W U) (γ : ∀ i, Path (p i) (q i)) :
    ∀ {a b : W U}, a ∈ X ∩ sideSet U s → b ∈ X ∩ sideSet U s → Path a b → Prop
  | of_side {a b : W U} (ha : a ∈ X ∩ sideSet U s) (hb : b ∈ X ∩ sideSet U s)
      (α : Path a b) (hα : ∀ t, α t ∈ X ∩ sideSet U s) :
      RelGenerated X s side p q γ ha hb α
  | of_gen (i : Fin k) (hsi : side i = s)
      (hp : p i ∈ X ∩ sideSet U s) (hq : q i ∈ X ∩ sideSet U s) :
      RelGenerated X s side p q γ hp hq (γ i)
  | of_homotopic {a b : W U} {ha : a ∈ X ∩ sideSet U s} {hb : b ∈ X ∩ sideSet U s}
      {α β : Path a b} (hα : ∀ t, α t ∈ X) (hβ : ∀ t, β t ∈ X)
      (hH : (I3Collar.pathIn (p := ⟨a, ha.1⟩) (q := ⟨b, hb.1⟩) α hα).Homotopic
            (I3Collar.pathIn (p := ⟨a, ha.1⟩) (q := ⟨b, hb.1⟩) β hβ))
      (hrel : RelGenerated X s side p q γ ha hb β) :
      RelGenerated X s side p q γ ha hb α
  | of_symm {a b : W U} {ha : a ∈ X ∩ sideSet U s} {hb : b ∈ X ∩ sideSet U s}
      {α : Path a b} (hrel : RelGenerated X s side p q γ ha hb α) :
      RelGenerated X s side p q γ hb ha α.symm
  | of_trans {a b c : W U} {ha : a ∈ X ∩ sideSet U s} {hb : b ∈ X ∩ sideSet U s}
      {hc : c ∈ X ∩ sideSet U s} {α : Path a b} {β : Path b c}
      (h1 : RelGenerated X s side p q γ ha hb α)
      (h2 : RelGenerated X s side p q γ hb hc β) :
      RelGenerated X s side p q γ ha hc (α.trans β)

def GeneratesRelPi1 (X : Set (W U)) {k : ℕ}
    (side : Fin k → Side) (p q : Fin k → W U) (γ : ∀ i, Path (p i) (q i)) : Prop :=
  (∀ i t, γ i t ∈ X) ∧
  (∀ i, p i ∈ X ∩ sideSet U (side i)) ∧
  (∀ i, q i ∈ X ∩ sideSet U (side i)) ∧
  ∀ (s : Side) (a b : W U) (ha : a ∈ X ∩ sideSet U s) (hb : b ∈ X ∩ sideSet U s)
    (α : Path a b), (∀ t, α t ∈ X) → RelGenerated X s side p q γ ha hb α
```

### 2.2 Transverse embedded 2-disk family
```lean
def upperSemicircleSet : Set ℂ := {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.im}

structure TransverseDiskFamily (R : OriginalRealization U) (m b : ℕ)
    (X : Set (W U)) (N : NeatFrontier U X) {k : ℕ}
    (side : Fin k → Side) (p' q' : Fin k → W U) (lower : ∀ i, Path (p' i) (q' i)) where
  upper : ∀ i, Path (p' i) (q' i)
  read : Fin k → ℂ → W U
  smooth : ∀ i, ContMDiff 𝓘(ℝ, ℂ) nativeModel ∞ (read i)
  injOn : ∀ i, InjOn (read i) (closedBall (0 : ℂ) 1)
  immersion : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1,
    Injective (mfderiv 𝓘(ℝ, ℂ) nativeModel (read i) z)
  in_band : ∀ i, read i '' closedBall (0 : ℂ) 1 ⊆ band R m b
  lower_interior : ∀ i t, lower i t ∈ interior X ∩ band R m b
  lower_bdy : ∀ i (t : unitInterval),
    read i (I3DiskSource.lowerSemicircle t : ℂ) = I3AttachingCircle.longitudePath (lower i) t
  upper_bdy : ∀ i (t : unitInterval),
    read i (I3DiskSource.upperSemicircle t : ℂ) = I3AttachingCircle.longitudePath (upper i) t
  upper_in_side : ∀ i t, upper i t ∈ sideSet U (side i) ∩ band R m b
  off_upper_interior : ∀ i,
    read i '' (closedBall (0 : ℂ) 1 \ upperSemicircleSet) ⊆ interiorStratum U
  upper_transverse : ∀ i, ∀ z ∈ upperSemicircleSet,
    NotTangent (side i) (mfderiv 𝓘(ℝ, ℂ) nativeModel (read i) z (-z)) (read i z)
  frontier_transverse : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1,
    N.ρ (read i z) = N.c → fderiv ℝ (N.ρ ∘ read i) z ≠ 0
  upper_frontier_transverse : ∀ i, ∀ z ∈ upperSemicircleSet,
    N.ρ (read i z) = N.c → fderiv ℝ (N.ρ ∘ read i) z (Complex.I * z) ≠ 0
  pairwise_disjoint :
    Pairwise (fun i j => Disjoint (read i '' closedBall (0 : ℂ) 1) (read j '' closedBall (0 : ℂ) 1))
  cutCount : ℕ
  cutCount_zero_iff :
    cutCount = 0 ↔ ∀ i, Disjoint (read i '' closedBall (0 : ℂ) 1) (frontier X)
```

### 2.3 Allowed 2-handle placement predicate
```lean
def IsI3TwoHandle {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (S : HandleSiteR2 X N mode) : Prop :=
  S.k = 2 ∧ (S.placement = .interior ∨ ∃ s, S.placement = .mixed s)
```

---

## 3. Complete List of Missing Statements (L1–L6 + L3 Sub-Split)

### Leaf L1 — `FiniteRelPi1GenLeaf R` (Size: **M–L**)
- **Exact proposed Lean statement**:
```lean
def FiniteRelPi1GenLeaf (R : OriginalRealization U) : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 2 n X → X ⊆ {x | R.inputs.level (m + 1) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ (k : ℕ) (side : Fin k → Side) (p q : Fin k → W U) (γ : ∀ i, Path (p i) (q i)),
        GeneratesRelPi1 X side p q γ
```
- **Feeds**: Input to proved `I3FiniteDeformation.finite_original_side_homotopies_in_band` (with `d = 1`), and via L6 into `Inv3 Y` (`3 ≤ 3` clause of `InvUpTo 3 n Y`).
- **Route**: Compactness of `X ∩ {f ≤ level (h+1)}` (finite cover by contractible coordinate charts of neat manifold-with-corners `X`) + `R.bottom_deformation` / `R.top_deformation` (`R.control h` kills every path in `{f > level (h+1)}` inside `{f > level h} ⊆ X`) + `Inv2 X` (`EndComponents` connects each chart to `X ∩ V_s`).

### Leaf L2 — `MarkedStripGermLeaf U` (Size: **M–L**, **Primary T3 Proof Target**)
- **Exact proposed Lean statement**:
```lean
def MarkedStripGermLeaf (U : Opens P) : Prop :=
  ∀ {s : Side} {p q : W U} {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {L A : Path p q}
    (T : I3SmoothMiddle.PreparedTipPair R m b N s L A)
    {D : I3SmoothMiddle.EmbeddedLowerMiddle T}
    (E : I3SmoothMiddle.FullLowerEmbedding D) (K : I3UpperSide.FullUpperEmbedding T),
    Nonempty (I3AttachingAnnulus.MarkedStripGerm E K)
```
- **Feeds**: Directly discharges the hypothesis of proved `MarkedStripGerm.original_annulus_exact` and `OriginalMarkedAnnulus.fill_original_marked_disk`; supplies the smooth embedded boundary collar of each disk (feeding `HandleSiteR2.smooth`, `injOn`, `immersion`, `in_stratum`, and `face_transverse` along `upperSemicircleSet`).
- **Route (tractable now!)**: Combine proved `original_marked_normal_field` + WIP `original_marked_product_extension` (smooth compactly supported field `Y` on boundaryless `P × ℝ`) + library `DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport` → pull back positive-time flow to `W U` (`haHeight ∈ (0, 1)` for small `t > 0` by `S.inward`) → rank 2 by `OriginalMarkedNormalField.initial_strip_rank` + local injectivity from diffeomorphism / IFT → `MarkedStripGerm E K`.

### Leaf L3 — `EmbeddedTransverseDiskFamilyLeaf R` (Size: **XL — RISKIEST LEAF**)
- **Exact proposed Lean statement**:
```lean
def EmbeddedTransverseDiskFamilyLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) {k : ℕ}
    (side : Fin k → Side) (p q : Fin k → W U)
    (γ δ : ∀ i, Path (p i) (q i)) (Δ : ∀ i, (γ i).Homotopy (δ i)),
    (∀ i t, γ i t ∈ X ∩ band R m b) →
    (∀ i t, δ i t ∈ sideSet U (side i) ∩ band R m b) →
    (∀ i z, Δ i z ∈ band R m b) →
    ∃ (p' q' : Fin k → W U) (left : ∀ i, Path (p' i) (p i)) (right : ∀ i, Path (q i) (q' i))
      (lower : ∀ i, Path (p' i) (q' i))
      (ηL : ∀ i, (((left i).trans (γ i)).trans (right i)).Homotopy (lower i)),
      (∀ i t, left i t ∈ X ∩ sideSet U (side i) ∩ band R m b) ∧
      (∀ i t, right i t ∈ X ∩ sideSet U (side i) ∩ band R m b) ∧
      (∀ i z, ηL i z ∈ X ∩ band R m b) ∧
      Nonempty (TransverseDiskFamily R m b X N side p' q' lower)
```
- **Feeds**: All geometric `HandleSiteR2` fields (`smooth`, `injOn`, `immersion`, `in_stratum`, `attaching`, `side`, `transverse`, `face_transverse`), `O ⊆ band R m b`, and pairwise disjointness across the whole family (so edits for one disk never disturb the lower paths or transversality of the other disks).
- **Sub-split of L3 (frozen in `I3AStatements.lean` with compiled reduction `embeddedTransverseDiskFamily_of_split`)**:
  - **L3a = L2 (`MarkedStripGermLeaf U`)** (Size **M–L**): supplies the smooth embedded boundary collar `OriginalMarkedAnnulus` and collared continuous disk `F` for every generator.
  - **L3b (`RelativeDiskInteriorEmbeddingLeaf R`)** (Size **L–XL**): given a finite family of collared continuous disks `F_i` (output of L2 + `fill_original_marked_disk`) whose outer shells `[v_i, 1]` are smooth embedded annuli in `band R m b`, produces a pairwise disjoint family of smooth embedded 2-disks `read_i` in `band R m b` matching the boundary/collar geometry (`lower_bdy`, `upper_bdy`, `off_upper_interior`, `upper_transverse`, `pairwise_disjoint`). Uses 5D general position (`2 + 2 = 4 < 5` in `interiorStratum U`, `1 + 1 = 2 < 4` in `sideSet U s`).
  - **L3c (`DiskFrontierTransversalityLeaf R`)** (Size **M–L**): perturbs a pairwise disjoint smooth embedded 2-disk family relative to `lower_bdy` (keeping `lower_i ⊆ interior X`, `upper_i ⊆ sideSet U (side i)`, `off_upper_interior`, `upper_transverse`, `in_band`, `injOn`, `immersion`, `pairwise_disjoint`) so that `frontier_transverse` and `upper_frontier_transverse` hold and `cutCount` is finite (`cutCount_zero_iff`).

### Leaf L4 — `InnermostSubdiskSiteLeaf R` (Size: **L**)
- **Exact proposed Lean statement**:
```lean
def InnermostSubdiskSiteLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) {k : ℕ}
    (side : Fin k → Side) (p' q' : Fin k → W U) (lower : ∀ i, Path (p' i) (q' i))
    (D : TransverseDiskFamily R m b X N side p' q' lower) (c : ℕ),
    D.cutCount = c + 1 →
    ∃ (mode : Mode) (S : HandleSiteR2 X N mode) (O : Set (W U)),
      IsI3TwoHandle S ∧ IsOpen O ∧ S.disk ⊆ O ∧ O ⊆ band R m b ∧
      (∀ i, Disjoint (range (lower i)) O) ∧
      ∀ Res : HandleResultR2 X N mode (fun _ : Fin 1 => S) O,
        ∃ D' : TransverseDiskFamily R m b Res.tail Res.neat side p' q' lower,
          D'.cutCount = c
```
- **Feeds**: Every `HandleSiteR2` field (`k = 2`, `one_le`, `le_two`, `placement` ∈ `{.interior, .mixed s}`, `core`, `smooth`, `injOn`, `immersion`, `in_stratum`, `attaching`, `side`, `transverse`, `face_transverse`), `O ⊆ band R m b`, and the deterministic `c + 1 → c` step of `iterProg (stepW i3Allowed)`.
- **Route**: Compact 1-submanifold `D.read i ⁻¹' frontier X ⊆ closedBall 0 1` consists of finitely many circles in `ball 0 1` and arcs with endpoints on `upperSemicircleSet` (disjoint from `lowerSemicircle` since `lower i ⊆ interior X`). Choose an innermost circle (→ `.interior` `HandleSiteR2`) or innermost arc (→ `.mixed (side i)` `HandleSiteR2`); reparametrize the bounded sub-disk/half-disk smoothly from `coreDom placement 2` (`Disk 2`). Pick `O ⊆ band R m b` isolating `S.disk` plus an opposite-side collar inside `D.read i` and avoiding all `lower j`, other disks, and other cut components; then `Res.core_done` + `Res.nested` + `Res.outside` guarantee zero new cuts for every arbitrary `Res : HandleResultR2` and positive-scalar proportional `d(Res.neat.ρ) = λ · d(N.ρ)` off `closure O`.

### Leaf L5 — `TwoHandleInv2PreservationLeaf U` (Size: **M**)
- **Exact proposed Lean statement**:
```lean
def TwoHandleInv2PreservationLeaf (U : Opens P) : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (mode : Mode) (S : HandleSiteR2 X N mode), IsI3TwoHandle S →
      ∀ (O : Set (W U)), IsOpen O → IsCompact (closure O) →
        ∀ (Res : HandleResultR2 X N mode (fun _ : Fin 1 => S) O),
          InvUpTo 2 n X → InvUpTo 2 n Res.tail
```
- **Semantic remark on `j = 1` and `IsCompact (closure O)`**: For an arbitrary abstract `HandleResultR2` (which does not assert pairwise disjointness of `cocore i` or compactness of `trace`), `O = univ` in `.subtract` mode allows `Res.tail = [0,1] × S⁴ ⊆ [0,∞) × S⁴ = X` (violating `Inv1`), and `j ≥ 2` allows overlapping cocores to merge components (violating `Inv2`). Restricting L5 and L6 to a single handle (`Fin 1`, which is all `I3AReduction` invokes) with `IsCompact (closure O)` (automatic from `O ⊆ band R m b ⊆ R.exhaustion b`) eliminates both pathologies and makes L5 unconditionally provable.
- **Feeds**: Preserves `Inv1` (`1 ≤ 3`) and `Inv2` (`2 ≤ 3`) clauses of `InvUpTo 3 n Y` across all batches of `seqProg (stepW i3Allowed)`, and feeds the `Inv2 X` premise of L6 at subsequent steps.
- **Route**:
  - `mode = .attach`: `H1I2.invUpTo_two_core_to_tail` ALREADY reduces this to `InvUpTo 2 n (X ∪ S.disk)`. `S.disk` is compact and path-connected and meets `X` along `attachArc` (path-connected `S¹` or `S¹_+`), and for `.mixed s` its face is a convex segment meeting `X ∩ V_s` at its endpoints.
  - `mode = .subtract`: By `Res.retract_cocore`, `X` retracts (strata-preserving, fixing `Res.tail`) onto `Res.tail ∪ (Res.cocore 0).set`, where the single cocore is a compact connected 3-disk `D³` (`CD 2 = Disk 2 × ℝ`) attached along its connected boundary `S² ⊆ frontier Res.tail` (in `interiorStratum U` for `.interior`, in `sideSet U s` for `.mixed s`). Precompact `closure O` prevents creating compact components.

### Leaf L6 — `TwoHandleRelPi1TransportLeaf U` (Size: **L**)
- **Exact proposed Lean statement**:
```lean
def TwoHandleRelPi1TransportLeaf (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → Inv2 X →
    ∀ (mode : Mode) (S : HandleSiteR2 X N mode), IsI3TwoHandle S →
      ∀ (O : Set (W U)), IsOpen O → IsCompact (closure O) →
        ∀ (Res : HandleResultR2 X N mode (fun _ : Fin 1 => S) O)
          {k : ℕ} (side : Fin k → Side) (p' q' : Fin k → W U) (lower : ∀ r, Path (p' r) (q' r)),
          (∀ r, Disjoint (range (lower r)) O) →
          GeneratesRelPi1 X side p' q' lower →
          GeneratesRelPi1 Res.tail side p' q' lower
```
- **Feeds**: Transports `GeneratesRelPi1` across every 2-handle batch, feeding `Inv3 Y` (`3 ≤ 3` clause of `InvUpTo 3 n Y`) at `cutCount = 0`.

---

## 4. Library Audit: `π₁` Effect of a 2-Handle Batch

**Explicit answer (verified across `integration` and `lead_unified_environment_r2/union_r2`)**:
- **No existing library theorem gives the `π₁` or `RelativePi1Zero` effect of an `H1.Handle.HandleResultR2` 2-handle batch (for either `.attach` or `.subtract`, `.interior` or `.mixed`).**
- Existing handle/cell `π₁` theorems in the repo (`HighIndexCellPi1.highCellAdjunctionLower_bijective`, `ThickHighHandlePi1.highHandleLower_bijective`, `ActualNativeHighHandlePi1.nativeUnionLower_pi1_bijective`) apply **only to index `k ≥ 3` cells/handles** attached to path-connected `CellAdjunctionSpace` / `Handle.AdjunctionSpace`, NOT to `k = 2` or `HandleResultR2`.
- **However, every algebraic-topology primitive needed to prove L6 ALREADY EXISTS in `union_r2`**:
  1. **Homotopy equivalence transfer**: `DifferentialGeometry.Topology.fundamentalGroupMulEquivOfHomotopyEquiv` / `fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv` (`DifferentialGeometry/Topology/FundamentalGroup/HomotopyEquiv`) — transfers `π₁` across `HandleResultR2.retract_core` (giving `Res.tail ≃ X ∪ ⋃ (S i).disk`, strata-preserving) and `HandleResultR2.retract_cocore` (giving `X ≃ Res.tail ∪ ⋃ (Res.cocore i).set`, strata-preserving).
  2. **Seifert–van Kampen pushout & surjectivity**: `DifferentialGeometry.Topology.VanKampen.fundamentalGroup_isPushout` (`VanKampen/Based`) + `Poincare4D.ComplementMeridians.openCover_surjective_and_kernel` (`VanKampenKernel`).
     - For **`mode = .attach`, `k = 2`, `.interior`**: attaching a 2-cell `D²` along `S¹` has open cover `U ≃ X`, `V = int D²` (contractible ⇒ `π₁(U ∩ V) → π₁(V) = 1` trivially surjective), so `π₁(X) → π₁(X ∪ D²)` is **surjective** (and `Res.tail ∩ V_s ≃ X ∩ V_s` since `D² ⊆ interiorStratum U`).
     - For **`mode = .attach`, `k = 2`, `.mixed s'`**: a half-2-disk `D²_+` strongly deformation retracts onto its `attachArc` `S¹_+`, so `X → X ∪ D²_+` is a **homotopy equivalence** (`π₁(X) ≅ π₁(Res.tail)`), while `X ∩ V_{s'} ⊆ Res.tail ∩ V_{s'}` (1-cell added) and `Res.tail ∩ V_{s''} ≃ X ∩ V_{s''}`.
  3. **Simply-connected overlap isomorphism (dual 3-cell cocores)**: `DifferentialGeometry.Topology.VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected` (`VanKampen/SimplyConnectedCover`) + `DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one` (`FundamentalGroup/Sphere`, proving `S²` is simply connected).
     - For **`mode = .subtract`, `k = 2`, `.interior`**: each cocore `(Res.cocore i).set` is a **3-disk `D³`** (`CD 2 = Disk 2 × ℝ`) in `interiorStratum U` attached along `S² ⊆ frontier Res.tail`. Since `int D³` and `S² × (0,1)` are simply connected, `π₁(Res.tail) → π₁(X)` is an **isomorphism** and `Res.tail ∩ V_s ≃ X ∩ V_s` (isomorphism on both sides).
     - For **`mode = .subtract`, `k = 2`, `.mixed s'`**: each cocore is a **3-disk `D³`** inside `sideSet U s'` attached along `S² ⊆ frontier Res.tail ∩ sideSet U s'`. Hence **both** `Res.tail → X` and `Res.tail ∩ V_{s'} → X ∩ V_{s'}` attach 3-cells along `S²`, inducing **isomorphisms** on `π₁(Res.tail) ≅ π₁(X)` and `π₁(Res.tail ∩ V_{s'}) ≅ π₁(X ∩ V_{s'})` (while `V_{s''}` is untouched).
     - Because both `π₁(Res.tail) → π₁(X)` and `π₁(Res.tail ∩ V_s) → π₁(X ∩ V_s)` are isomorphisms (and `π₀` is preserved by L5), any path in `Res.tail` decomposes in `X` via `GeneratesRelPi1 X`, its `X ∩ V_s` segments lift uniquely up to homotopy into `Res.tail ∩ V_s`, and injectivity of `π₁(Res.tail) → π₁(X)` lifts the homotopy into `Res.tail` — yielding `GeneratesRelPi1 Res.tail`.
  4. **Missing bridge**: packaging (1)–(3) for finite batches of `HandleResultR2` (handling arbitrary possibly-disconnected neat closed sets `X` via component restriction + `Inv2 X`, plus open collar neighborhoods of the attached cores/cocores inside `X ∪ ⋃ cores` / `Y ∪ ⋃ cocores`). That bridge IS Leaf L6 (`TwoHandleRelPi1TransportLeaf U`, size L).
