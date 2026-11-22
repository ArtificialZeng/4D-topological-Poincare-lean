# T3: Answers to Row 10 Open Design Questions (`DESIGN_QUESTIONS.md` Items 3–5)

References: Freedman (1982), `/Users/zeng/Lean4D-worktrees/integration/research/sources/freedman1982.txt` (`F:n` = line numbers), `R10FSourceChecks.lean`, `R10FLeaves.lean`, `RGCConsumers.lean`, `RGCBetaDirect.lean`, `R10FFrame.lean`.

---

## Question 3 — Frontier identity specification (`R10F.frontierIdentitySpecification`)

### What Freedman's text says
- **F:1854–1861 (pp. 400–401, Theorem 5.3)**: For branches `c, c'` agreeing in their first `n` base-3 digits, `K_{c'}` and `K_c` agree through `6(n + 1)` stages (the `+1` is built in because there is no branching at the base point `b` of `S`).
- **F:1862–1872 (p. 401, Addendum to Theorem 5.3)**:
  > `i_{c'}(Fr(K_{c'})) ∩ i_c(Fr(K_c)) = i_{c'}(T^{c'}_{6(n+1)}) - interior of attaching region of kinky handles of stage 6(n+1)+1 = i_c(T^c_{6(n+1)}) - interior of attaching region of kinky handles of stage 6(n+1)+1`
  (where `T^c_{6(n+1)}` denotes the frontier of the `6(n+1)`-stage tower `τ` of `K_c`, and F:1870–1872 proves the limit points `L_{c'}` of `Fr(K_{c'})` miss `Fr(K_c)` because for `c' < c` the defining sequence `β_k` eventually lies in the interior of a 6-stage tower inside `K_c`).
- **F:1985–1989 (p. 403)**: The collar compartments `y_k` are one-sided relative regular neighborhoods `N(Fr⁺ τ_e - ∂⁻ τ_{e'})` of length `k` vs `k+1`, glued to form `E = f(D) ⊂ K_Q` with `Frontier E = Frontier⁺ K_Q`.

### Analysis of current `R10FSourceChecks.lean:18–39`
- **Layer index `m = 6 * (n + 1) - 1`**: **CORRECT**. Because `PlacementContractR3.Stage T m` is 0-indexed (`Stage T 0` = 1 layer, `Stage T 5` = 6 layers), stage `m = 6 * (n + 1) - 1` is the exact `6(n + 1)`-layer common tower (`m + 1 = 6(n + 1)` is the first diverging layer).
- **Side of attaching faces (`nextOpenPorts T m`)**: `fullParameter (childCount T m a)` maps `OpenTorus` (`S¹ × openBall(0, normalRadius)`), which is the **open** interior of the attaching solid tori on the final layer `m`, leaving the closed rim `S¹ × S¹` (`‖normal‖ = normalRadius`) retained — matching Freedman's "minus interior of attaching region" (F:1868–1869).
- **Subtle defect in `finitePositiveTrace` (`R10FSourceChecks.lean:26–27`)**:
  `finitePositiveTrace D m` is currently written as `finiteInKR4 D m '' ((finiteInKR4 D m)⁻¹' D.positiveFrontier \ nextOpenPorts T m)`.
  Inspecting `SBDefiningData.positiveFrontier` (`D.q '' ({x | ‖x.2‖ = normalRadius} ∪ D.limitSet)`) and `SBDefiningData.finiteModel m : Stage T m ≃ₜ {x | x ∉ ⋃ v, interior (D.region m v)}`:
  - `finiteInKR4 D m` misses `D.q '' D.limitSet` (`explicit_finiteInKR4_mem_regular`), so `(finiteInKR4 D m)⁻¹' D.positiveFrontier` consists only of points of `Stage T m` whose `finiteModel m` image has `‖x.2‖ = normalRadius` (the outer normal rim of `FullHandle T`, NOT the inner frontier `⋃ v, frontier (D.region m v)` where stage `m+1` kinky handles attach unless `region m v` meets `‖x.2‖ = normalRadius`!).
  - If `nextOpenPorts T m` is embedded in `D.K` into `D.Retained` (the interior of stage `m+1`, off `D.positiveFrontier`), then subtracting `nextOpenPorts T m` from `(finiteInKR4 D m)⁻¹' D.positiveFrontier` is redundant, whereas **any point of `∂(nextOpenPorts T m)` whose `finiteModel m` image lies on `frontier (D.region m v)` with `‖x.2‖ < normalRadius` is NOT in `(finiteInKR4 D m)⁻¹' D.positiveFrontier`**!
  - Conversely, points in `A.intoK c '' (A.branchData c).positiveFrontier ∩ A.intoK d '' (A.branchData d).positiveFrontier` MUST lie in `D.positiveFrontier` of both `branchData c` and `branchData d`. Since `finite_coherent` keeps `Stage T m` fixed across all stages `≥ m`, points of `Stage T m` that survive in `(branchData c).positiveFrontier` are **literally** `(finiteInKR4 (branchData c) m)⁻¹' (branchData c).positiveFrontier` — and those AUTOMATICALLY avoid `nextOpenPorts (branchTree c) m` (because stage `m+1` attaches over `nextOpenPorts`, pushing its interior into `Retained`), PROVIDED the attaching region's interior is mapped off `positiveFrontier`!

### Recommendation & exact statement change
1. **Confirm** `m = 6 * (n + 1) - 1` and the open attaching interior `nextOpenPorts` (retaining the rim `‖normal‖ = normalRadius`).
2. **Keep** `GeometricAssociationR4.frontier_overlap_control` (`RGCConsumers.lean:200–203`) as the assembly leaf; keep `frontierIdentitySpecification` as a **separate** source-level check, refined by adding the explicit verification that `nextOpenPorts (branchTree c) m` is disjoint from `(finiteInKR4 (branchData c) m)⁻¹' (branchData c).positiveFrontier` (equivalently, replace `finitePositiveTrace` by the clean intrinsic trace `stagePositiveTrace T m := physicalPositiveFrontier T m \ nextOpenPorts T m` once `physicalPositiveFrontier` is defined on `Stage T m`, and assert `stagePositiveTrace (branchTree c) m = (finiteInKR4 (branchData c) m)⁻¹' (branchData c).positiveFrontier`).
3. **False/vacuous check**: As currently written, `frontierIdentitySpecification` is **not vacuous**, and is **NOT false** if `finiteModel m` maps `physicalPositiveFrontier T m \ nextOpenPorts T m` onto `{‖x.2‖ = normalRadius} \ ⋃ v, interior (region m v)` (which is how `ActualStableStage` builds `finiteModel`). However, if `nextOpenPorts` is instead placed on `frontier (region m v)` with `‖x.2‖ < normalRadius`, then `meet` can contain rim points missed by `{‖x.2‖ = normalRadius}`, which would make the strict equality `=` **FALSE** while `⊆` (`frontier_overlap_control`) remains true! Verify `nextOpenPorts ∩ (finiteInKR4⁻¹' positiveFrontier) = ∅` before promoting `=` to a mandatory leaf.

---

## Question 4 — Closed-handle quotient and seam relation at the missing normal rim (`R10F.compactExtensionSpecification`)

### What Freedman's text says
- **F:1873–1877 (p. 401)**: The design `D(S(Q))` is a quotient space of a closed subset `A` of the **closed** standard 2-handle `H = (D² × D², ∂D² × D²)`, with radial coordinate `r ∈ [0, 1]` on a collar of `∂D²` in the second factor (`S_1 = ∂D²`, corresponding to `‖x.2‖ = 4` in `closedDesignCarrier S`).
- **F:1883–1901, 1915–1917, 1954–1957 (pp. 401–403)**: Every `c ∈ C.S. ⊆ [0, 1]` — **INCLUDING `c = 1` (`0.222…`)**, which sits on the outer normal rim `D' × S_1 = D' × ∂D²` — has its own Whitehead continuum decomposition `Wh_c ⊂ D' × S_c`. `X_n` is a countable 4D defining sequence whose infinite intersection `⋂_{n=1}^∞ X_n = ⋃_{c ∈ C.S.} Wh_c` (F:1899–1901). `D(S(Q)) = A / Wh_S` where `Wh_S` consists of the components of `⋂ X_n` (F:1917, F:1954), and `Fr⁺(D)` is the quotient image of `D² × ∂D²` (F:1956–1957).
- **F:2024–2025 (p. 405)**: Only in §6 does Freedman delete the normal rim `D² × ∂D²` to form `A° = A - D² × ∂D²` and `Φ = D - Fr⁺(D) = A° / Wh`, which is what `ActualAlphaDesign.DesignSpace` currently formalizes (`designWhGen`, defined via `IdealDesign.SameStagePiece (pathDesignOf S) n`).

### Recommendation & exact statement change
- **DO NOT** accept an arbitrary `ClosedDesignModel` parameter or the trivial (equality) relation on `rim = {x ∈ closedDesignCarrier S | ‖x.2‖ = 4}`:
  - Under the trivial relation on `rim`, `Quotient C.seam` does **NOT** collapse the Whitehead continuum components `Wh_{c=1}` on `D' × S_1`, whereas `M.B.design ⊇ D.positiveFrontier = D.q '' ({‖x.2‖ = normalRadius} ∪ D.limitSet)` **DOES** collapse each component of `D.limitSet` to a single point via `D.q`! Thus `compactExtensionSpecification` with trivial `rim` relation is **FALSE** (no homeomorphism `e : Quotient C.seam ≃ₜ M.B.design` sending `rim` onto `D.positiveFrontier` can exist unless `Wh_{c=1}` is collapsed on `rim`).
  - Conversely, allowing an arbitrary unconstrained `C : ClosedDesignModel` would let a worker cheat by pulling back `M.B.design`'s own topology/equivalence relation (circular, as `DESIGN_QUESTIONS.md` #4 already warns).
- **Exact statement change**: Define ONE canonical, non-circular closed seam relation directly from `IdealDesign.SameStagePiece`:
  1. Extend `ActualAlphaDesign.designChart` from `IdealHandleModel.Handle` (`‖z.2‖ < 4`) to the closed bidisk `closedBall (0:ℂ) 4 × closedBall (0:ℂ) 4` (`‖z.2‖ ≤ 4`, sending radial coordinate `c = 1` to `‖z.2‖ = 4`).
  2. Define `closedDesignWhGen (S : CantorTreeCode) (a b : closedDesignCarrier S) : Prop` by the EXACT formula of `designWhGen` (`∃ X Y, (∀ n, IdealDesign.SameStagePiece (pathDesignOf S) n X Y) ∧ a.val = closedDesignChart X ∧ b.val = closedDesignChart Y`) — note that because `SameStagePiece` respects the radial Cantor slice `c`, `rim` (`c = 1`) is **automatically saturated and disjoint** from `designCarrier S` (`c < 1`), and on `rim` it collapses precisely `Wh_{c=1}`!
  3. Define `canonicalClosedDesignModel (S : CantorTreeCode) : ClosedDesignModel S` using `Setoid.ker` / `Relation.EqvGen (closedDesignWhGen S)` and instantiate `compactExtensionSpecification M (canonicalClosedDesignModel O.readout)` as a fixed statement (no existential `ClosedDesignModel` parameter).
- **False/vacuous check**: Using `canonicalClosedDesignModel` avoids both traps: (i) not circular (independent of `M.B.design`), (ii) not false at `rim` (collapses `Wh_{c=1}` matching `D.q '' D.limitSet`), and (iii) not vacuous (`closedDesignCarrier_compact` and `closedDesignCarrier_nonempty` are already proved in `R10FSourceChecks.lean:50-65`). Also note **BranchBindingR4** (`RGCConsumers.lean:275–285`): verify that `frontierSlice O.readout (fun _ => true) = ∅` (since `DesignSpace` has `‖x.2‖ < 4`); if it were nonempty, `BranchBindingR4.slice_retained` would clash with `G.top_onto` at `c = fun _ => true`!

---

## Question 5 — Source/target route for the relative sphere stage (`R10F.SphereChoice`, B6.SOURCE & B6.TARGET)

### What Freedman's text says
- **F:2301–2309 (p. 412, §6/§7 bridge to §9)**:
  > "By **Theorem 2.1**, `CH \ ∂⁻ CH` is homeomorphic (actually diffeomorphic) to `ℝ⁴`. By **Theorem 8.3** [Edwards's α-shrinking], `CH/{gaps⁺} \ ∂⁻(CH/{gaps⁺})` is also homeomorphic to `ℝ⁴`. Consider the proper map of pairs `β : CH → CH/{gaps⁺}`. Compose with the homeomorphism given by Theorem 8.3 to obtain a map of pairs `β : CH → H`. Since `W ∩ {gaps⁺} = ∅`, `β|_W` is a homeomorphism and `β⁻¹ β(W) = W`. Delete the attaching regions and form the 1-point compactifications (`∪ ∞`) of both domain and range. From `β` we obtain a map `f : S⁴ → S⁴` between the 1-point compactifications of spaces homeomorphic to `ℝ⁴`."
- **F:2310–2346 (pp. 412–413)**: Verifies `f` satisfies **Theorem 9.1 (F:3123–3125, §9)**: `{gaps⁺}` is countable-null (from §5 diameter control + upper-diagonal blocks `B_{k-1,k}`), `Sing(β) ⊆ Sing(α)` is nowhere dense (at each radial level `r ∈ C.S.⁻`, `D*(α)` is 1-dimensional in a 3-manifold), and `C = (collar ∪ ∞)` is closed and disjoint from `Sing(f)`. Then Corollary 7.1 yields `h : S⁴ → S⁴` agreeing with `f` on `C` (fixing `∞`), whose restriction to `CH \ ∂⁻ CH → H \ ∂⁻ H` extends by `β` on `∂⁻ CH` to a homeomorphism of pairs.

### Recommendation & exact statement change
1. **B6.SOURCE (`OnePoint B.Interior ≃ₜ DiagramSphere`)**: **Port Freedman Theorem 2.1 (`int(CH) ≃ₜ ℝ⁴`, F:2301)** directly onto `B.Interior = {x : D.Retained | x.val ∉ range D.openAttaching}` (for `D = ActualStableStage.definingData T hT`), and compose with `OnePoint ℝ⁴ ≃ₜ DiagramSphere` (stereographic compactification, already available via `stereo` in `R10FCapped.lean:87–91`).
   - Do **NOT** try to prove `OnePoint B.Interior ≃ₜ DiagramSphere` for an arbitrary `SBDefiningData T` without `DefinesActual` (or without the finite-stage 4-ball exhaustion property of `ActualStableStage`), because an abstract `SBDefiningData` only gives `FullHandle \ (‖x.2‖ = R ∪ limitSet)` where an arbitrary nested `region` family could have non-Euclidean interior! Notice `R10FLeaves.lean:26` ALREADY includes `DefinesActual source.defining`, which pins `D` to `ActualStableStage.definingData`, making Theorem 2.1 applicable!
2. **B6.TARGET (`B.SphereQuotient ≃ₜ DiagramSphere`)**: **Derive it via the MARKED α-RANGE EQUATION (Freedman Theorem 8.3, F:2302–2305) — NOT by a direct quotient comparison!**
   - This is ALREADY nearly free in the current codebase:
     - `ActualAlphaDesign.actualAlphaRecognition_holds` (already compiled and called at `R10FFrame.lean:73`) supplies a homeomorphism `a : IdealHandleModel.Handle ≃ₜ Y` agreeing with `M.qA` on `protectedCollar` (using any constant majorant `η = 1`).
     - Since `FullCollarBinding` maps `OpenAttachingRegion` into `protectedCollar` (`nu_root` puts `‖z.1‖ = 4`) and commutes with `M.r ∘ M.B.q` (`FullCollarBinding.collar_commutes`), `M.r.symm ∘ a` sends `∂D² × int D²` onto `B.q '' B.negativeFace` and restricts to a homeomorphism `int(Handle) = ball(0,4) × ball(0,4) ≃ₜ B.q '' B.Interior`!
     - Under `L.betaProper` + `L.betaSeparation` (`BetaInteriorGeometryR4`), `B.SphereQuotient` is the one-point compactification of `B.q '' B.Interior` (since `B.sphereQ` has `{∞}` as a singleton fiber by `sphere_infty_singleton` and induces a homeomorphism `B.SphereQuotient \ {sphereQ ∞} ≃ₜ B.q '' B.Interior` by `quotient_homeomorph`, `R10FCapped.lean:84`).
     - Composing with `int(Handle) ≃ₜ ℝ⁴` and `OnePoint ℝ⁴ ≃ₜ DiagramSphere` yields `B.SphereQuotient ≃ₜ DiagramSphere` **WITH ZERO NEW GEOMETRIC AXIOMS**!
   - **Exact statement change**: Replace `Leaves.sphere : SphereChoice design.meeting.B` with a two-part split:
     - Keep **B6.SOURCE** (`OnePoint B.Interior ≃ₜ DiagramSphere`) as a genuine open leaf (Theorem 2.1 on `ActualStableStage.definingData`);
     - **Prove B6.TARGET (`B.SphereQuotient ≃ₜ DiagramSphere`) as a compiled lemma** from `actualAlphaRecognition_holds` + `FullCollarBinding` + `BetaInteriorGeometryR4`, removing it from the open-leaf count;
     - State **B8** (`SphereControlOn B source target_of_alpha`) explicitly on that canonical α-induced target chart so workers immediately get `Sing(β) ⊆ Sing(α)` (F:2316) in the SAME `DiagramSphere` coordinates!
3. **False/vacuous check**:
   - Porting B6.SOURCE for arbitrary `SBDefiningData` without `DefinesActual` would be **too general / potentially false**; restricting to `DefinesActual` (already in `SourceChoice`) keeps it sound and non-vacuous (`R10FSanity.actualRetainedSeed`).
   - Deriving B6.TARGET from `actualAlphaRecognition_holds` cannot introduce vacuity or falsity — it eliminates a redundant open leaf and aligns `B.SphereQuotient` with `M.qA` so B8 (`IsNowhereDense (SingularValues …)`) can directly reuse `Sing(α)` bounds (F:2316–2338).
