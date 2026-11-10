# Marked framed threading and same-track return contract

LEAD-CX-THREADING, 2026-11-11. **The original theorem is INCOMPLETE.** This package defines chosen data and open per-instance obligations and proves elementary composition/restriction only. It proves no Casson standardness, reembedding, actual tower existence, return tube existence, DET, Whitney move, cancellation or product.

All source-faithfulness statements below are **ARGUED** from the supplied files. The compilation/receipt table in HANDOFF.md identifies what is officially **COMPILED**. The presence of a defined proposition does not prove it. No external mathematical source was consulted.

Primary source F is `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`; numbered locations below are text-file lines and printed pages. Mathematical notation is normalized where the OCR is broken. Only the quoted source sentences are used for their stated content.

## Three-step pipeline and source ledger

| Step | Exact source sentence / location | Required output and current boundary |
|---|---|---|
| Whitney framing before step1 | p.438, F:3364–3371: a Whitney tower is a six-stage tower in the complement of an open tubular neighborhood, with its attaching core projecting to a Whitney circle. F:3372–3379 prescribes the framing and the vanishing linking/intersection condition. | An actual H3 producer must derive a specific attaching collar from the two sheets, not select an arbitrary zero twist by name. Our `FramedTower` takes that prescribed collar as data and fixes its full parametrization. The sheet-to-collar geometric producer is **missing**, named `WhitneyAttachmentFromSheets` below. |
| 1: controlled reembedding | p.393, F:1552–1558, Theorem5.1: “Given any (T6, ∂−T6) there are some S–B handle K and an imbedding of it” in the tower, with the same negative attaching region, frontier meeting the tower boundary only there, smoothness on the retained Casson handle and agreement of the first four spines. Preceding sentence F:1548–1551 says the result needs only a six-stage tower, not a full Casson handle. | A genuine infinitely extendable zero-framed open Casson handle in the **same** tower, with controlled closure and relative attachment. `OpenCassonPlacement F X` is only the retained-space placement/collar interface **after** this construction and the raw/corrected model comparison. It does not encode the S–B compactification, decay or spine theorem. |
| 2: open pair standardness | p.361, F:187–188, Theorem1.1: “Any Casson handle CH is homeomorphic as a pair to the standard open 2-handle”. F:189–190 says the proof uses Theorems8.1 and9.1. Addendum A, pp.361–362, F:215–218 supplies a pair homeomorphism “which is a diffeomorphism on a collar C” of the attaching region; F:225–226 explains that shrinking is away from that region. | A homeomorphism of the **entire open pair**, followed by a justified normalization/attaching-collar adjustment to match the prescribed Whitney framing. `RelativeOpenStandard P` requires equality on the whole specified open collar. This is an explicit consumer requirement, not asserted as an automatic consequence of a setwise pair homeomorphism for arbitrary P. |
| 3a: restrict to compact coordinates | p.438, F:3357–3363: six-stage towers contain topological handles whose cores are flat disks, extending to embedded disk × R², smooth near the boundary, with the prescribed section extending in the topological normal bundle. p.450, F:3875–3877: “Through each Whitney tower thread a topological 2-handle (by Theorems 5.1 and 1.1).” | `ChosenHandle F ρ hρ` retains the open extension and its restriction to a compact normal disk with `0 < ρ < normalRadius`. Agreement on the full collar fixes its normal coordinates. `chosenHandleOfModel` and `chosenHandleOfRelative` prove only this conditional composition/restriction. |
| 3b: return on the same tracks | p.450, F:3877–3882 explicitly includes both the pushed B towers in K± and the new X towers. F:3878–3880: “Now take these topological 2-handles and slide them along gradient lines of the Morse function back into the level in which their containing tower was first constructed.” F:3880–3882 says the new X towers are not moved and identifies the original N levels for the moved B towers. | `LocalMorseFlow R` retains one actual vector field and one local flow. `SameTrackTube R Φ` retains the same map/field, a genuine flow box, variable signed time, nonsingularity checked against the **same selected relative height Φ.height**, endpoint homeomorphism and protected-set avoidance. `ReturnedHandle F₀ F₁ C tube` is indexed by the chosen chart and tube; no return is constructed. |
| H5 consumer after this package | pp.450–451, F:3884–3886: the handle coordinates produce Whitney tricks giving an ambient topological isotopy of descending three-manifolds. F:3894–3901 uses the standard geometric delta pairing for topological cancellation. | The next package must use these exact returned charts and extend/taper its action in actual collars. Nothing here proves that move or that singleton transverse pairing. |

The H3 input already needs Lemma10.2, negligible unions and the framing hypotheses of Theorem10.1 (pp.438–439, F:3381–3405). Its existence is not a result of this package.

## Exact contracts in the new modules

`source/ThreadingChartTarget.lean` is the generic chart interface. Domains use the existing radii and existing open `CoreCassonTarget.StandardOpenHandle Q`; the **normal disk is open**. The compact domain has a freely chosen smaller radius ρ. It is deliberately not equated with the existing full-radius `Consumers.CompactHandle` marking.

- `FramedTower N Q`: the actual embedding `TowerIn N Q 5`, a positive radial collar cut strictly below the root base radius, an embedded prescribed collar, and exact agreement with the corrected root attaching map on the entire open attaching region. This is a relative framed-data input, not a theorem that every embedded model is a Whitney tower.
- `ChosenHandle F ρ hρ`: a chosen open handle embedding into N, its image in that tower, exact equality with **F.frame** on the collar, and a chosen closed compact restriction with the restriction equation. These are Type-level data, so later maps refer to the very same witnesses.
- `ModelCollarChart F`: an adequate **supplied** open model chart, with full collar agreement after embedding into N. It is stronger than bare `ModelTowerStandard Q 5` as a supplied relative-coordinate interface.
- `OpenCassonPlacement F X`: the actual retained Casson space X embedded in the finite tower, with chosen attaching map and collar lift whose image agrees with F.frame. The finite tower tree Q and the infinite Casson tree have **not** been identified. X may be a corrected/geometric model; comparison with a candidate subtype must be supplied separately.
- `OpenPairStandard P`: a setwise pair homeomorphism for that whole X. `RelativeOpenStandard P`: a **chosen** homeomorphism with full collar equality. The latter supplies the extra normalization/framing agreement required for this consumer.
- `openCassonPairToChartObligation P ρ hρ`: the explicitly **unproved per-instance** existence of that relative homeomorphism and its compatible chosen chart. No theorem asserts this obligation holds; no new axiom is introduced.
- `modelCollarTransportTarget`: a conditional existence statement taking an adequate model chart as an input. Its proof is elementary and does not manufacture the input.

`source/ThreadingReturnTarget.lean` binds all actual-level objects to `CappedCylinder U` for one `R : OriginalRealization U`.

- `ActualFramedTower R S Q`: a smooth four-dimensional level S in that actual W, the prescribed framed tower, and a smooth collar extension chart with smooth inverse. The actual compact relative Morse presentation and its sheet/framing producer remain outside this package.
- `LocalMorseFlow R`: one chosen field, one map, an open local domain, local flow laws, joint continuity on that domain and manifold integral-curve equations for that field. R does not by itself select a canonical field. A complete global flow is not required.
- `SameTrackTube`: a flow box on an open neighborhood in the chosen source level, an endpoint homeomorphism to an open neighborhood in the destination level, a continuous signed return time, full segment inclusion, equality to the selected Φ, smoothness of that relative height on the flow-box target, an explicit nonzero-field certificate there, nonzero derivative of the selected relative height Φ.height on the flow box, and full-time avoidance of the specified protected set. The relative height is retained in Φ; it need not equal R.function because compact triads may modify or invert the exhaustion. H2 must supply its actual comparison with R. The protected set is an **input** determined by the surrounding construction, not asserted to be empty. Zero duration accommodates an unmoved X tower. This is a single-tower local contract, not global infinite scheduling.
- `ReturnedHandle`: the source handle's compact image lies in that neighborhood; the chosen returned map is exactly the endpoint homeomorphism applied to that image, lies in the original target tower and matches the target prescribed collar on its compact restriction. The target tower may use a different collar cut. The whole original open normal disk need not fit in the flow box.
- `actualReturnObligation`: explicit unproved existence of the tube and its returned chart together. It does not infer a tube from a homeomorphism between abstract levels.

The only proved results in `ThreadingTransport` compose supplied embeddings/homeomorphisms, restrict to the smaller compact domain, preserve the chosen collar, derive its setwise attaching-pair condition, or read the start/end equations of a supplied return record. The end equation is proved for the **same Φ**, same source compact point and same duration; no fresh flow or chart is selected.

## Named missing definitions / producers

These names below are **specification names in prose**, not new Lean constants or axioms:

1. `WhitneyAttachmentFromSheets`: actual normally immersed sheets/complex main sections, paired opposite-sign points, their Whitney circle and shadow annulus, the prescribed Whitney normal framing, the tower complement and zero-linking condition, yielding the specific `FramedTower.frame`. The current library does not supply the whole record for the actual middle levels. A free collar datum is not certified as a Whitney framing merely by satisfying our coordinate equalities.
2. `ControlledSBPlacement`: Theorem5.1 on that actual six-stage geometric tower, including frontier control, smooth retained part, matching attaching region and first four spines. Its retained-space projection must give `OpenCassonPlacement` after the next comparison.
3. `GeometricCassonModelComparison`: compare the retained geometric Casson pair to the actual zero-framed infinite quotient (raw/corrected comparison where required), with a separate boundary normalization if its root radius/valence differs from the finite tower's. Do not set the infinite tree equal to Q.
4. `RelativeCollarNormalization`: pass from the proven open pair standardness with Addendum A to the particular extendable attaching parametrization and collar used by P. Full collar agreement is the consumer conclusion; arbitrary setwise pair data are not enough.
5. `OriginalMorseReturnTube`: actual nonsingular tracks for the chosen R-relative Morse construction, the original levels, specified protected sets, and compact chart neighborhoods, producing `SameTrackTube` and `ReturnedHandle`. The exact comparison of the selected relative Morse function/tracks with R remains an H2/H3 responsibility; our tube retains that selected height and its integral-curve equations on R's actual W, without imposing equality to R.function.

An eventual producer must discharge these geometric obligations; they are not silently packed into a universal theorem or inferred from the fact that the carriers are subsets of the same W.

## Closest existing Lean statements and separating gaps

The exact declaration bodies are transcribed below from their source files. They are not imports or new assertions. Only the CandidateTargets and TowerConsumer declarations are in this packet's compiled import closure. The ideal targets and adapter targets are source-inspected: their object modules are absent from the prepared LEAN_PATH, which was left unchanged.

| Existing declaration(s) | What they say / what is still missing for this contract |
|---|---|
| `CoreCassonTarget.candidate_cassonHandle_standard`, `CandidatePairStandard`, `CandidateMarkedStandard` | Correct retained open subtype and open normal disk; no-terminal-vertices hypothesis for the universal candidate target. PairStandard is setwise; MarkedStandard is pointwise on the attaching region. Neither by its statement gives our full collar equality, an actual placement in a six-stage tower, smooth sheet framing, geometric zero-framing comparison or return. These are unproved target definitions, not standardness theorems. |
| `Consumers.ModelTowerStandard Q 5`, `SixStageTarget Q` | A full-radius **compact** handle embedding into the six-layer model with exact corrected root solid-torus marking. No supplied smooth prescribed collar or particular actual sheets/return. Our smaller compact handle with open extension must not be relabeled as this exact full-radius target without a justified normalization/extension. |
| `Consumers.handleThrough_of_modelTowerStandard W` | Proved composition of that model compact embedding with W.e. It neither proves its premise nor supplies framing correspondence, full collar equality or same-track return. Our transport lemma follows the same elementary principle with richer supplied input. |
| `IdealDesign.idealHoleETarget`, `idealHoleCTarget`, `idealHoleMTarget`, `idealStepThreeTarget` | Quotient comparisons and star-like charts of ideal path-design hole images in compact-core quotients. No actual Casson space, tower placement, attaching map or standard handle. REPORT snapshot read for this package records E′ and C′ proved and M/Step3 still open; this is a source-report status, not an independent re-audit or a claim about another active worker. |
| `IdealDesign.idealAssemblyTarget` | Conditional relative near-homeomorphism of α₃ and α₃∘α₂∘α₁ on the ideal compact core, still taking Step3 star-like charts as a hypothesis. It does not cover the whole noncompact model, type III element, actual attaching pair, β map or this marked consumer. |
| `IdealAdapter.oneStepAdapterTarget` | Supported sign-dependent phase shear on one node, exact finite factorization and collar support. Not an infinite adapter, geometric reembedding or four-dimensional recognition. |
| `IdealAdapter.treePathDesignTarget`, `treeTubeAdapterTarget` | Tree/path correspondence and supported standard-to-ideal tube families on parameter space and the original root **boundary sphere**. Not a pointwise homeomorphism over all ends or a four-dimensional actual Casson handle. |
| `IdealAdapter.decompositionAdapterTarget` | Quotient homeomorphism of root boundary end-relations, exterior agreement, path correspondence and off-support identity. It explicitly is not an ambient extension over ends or a four-dimensional α statement. Additional actual α/β assembly and relative recognition are still needed. |

The adapter scope's HANDOFF phase2 reports `oneStepAdapter_holds`, `treePathDesign_holds` and an elementary standard-pasting helper officially complete; the infinite tree-tube and end-quotient targets are still separate obligations. This contract does not upgrade their target definitions into actual standardness suppliers.

## Verbatim existing declaration bodies

Context for all excerpts: names are inside the namespaces in the table, existing local variables/open declarations come from the linked source, and universe parameters are those of that source. Sources and sha256 values are recorded per excerpt. This is a reference appendix, not a second Lean target module.

### CandidateTargets.lean

Source: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean`

sha256: `55f1d5e7ab885818643bc2d81aa0154c799dd3493ac7e617c2529c1688167112`

CandidatePairStandard — source line 75:

```lean
def CandidatePairStandard (T : Tree) : Prop :=
  ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
    h '' range (attachingMap T) = range (standardAttachingMap T)
```

CandidateMarkedStandard — source line 81:

```lean
def CandidateMarkedStandard (T : Tree) : Prop :=
  ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
    ∀ a, h (attachingMap T a) = standardAttachingMap T a
```

candidate_cassonHandle_standard — source line 88:

```lean
def candidate_cassonHandle_standard : Prop :=
  ∀ T : Tree, NoTerminalVertices T → CandidatePairStandard T
```

### TowerConsumer.lean

Source: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/statements/TowerConsumer.lean`

sha256: `0f359c40100c5632630e7c6837d81e95d0fb5ac6cb2c0ab2c456d81795832243`

ModelTowerStandard — source line 82:

```lean
def ModelTowerStandard (m : ℕ) : Prop :=
  ∃ H : CassonDesignRealization.ArbitraryFinite.CompactHandle (rootKinks T) → Stage T m,
    IsClosedEmbedding H ∧ ∀ a, H (standardTorus (rootKinks T) a) = rootAttaching T m a
```

SixStageTarget — source line 90:

```lean
def SixStageTarget : Prop := ModelTowerStandard T 5
```

HandleThrough — source line 109:

```lean
def HandleThrough {T : LevelTree} {m : ℕ} (W : TowerIn N T m) : Prop :=
  ∃ H : CassonDesignRealization.ArbitraryFinite.CompactHandle (rootKinks T) → N,
    IsClosedEmbedding H ∧ range H ⊆ range W.e ∧
      ∀ a, H (standardTorus (rootKinks T) a) = W.e (rootAttaching T m a)
```

handleThrough_of_modelTowerStandard — source line 115:

```lean
theorem handleThrough_of_modelTowerStandard {T : LevelTree} {m : ℕ} (W : TowerIn N T m)
    (h : ModelTowerStandard T m) : HandleThrough W := by
  obtain ⟨H, hH, hatt⟩ := h
  refine ⟨W.e ∘ H, W.isClosedEmbedding.comp hH, range_comp_subset_range _ _, fun a => ?_⟩
  simp [Function.comp, hatt a]
```

### IdealStepThreeTarget.lean

Source: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealStepThreeTarget.lean`

sha256: `4674be04933f7e723fe8f6f0cab756401039846c318d01a39b74cb03a0206506`

idealHoleETarget — source line 49:

```lean
def idealHoleETarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ (e : List Bool), ∀ p ∈ P e,
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
    ∀ {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc), IsHoleCQuotient P θ e p qc →
      ∃ b' : Xc ≃ₜ X₂, ∀ x ∈ holeSet e p, b' (qc x) = α₂ (restrictPiece π coreK x)
```

idealHoleCTarget — source line 61:

```lean
def idealHoleCTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ (e : List Bool), ∀ p ∈ P e, ∃ Λ₀ : ℝ, 1 < Λ₀ ∧ ∀ lam₁ : ℝ, 1 < lam₁ → lam₁ < Λ₀ →
      ∀ {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc), IsHoleCQuotient P θ e p qc →
      ∀ {Xm : Type} [MetricSpace Xm] (qm : ↥coreK → Xm), IsHoleModQuotient P θ e p lam₁ qm →
        ∃ a' : Xc ≃ₜ Xm, a' '' (qc '' holeSet e p) = qm '' holeSet e p
```

idealHoleMTarget — source line 71:

```lean
def idealHoleMTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ (e : List Bool), ∀ p ∈ P e, ∃ Λ₀ : ℝ, 1 < Λ₀ ∧ ∀ lam₁ : ℝ, 1 < lam₁ → lam₁ < Λ₀ →
      ∀ {Xm : Type} [MetricSpace Xm] (qm : ↥coreK → Xm), IsHoleModQuotient P θ e p lam₁ qm →
        Nonempty (StarLikeChart (qm '' holeSet e p))
```

idealStepThreeTarget — source line 80:

```lean
def idealStepThreeTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
      ∀ (e : List Bool), ∀ p ∈ P e, Nonempty (StarLikeChart (holeImage π α₂ e p))
```

### IdealAssemblyTarget.lean

Source: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealAssemblyTarget.lean`

sha256: `7c4a68c631b0263d6877359d8e0eba476adb9b38fc9e637f3e605380b6331148`

idealAssemblyTarget — source line 44:

```lean
def idealAssemblyTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
    ∀ {Y : Type} [MetricSpace Y] (α₃ : X₂ → Y), IsHoleQuotient P π α₂ α₃ →
      (∀ e, ∀ p ∈ P e, Nonempty (StarLikeChart (holeImage π α₂ e p))) →
      ∀ A : Set ↥coreK, IsClosed A → ∀ m : ℕ, (∀ x ∈ A, (x : Ambient) ∉ stage4 P m) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ placedDisk p (θ e p)) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ closedHole e p) →
        NearHomeomorphismRel α₃ (α₂ '' (restrictPiece π coreK '' A)) ∧
        NearHomeomorphismRel (α₃ ∘ α₂ ∘ restrictPiece π coreK) A
```

### IdealOneStepAdapterTarget.lean

Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/source/IdealOneStepAdapterTarget.lean`

sha256: `a6cf9ee1617fa799b723f6118f5fbd6bb2c564ec7d052e72bc8b7f4115b85f7b`

oneStepAdapterTarget — source line 51:

```lean
def oneStepAdapterTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ (ℓ : ℂ → ℝ) (Ψ : TorusAmbient ≃ₜ TorusAmbient), IsOneStepAdapter sign ℓ Ψ
```

### IdealTreeAdapterTarget.lean

Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/source/IdealTreeAdapterTarget.lean`

sha256: `e8a44bc0fa417b865a65f846bc427402f8b858e2b16e3317a346878b07ad8ca9`

treePathDesignTarget — source line 71:

```lean
def treePathDesignTarget : Prop :=
  ∀ T : LevelTree,
    (∀ (d : ℕ) (w : Vertex T d), (vertexPath T d w).length = d) ∧
    (∀ d : ℕ, Injective (vertexPath T d)) ∧
    (∀ (d : ℕ) (w : Vertex T (0 + d)) (x : TorusAmbient),
      pathMap (vertexPath T (0 + d) w) x = relIdeal T 0 d w x) ∧
    IsPathDesign (treeDesign T) ∧
    (∀ e : List Bool, [] ∉ treeDesign T e)
```

treeTubeAdapterTarget — source line 100:

```lean
def treeTubeAdapterTarget : Prop :=
  ∀ T : LevelTree,
    ∃ F : SupportedFamily Parameters Parameters, IsParameterAdapter T F ∧
      ∃ R : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)),
        IsRootAdapter T R ∧
        ∀ (d : ℕ) (a : Parameters), R.G d (rootCoface T a) = rootCoface T (F.G d a)
```

### IdealDecompositionAdapterTarget.lean

Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/source/IdealDecompositionAdapterTarget.lean`

sha256: `b81396d134e5d94b5372c5b87b692c89bd96cef127da27bfdf1fe0d0c00d2c0d`

decompositionAdapterTarget — source line 26:

```lean
def decompositionAdapterTarget : Prop :=
  ∀ T : LevelTree,
    ∃ F : SupportedFamily (BoundarySphere (rootN T)) (BoundarySphere (rootN T)),
      IsRootAdapter T F ∧
      ∃ h : Quot (standardEndRel T) ≃ₜ Quot (idealEndRel T),
        (∀ x : F.extA, h (Quot.mk _ x.val) = Quot.mk _ (F.exteriorHomeomorph x).val) ∧
        (∀ x ∈ rootStdEnds T, ∃ y ∈ rootIdealEnds T,
          ∀ (d : ℕ) (w : Vertex T d), x ∈ rootStandardTube T d w ↔ y ∈ rootIdealTube T d w) ∧
        (∀ y ∈ rootIdealEnds T, ∃ x ∈ rootStdEnds T,
          ∀ (d : ℕ) (w : Vertex T d), x ∈ rootStandardTube T d w ↔ y ∈ rootIdealTube T d w) ∧
        (∀ x ∈ rootStdEnds T, ∀ y ∈ rootIdealEnds T,
          (∀ (d : ℕ) (w : Vertex T d), x ∈ rootStandardTube T d w ↔ y ∈ rootIdealTube T d w) →
          h (Quot.mk _ x) = Quot.mk _ y) ∧
        (∀ x : BoundarySphere (rootN T), x ∉ rootSupport T → h (Quot.mk _ x) = Quot.mk _ x)
```
