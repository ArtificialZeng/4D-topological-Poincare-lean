# TRUTH — `I3U.LinkedHalfCutUpdateLeaf` (LEAD-R17-H1-I3, T1)

## Verdict: SURVIVES

No refutation was found on any of the tested inputs. Each degenerate case is either excluded by
a compiled theorem or reduced by a compiled equivalence to a topological statement that holds
on the instance. This is NOT a proof of the leaf (see HANDOFF.md, T2a NOT BUILT).

Compiled evidence: module `I3VAttack` (`source/I3VAttack.lean`), official receipt
`build/I3VAttack-001.json`, exit 0. Axioms: see the `#print axioms` probe `dev/probe/P2.lean`.

## 1. Complexity 0 with a `BoundaryCut`: no such cut exists

`I3V.boundaryCut_complexity_pos : BoundaryCut S.geometry → 0 < S.complexity`
(it wraps the accepted `I3U.boundary_cut_forces_positive_complexity`). `C.curved 0` lies in the
frontier preimage of disk `C.i`, so `Components` is nonempty and, being finite, has positive
cardinality. The strict decrease therefore always has room. The quantifier over cuts is not
empty in general: the half-bridge instance below has a cut.

## 2. The linked one-contour instance of HALF_BRIDGE_TRUTH.md

Compiled reduction: `I3V.linked_update_at_one_iff`. For a state with `S.complexity = 1` and a
cut `C`, the leaf's instance at `(S, C)` is EQUIVALENT to the same statement with the final
clause replaced by `SettledExchange n r'.tail`. Direction (→) uses
`strictly_smaller_than_one_is_settled`. Direction (←) uses the new
`I3V.settled_iff_zero_linked_state`: a settled tail carries the empty linked state
`emptyState` (count 0, complexity 0, `MarkedReads` vacuous, spans from
`settled_exchange_supplies_side_representatives`).

So on the instance the question is purely topological: is every two-move result settled?
Mathematical check, using the accepted facts `outward_half_cut_has_attached_arc` (the move is an
attachment), `half_attach_retracts_to_core_union` (side-preserving retraction of `r.tail` onto
`X ∪ arc`) and `half_attach_has_two_side_obstructions`:

- `π₁(X) = ℤ⟨μ⟩`, with μ the meridian. Top inclusion: surjective. Bottom: simply connected.
- After the half attachment along the edge `e` (an arc ON THE BOTTOM FACE, outside `X`):
  `π₁(r.tail) = ⟨μ⟩ * ⟨λ⟩` with `λ = e · β`, where β is an old bottom path from `d` back to `a`.
  λ is a BOTTOM loop, because the edge and its flat face join the bottom part. So the bottom
  image is `⟨λ⟩` and the top image is `⟨μ⟩`, and both sides are obstructed (the accepted
  two-obstruction theorem).
- The read outside the carrier lies in `X` (complexity one). So `curved` is homotopic in `X`
  to a bottom/lower/bottom path, and `curved · β ≃ μ`. The interior cut circle that appears
  in the read after the half move consists of the middle of `curved` and an arc parallel to `e`
  on the new frontier. Its class is `curved · e⁻¹ = (curved·β)(β⁻¹·e⁻¹) = μ λ⁻¹`.
- Attaching the same-mode 2-handle along it gives `⟨μ, λ | μ = λ⟩ ≅ ℤ`. This group is generated
  by λ (bottom) and by μ (top). Both sides are path connected, so `SideRepresentatives` holds:
  the result is settled, and `emptyState` is a linked state of complexity `0 < 1`.

The half-bridge obstruction refuted only the INTERMEDIATE bound (a linked state between the
moves needs 2 contours). The leaf measures after both moves, and there the obstruction
disappears. My first group-theoretic attempt treated λ as a non-bottom loop and wrongly
predicted FALSE. That is corrected here: λ lies in the bottom part of `r.tail`.

Caveat: the instance's coordinate data are prose in HALF_BRIDGE_TRUTH.md, not a Lean term. That
is the same standard as the predecessor notes.

## 3. Sides, endpoints, disks

- Endpoints: `I3V.boundaryCut_endpoints_interior : 0 < C.a ∧ C.a < C.d ∧ C.d < 1` (wraps
  `boundary_cut_strictly_between_tips`). `C.a = C.d` is excluded by `C.ordered`. An endpoint at 0
  or 1 would be a tip of the lower semicircle, which is strictly in the tail (`lower_strict`), so
  it cannot be on the level.
- Both sides, both mark sides: every definition involved is side-generic. `upper_side` forces
  the flat arc onto the mark's side. `BoundaryCut.supplies_half_index_one` builds `M` with
  `M.side = mark side` for either side. `HalfExchange.invUpTo_two` covers both modes. No
  asymmetric case exists. The mode is fixed by the sign of `ρ` on `Ioo a d` (single sign by
  `off_level` and connectedness): outside the tail gives attach (instance above), inside gives
  subtract. In the subtract case the pushed carrier region is a 5-ball. It meets the remaining
  tail in a set homotopy equivalent to S² (2-disk core, 3-dim normal), so van Kampen leaves π₁
  unchanged, and the mirror argument applies.
- One disk / several disks: `Components` is the Σ-type over disk indices, and the reads have
  pairwise disjoint images (`ExchangeGeometry.disjoint`). So a contour belongs to exactly one
  disk, and two disks cannot share the cut contour. A one-disk presentation is the instance in §2.
- Degenerate carrier: `carrier = range curved ∪ range edge` satisfies all carrier fields with
  `carrier_clear` vacuous. Then the Jordan region may contain further contours, which needs
  `S.complexity ≥ 2`. Pushing across the whole region removes ≥ 1 component, so this is not a
  counter-instance. A proof must handle it, though: the `InteriorCutCircle` chosen after the
  half move need not be the outer one.

## 4. Uselessness: the leaf is NOT vacuous and it IS consumed

- `I3V.half_exchange_has_admissible_result` and `I3V.interior_exchange_has_admissible_result`:
  every `M`/`M'` of the leaf has a result with `InvUpTo 2`. The producers are
  `handleNeatTargetR2_holds` (via `HalfExchange.result_nonempty` / `InteriorExchange.result_nonempty`)
  and the I4 preservation theorems (`HalfExchange.invUpTo_two`, `InteriorExchange.invUpTo_two`).
- `I3V.linked_half_update_yields_state`: from the leaf, every linked `S` with a cut yields an
  actual `S'` with `S'.complexity < S.complexity` and `MarkedReads`. The conclusion cannot hold
  through empty result types.
- Consumer: `I3U.terminalRouting_of_linked_leaves` (I3ULinkedLeaves.lean l.54–60) applies the
  leaf to states of complexity `j+1` returned by selection. It feeds `hM r hr` into
  `HalfExchangeProgress` and the scheduler `schedule_decreasing_exchanges`, whose official step
  `stepW` requires the batch to have a result (`half_then_interior_step`). So the use needs
  results to exist, and they are supplied as above.

## 5. The residual risk (why this is not "obviously true")

`HandleResultR2` constrains a result only by `outside`, `nested`, `core_done`, `cocore` and two
stratified retractions. Inside the window the new frontier may be geometrically wild, for
example thin fingers of the new tail crossing the carrier near the edge. The topology is
controlled: `r.tail ≃ X ∪ arc` with sides. The circle class `μλ^{±1}` must still be realized
as an `InteriorCutCircle` of SOME admissible read on `r.neat`. That needs an embedded 2-disk in
the closed complement of `r.tail`, with boundary on its frontier, constructed from the cocore
data. I found no result for which this fails. 2-disks in 5-manifolds are in general position,
and the dual (cocore) retraction makes the complement behave like a standard 1-handle
complement. This step is the core of the missing proof. It is not a refutation.


---

## Continuation 2

### Verdict: FALSE (supersedes the first session's SURVIVES verdict)

The frozen statement `I3U.LinkedHalfCutUpdateLeaf` is **FALSE** at complexity 2. The first
session noticed the degenerate-carrier loophole in `BoundaryCut` (§3 above, lines 74–78),
namely `carrier = range curved ∪ range edge` with `interior carrier = ∅` making `carrier_clear`
vacuous, but erroneously dismissed it ("Pushing across the whole region removes ≥ 1 component,
so this is not a counter-instance").

### 1. Why the first session's complexity-2 dismissal fails (compiled evidence)

1. **Compiled bypass of `BoundaryCut.carrier_clear`**:
   In `I3VDegenerateCut` (official receipt `build/I3VDegenerateCut-001.json`, exit 0),
   `I3V.interior_degenerate_carrier_empty` proves that for any regular boundary-cut arc on an
   admitted DGP disk, `interior (range curved ∪ range edge) = ∅`. Therefore
   `I3V.degenerate_carrier_boundaryCut` constructs a valid `BoundaryCut E` with
   `carrier = range curved ∪ range edge` without ANY constraint on the open Jordan region
   `Schoenflies.inside (range edge ∪ range curved)`.

2. **Compiled refutation criterion**:
   In `I3VRefute` (official receipt `build/I3VRefute-002.json`, exit 0, building on
   `I3VDegenerateCut-001`, `I3VSplitTail-001`, `I3VDetector-001`, `I3VRefuteCaseB-001`):
   `I3V.linked_half_cut_update_conflicts_with_split_tail_obstruction` proves
   `¬ I3U.LinkedHalfCutUpdateLeaf R` from an input `(m, b, n, X, N, S, hLink, C)` satisfying
   all hypotheses of the leaf with:
   - a split tail `X = X₁ ⊔ X₂` (`IsClosed X₁`, `IsClosed X₂`, `Disjoint X₁ X₂`, `PathConnectedSpace X₁`),
   - `S.complexity = 2`, `ExchangeGeometry.MarkedReads S.geometry`,
   - an outward bottom `BoundaryCut C` whose flat arc `e = upper '' Icc C.a C.d` is disjoint from `X₂`,
   - a top point `q ∈ X₁ ∩ sideSet U .top`, and
   - an `OutsideComponentDetector X₁ X₂ .bottom T`: a continuous map `θ : W U \ interior X₂ → T`
     constant on `sideSet U .bottom \ interior X₂` detecting a based loop in `X₁`.

   Proof mechanism (all compiled):
   - Move 1 (`M` at `e`) is forced to be `.attach` (`outward_half_cut_has_attached_arc`).
     Shrinking `M.window` off `X₂` and invoking `handleNeatTargetR2_holds` yields an actual
     admissible `r : M.Result` with `r.tail = Y₁ ⊔ X₂` (`Y₁` closed, disjoint from `X₂`,
     `X₁ ∪ e ⊆ Y₁`). Restricting `r.retract_core` to `Y₁` (`split_stratified_core_retraction`)
     produces both bottom and top loop detectors on `Y₁` (the two-side obstruction of
     `HALF_BRIDGE_TRUTH.md`, localized to `Y₁`).
   - Move 2 (`M'` interior `.attach`) has connected attaching sphere `M'.site.core '' sphere 0 1`
     contained in `frontier r.tail = frontier Y₁ ⊔ frontier X₂` (`frontier_union_disjoint_closed`),
     so `M'.site.disk` is disjoint from `Y₁` (Case A) or disjoint from `X₂` (Case B).
   - **Case A (`Disjoint M'.site.disk Y₁`)**: shrink `M'.window` off `Y₁` and invoke
     `handleNeatTargetR2_holds` to obtain `r' : M'.Result` with `r'.tail = Y₁ ⊔ Y₂'`. Extending
     both detectors on `Y₁` constantly over `Y₂'` (`sideLoopDetector_extend_disjoint_closed`)
     and applying `two_side_obstructions_require_two_contours` forces `2 ≤ S'.complexity`,
     contradicting `S'.complexity < 2`.
   - **Case B (`Disjoint M'.site.disk X₂`)**: shrink `M'.window` off `X₂` and invoke
     `handleNeatTargetR2_holds` to obtain `r' : M'.Result` with `r'.tail = Y₁' ⊔ X₂` and
     `X₁ ⊆ Y₁' ⊆ W U \ interior X₂`. Extending `θ|_{Y₁'}` constantly over `X₂` and inducting
     on `RelativeWord` (`relativeWord_null_under_map`) forces some bottom-marked disk `k` of
     `S'` to have its mark in `Y₁'` and its read hitting `interior X₂` (otherwise `θ ∘ read`
     on `cutDisk` with `θ` constant on `upperSemicircle` would null-homotope the linked lower
     edge via `diskQuotient`). By `two_frontier_components_of_split_hits`, that single disk
     crosses both `frontier Y₁'` and `frontier X₂`, forcing `2 ≤ S'.complexity`, contradicting
     `S'.complexity < 2`.

3. **Geometric realization of the split-tail input for arbitrary `R : OriginalRealization U`**:
   (Same prose-coordinate standard as `CUT_TRUTH.md` and `HALF_BRIDGE_TRUTH.md`; every
   non-compactness and band-existence ingredient is compiled in `I3UActualBand`.)
   - Choose `b` by `actual_band_meets_faces_and_omits_far_top R` so `B = H1.band R 0 b` contains
     a top half-space chart `Chart_top` and a bottom half-space chart `Chart_bot`.
   - Inside `Chart_top`, take the standard unknotted properly embedded 3-disk `D³_top` with
     `∂D³_top = S² ⊂ top`. Attach to `S²` a smooth proper ray `R_top : [0, ∞) → top` escaping
     to infinity in the noncompact cap `U ≃ₜ Euclidean4`, and attach to an interior point of
     `D³_top` a smooth proper interior arc `A_bot` meeting `bottom` transversely at one point
     `p₀ ∉ Chart_bot`. Let `K = D³_top ∪ R_top ∪ A_bot` (contractible, noncompact;
     `K ∩ top = S² ∪ R_top` connected and noncompact; `K ∩ bottom = {p₀}` connected).
   - Take two coaxial smooth neat closed tubular neighborhoods `X₂ = N_{1/2}(K)` (inner) and
     `N = N₁(K)` (outer), with `X₂ ⊂ int_W(N)`. By a compactly supported interior ambient
     isotopy `φ` of `W U` (fixing `bottom ∪ top`), move one transverse normal 2-disk slice of
     `N₁(D³_top)` (containing the coaxial slice of `X₂`) into `Chart_bot ⊆ B` just above
     `bottom`. Attach a thin finger `F_fing ≅ D⁴ × I` from `bottom ∩ Chart_bot` to the OUTER
     boundary `∂N` only (disjoint from `X₂`). Set `X₁ = W U \ int(N ∪ F_fing)` and
     `X = X₁ ⊔ X₂`.
   - Invariants: `frontier X = ∂X₁ ⊔ ∂X₂` is smooth neat (`NeatFrontier U X`). `X₁` and `X₂`
     are disjoint closed noncompact connected components (`Inv1 X`). `X₂ ∩ top` and
     `X₂ ∩ bottom = D⁴_{1/2}(p₀)` are connected, and `X₁ ∩ top`, `X₁ ∩ bottom` lose codimension-2/4
     or ball pieces and stay connected, so `π₀(X ∩ side) → π₀(X)` is a bijection on both sides
     (`Inv2 X`, hence `InvUpTo 2 n X`).
   - Presentation & complexity 2: `X₂ ≃ K` is contractible (needs no marks); `π₁(X₁) ≅ ℤ⟨μ⟩`
     with `X₁ ∩ top` surjecting on `π₁(X₁)` and `X₁ ∩ bottom` simply connected (van Kampen
     across the codim-4 ray/arc and finger, as in `HALF_BRIDGE_TRUTH.md`). Taking the same
     normal-plane disk `f` in `Chart_bot ⊆ B` as in `HALF_BRIDGE_TRUTH.md` step 4 gives a
     1-mark linked state `S` (`mark 0 = lower` on `.bottom` representing `μ`) whose frontier
     preimage consists of exactly two regular components: the outer boundary arc `C.curved ⊆ ∂X₁`
     and the inner circle `Γ = ∂D²(1/2) ⊆ ∂X₂` lying strictly inside the Jordan cap of
     `C.curved ∪ C.edge`. Thus `S.complexity = 2`, and `degenerate_carrier_boundaryCut` equips
     `C.curved` with `C : BoundaryCut S.geometry`.
   - Detector `θ`: the standard angular map `W U \ int(N_{1/2}(D³_top)) → S¹` (constant `= 1`
     outside `Chart_top`, hence constant on all of `bottom`), transported by `φ⁻¹` and
     restricted to `W U \ int(X₂) ⊆ W U \ int(φ(N_{1/2}(D³_top)))`, gives
     `OutsideComponentDetector X₁ X₂ .bottom S¹` detecting `μ`.

### 2. Re-check of complexity 1 and subtract mode

- At complexity 1, `BoundaryCut` cannot be in `.subtract` mode (regularity at `a, d` and
  `lower_strict` at tips `0, 1` force crossings in `(0, a)` and `(d, 1)`, hence ≥ 2 arc
  components). In `.attach` mode, the first session's §2 group calculation (`λ = h₁ μ h₂`
  killed by `M'`, settling both sides) is mathematically sound for any group `G = π₁(X)` and
  bottom subgroup `H`, PROVIDED a 2-disk realizing `curved · e⁻¹` exists in `W \ interior r.tail`
  (still subject to the wild-`HandleResultR2` caveat of §5).

### 3. Repair: `I3V.LinkedHalfCutUpdateLeafR2` (READY FOR ADOPTION)

- `I3V.BoundaryCutR2` (`I3VBoundaryCutR2`, official receipt `build/I3VBoundaryCutR2-001.json`,
  exit 0) extends `BoundaryCut` with the genuine Jordan cap fields already produced by
  `upper_crosscut_cap` / `innermost_upper_arc_cap`:
  `carrier = closure (Schoenflies.inside (range edge ∪ range curved))`,
  `inside_nonempty`, `inside_in_carrier`, `carrier_inter_level`, and `other_side`.
- Why the counter-instance no longer applies (compiled): `BoundaryCutR2.carrier_ne_degenerate`
  excludes `carrier = range curved ∪ range edge`, and `BoundaryCutR2.no_contour_inside`
  forbids any contour `Γ` from lying inside `Schoenflies.inside (range edge ∪ range curved)`.
- `I3V.LinkedHalfCutUpdateLeafR2` and the re-proved consuming reduction
  `I3V.i3GeometryW_of_linked_half_cut_updateR2 : LinkedHalfCutUpdateLeafR2 R → i3GeometryW R`,
  plus non-vacuity on the actual singleton initial state
  (`actual_initial_singleton_supplies_cutR2`) and on result quantifiers
  (`linked_half_updateR2_yields_state`), are proved in `I3VReductionR2`
  (official receipt `build/I3VReductionR2-001.json`, exit 0).
- Residual risk on `LinkedHalfCutUpdateLeafR2`: `HandleResultR2` still only constrains `r.tail`
  inside `M.window` via `outside`, `nested`, `core_done`, `cocore`, and the two stratified
  retractions (§5 above). That geometric step is isolated next in T2b.4.
