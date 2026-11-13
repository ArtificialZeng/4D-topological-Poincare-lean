# SPEC_R3 — §10 H3, revision 3: re-review RR1–RR5 with the lead's decisions (LEAD-CL-H3-DESIGN)

The original theorem is INCOMPLETE. Design only. Frozen statements: `source/H3TargetR3.lean` (`TR3`); lemmas `source/H3AssemblyR3.lean`
(`AR3`); checks `source/H3SanityR3.lean` (`SR3`). `H3Target.lean`, `H3TargetR2.lean` are unchanged and their component structures are
reused. `F:n` = line `n` of the current `freedman1982.txt`. Labels: **STATED**, **PROVED** (official build), **ARGUED**, **OPEN**.

## 0. Decisions

No decision is overridden. All six are applied as given. Three of them are applied with a reservation that I could not turn into a
compiled counter-check, so I did not freeze an alternative:

| Decision | Applied as | Reservation (ARGUED, not compiled) |
|---|---|---|
| D-RR1 | `FlowExportR3 B`; every target takes `F`; `H3aCertificateR3` has no flow field | none |
| D-RR2 | `CellularExportR3`; blocks defined from it; `Identified`, `Excision` are Props, not fields | The geometric meaning of `inc` is not expressible; sufficiency of the frozen hypotheses for `Excision` is unproved; chunk `0` edge (§2). |
| D-RR3 | explicit fields `XDisjointR3`, `CollarOff`; shadows NOT put into the K cores | Freedman's `K` does contain the tower spines up to the sheets (F:3821, 3835–3838); see §3. |
| D-RR4a | `OneMoveActionR3`: one formula per tower, on the `K⁻` returned chart; `plus_transport` | Chunk `0` has no `K⁻_0` copy in use, so its towers are moved by the `K⁺` handle. `plus_transport`: see §4. |
| D-RR4b | `half_casson`, `half_whitney`; coordinate action on `whitney` only | none |
| D-RR5 | leaf T-shrink in `PROOF_DAG.md` | none |

## 1. RR1 — the flow (F-FLOW)

- **STATED** `criticalSet B`: the images in `W` of the centres of all characteristic cells of all `B_i`, `X_i` exports.
- **STATED** `FlowExportR3 B` (owed by H2):
  - `flow : LocalMorseFlow R`, `domain_zero`;
  - `B_height`, `X_height`: on each canonical core `flow.height ∘ final = offset + dir i · scale · (chunk height)`, `scale > 0`. This is
    "the global Morse function assembled from the chunk Morse functions", on `W` (F:3637–3640: height inverted for even `n`;
    F:3766–3767);
  - `critical_fixed`, `strict`: stationary at the chunk critical points; the height strictly increases along every other flow line
    (gradient-like; F:3822–3825 "the associated gradient-like Morse flow");
  - `even : EvenConvention B.core flow`, a field.
- **STATED** `H3aCertificateR3` (no flow field), `G0middleR3 Φ T a` (takes the flow as an argument; no `EvenConvention` inside),
  `PackageR3 B F`, `H3aTargetR3 … H3dTargetR3 B F`, `H3StatementR3 := ∀ O B F, Hypotheses B → Nonempty (PackageR3 B F)` (not named `H3TargetR3`: that is the skeleton port's name).
- **PROVED** (`SR3`): `zeroFlow_not_export` (the reviewer's stationary flow is the flow of no export as soon as one point of `W` is not
  critical), `zeroFlow_no_package` (no `PackageR3` on it), `constHeight_rejected` (false variant).
- **Limit.** `strict`/`critical_fixed` are topological (no derivative of `height` along `field`). `FlowExportR3` lives on the canonical
  cores; in the collar between a core and its legacy chunk the height is constrained only by `strict`.
- **Owner edit:** H2 (see `OWNER_EDITS_R3.md` §1).

## 2. RR2 — the exchanged chain

- **Search result.** No cellular or handle chain complex of `(W,V)` exists in the unified environment (module-name search for
  `cellular`, `chaincomplex`, `handlecomplex`, `incidence`, `acyclic`; the hits are tower-level). The only incidence of the triad
  contract is per chunk (`TriadContractR3.incidence`). `OriginalRealization.function` is the original Morse function, not the chunk
  functions. So the object is defined here.
- **STATED** `Handle Bc` (all triad two- and three-handles of all `B_i`, `X_i`), `Handle.is3 n` (three-cell in the direction of chunk
  `n`: triad index for chunks of the parity of `n`, flipped otherwise; F:3637–3640, 3864–3866, 3889–3891, 3898).
- **STATED** `CellularExportR3 Bc`: `inc`, `inc_parity`, `col_finite`, `row_finite`, `X_block`, `B_block` (canonical incidences,
  transposed for even `i`), `acyclic` (`H_*(W,V) = 0`), `tail_surj`, `tail_ker` (Spec #3 at chain level, F:3633–3636: in the direction
  of chunk `n` the complex of the chunks `≥ n` is onto and its cycles are the chains on the three-handles of `B_n`).
- **STATED, derived (no free block).** `chunkInc i` (transposed for even `i`), `matrix i`, `boundary i`: `X_i` three-handles against the
  two-handles of `X_i`, of `B_i` (K⁺ columns) and the triad three-handles of `B_{i+1}` (K⁻ columns).
- **STATED as Props, not fields.** `Identified Γ Φ` (flow lemma: for every phase with `G0middleR3 Φ` the oriented matrix is
  `boundary i` through `aIndexEquivR3`); `Excision Γ` (every block bijective). Targets `exchangedChainTargetR3 B F Γ := Γ.Identified
  F.flow`, `excisionTargetR3 B := ∀ Γ, Γ.Excision`.
- **PROVED** (`AR3`) `h3b_of_cellular`: `Γ.Identified F.flow → Γ.Excision → H3bTargetR3 B F`.
- **OPEN / limits.**
  - `inc` is not tied to geometry beyond the diagonal blocks. `Identified` is true only for the genuine complex of the exported flow.
    H2 must supply that one; the tie (incidence = oriented count of flow lines) cannot be stated with existing objects.
  - Sufficiency: I have NOT derived `Excision` from the fields. If `tail_surj`, `tail_ker`, `acyclic` are insufficient, the export must
    be strengthened; the target must not be weakened. A missing triangularity field (incidences only toward earlier chunks) is likely.
  - Transposition is taken without a duality sign. A0′ must fix it.
  - Edge: the three-handles of `B_0` belong to no exchanged block (there is no chunk `-1`). Not treated.

## 3. RR3 — disjointness

- **STATED** `XDisjointR3` (in `H3aCertificateR3.xdisj`): `plus_pairwise`, `minus_pairwise`, `plus_off_honest`, `minus_off_honest`
  (F:3826–3828).
- **STATED** `CollarOff X i p` and `H3dCertificateR3.plus_collar_off`, `minus_collar_off`: every point of a pushed collar misses the
  passed D's, the original D's, the X towers and the X shadows (F:3851–3853: `{D} ∪ {A} ∪ {T'}` with the K spines inside `{A}`).
- **Shadows in the K cores: not done.** Freedman's `K` contains "(spine T's)" (F:3821) and the spines "kill the half basis of loops
  formed from arcs connecting identified disk boundaries" (F:3836–3838), so his spines reach the sheets, i.e. they contain what the
  formal model calls the shadow. But `KIsSurgery` does not describe the spines at all (no spine object), so adding the shadows to the
  cores would be a half statement. Explicit fields were chosen, as the decision prefers.

## 4. RR4 — one move per tower; Casson first

- **STATED** `OneMoveActionR3 Φ D H Hm` (the B side H5 should state):
  - `Bmove`, `whitney : ℕ → AmbientIsotopyR2 U`; `half_casson`: `Bmove m` at time `t/2` is `casson` at `t`; `half_whitney`: at time
    `(1+t)/2` it is `whitney m` at `t` after `casson` at `1` (D-RR4b).
  - `formula i j`, `start`, `action`: for every tower `j` of `B_{i+1}` ONE formula, on the chart `Hm.chosen i j` returned from the
    `K⁻_{i+1}` copy, for `whitney (i+1)` (so on the Whitney half, relative to the post-Casson sheets). F:3881, 3885–3886, 3898–3899.
  - `formula0`, `start0`, `action0`: the towers of `B_0`, on `H.Bchosen 0 j`.
  - `support := BsupportR2` (both tracks and the Casson support), `level`, `offB` (the port's conclusion on the RAW spheres, now
    satisfiable because `Bmove` contains the Casson part: revision-1 finding F1 is closed).
  - `plus_transport m`: for every point `x` of the surgered core `plusCore m ⊂ N¹_m`, `Bmove m` at time `1` of its push in `M¹_m` lies on
    the flow line of `Bmove m` at time `1` of `x` (`AlongFlow`).
- **PROVED** (`SR3`): `two_returns_same_towerR3` (the two requests still return to the same tower) and `oneMove_trivial`: with no B
  towers and trivial Casson isotopies a `OneMoveActionR3` exists (identity motions), for ANY returned charts. The structure has one
  formula family per tower, so the two returns no longer force two formulas.
- **Reservations (ARGUED).**
  - Freedman says only that the A's "coming from upside down 3-handles in `B_{i+1}`" are moved by ℓ (F:3898–3899), i.e. the K⁻ columns.
    He does not say that the K⁺ columns move. H6's port moves them by `Bmove i` (`movedAscending`). `plus_transport` makes this
    precise as decided, but I have not checked that it is satisfiable for a Whitney motion: after the move the K⁺ column should be an
    honest sphere (the push of `a_j`, which no longer meets `d`), while `Bmove₁` of the old column is `Bmove₁` of a tubed complex.
  - `support` allows `Bmove (i+1)` to be nontrivial in the `K⁺` tubes; `plus_transport` needs that.

## 5. RR5

Leaf T-shrink in `PROOF_DAG.md`: a Theorem 10.1 supplier whose first stage ends on the sheets is converted by removing a collar.

## 6. Reused unchanged

`SlabLevelsR2`, `BSystemR2`, `KSourceR2`, `KIsSurgery`, `KFlow`, `XFlow`, `MinusThreads`, `XCertificateR2`, `HandlePassCertificateR2`,
`G0pass`, `H3dCertificateR2` (as `H3dCertificateR3.base`), `MinusReturned`, `BsupportR2`, `Hypotheses`.
