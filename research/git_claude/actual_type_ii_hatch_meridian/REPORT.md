# CL-ACTUAL-TYPE-II-HATCH-MERIDIAN: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_hatch_meridian/`.

| step | commit |
|---|---|
| Dispatch | `integration 9ec36e9ef` |
| First freeze | `a5540664c` |
| Root raw review: add `Isometry` | `19b7fe031` |
| Raw revision 2 | `a7fa64849` |
| Root approval of revision 2, Core authorized | `4f115bc2b` |

## Result

Both primary frozen contracts (revision 2) and both full literals are proved with official Lean 4.35. The axioms are
only `propext`, `Classical.choice` and `Quot.sound`.

| frozen target | proof | module |
|---|---|---|
| `originalHatchMeridianTarget` | `hatchMeridian_holds` | TypeIIHatchMeridian |
| `originalUnaryHatchComponentTarget` | `unaryHatchComponent_holds` | TypeIIHatchComponent |
| `originalHatchMeridianFullLiteralTarget` | `hatchMeridianFullLiteral_holds` | TypeIIHatchMeridianLiteral |
| `originalUnaryHatchComponentFullLiteralTarget` | `unaryHatchComponentFullLiteral_holds` | TypeIIHatchMeridianLiteral |

**Notation.** Write `q_h` for the literal hatch map and `u_h` for the tube angle (`cA` or `cB`). Let `s_w` be the sign
of `w`'s OWN parent port, and set
- `U_h z = C_{s_w}(conj (e(u_h)²) z)`;
- `P_h z = (−u_h, U_h z)`.

**1. The whole source trace.** For all `T, D, w, L, h`:
- `hatch h = q_h '' B₂`;
- `U_h` is an `Isometry`, with two-sided inverse `U_h⁻¹` and the norm law;
- `sourceRead T D w L (q_h z) = toPair (stdPath T (D+1) w (P_h z))`;
- for every `j` and actual `v : Desc T D w j`:
  `descPiece … j (h, v) = q_h '' {z : B₂ | P_h z ∈ range (relStd T (D+1) (j+1) v.val)}`.

**2. The one-step equations.** For every `n, sign, k`, writing `s = sign k` and `m = s ^^ true`, and for each actual
child source `b`:
- `childA k = 2k/(n+1)` and `childC = 7/(16(n+1))`;
- the intermediate quantities are `x = tubeChart (−b.1, e(−b.1)² C_s b.2)` and `v = C_m x.2`;
- the forward fields are:
  - `‖v‖ ≤ 2`;
  - the physical base `A_k + c_n v`;
  - the angle `e⁻¹(Φ_k v · e x.1)`, with the full `childPhase`;
  - the normalized base `blockCenter k + (7/8) v`;
  - the normal `ρ (Φ_k v · e x.1)`;
- the unclamped phase: `childPhase sign k v = innerPhaseExtension sign k u` whenever `u = 4 v`;
- the guarded inverse:
  - `(θ, Z) ∈ toPair '' range (stdPattern sign k)` iff `y ∈ tubeChart.target ∧ ‖(tubeChart.symm y).2‖ ≤ 2`;
  - under the guard: `‖v‖ ≤ 2`, `‖C_s ξ‖ = ‖x.2‖`, and the unique preimage `b = (−x.1, C_s ξ)`.

**3. The successor consumer.** For `v₀ : Desc T D w 0`, the literal parent `a` of `v₀` equals `w`. Moreover
`q_h z ∈ descPiece … 0 (h, v₀)` iff the guard holds at `(−u_h, U_h z)` for `a`'s sign and ordered port.

**4. The unary first step.** If `T.kinkCount (D+1) w = 1`, then:
- `−u_h = θ₀`, with `θ₀` in the generic range;
- `descPiece … 0 (h, v₀) = range G_σI ∪ range G_σIII`;
- both ranges are nonempty, compact and connected, and they are disjoint;
- both `G` are `IsClosedEmbedding` of `B₂`;
- `connectedComponentIn (descPiece …) p` is the range containing `p`.

So the ONE label `(h, v₀)` has two genuine source components.

## Proof

1. **Trace.**
   - `spanMap_hatchLow_apply` / `spanMap_hatchHigh_apply` give `spanMap (q_h z) = tubeChart (u_h, z)`.
   - The SAME placement read as `sourceRead_tube` (`stagePlacement_diskFramedBox` at the box point of
     `b = (u_h, conj (collarNormal u_h) z)`) gives `parameterGauge true s_w (diskTwist b)`.
   - `relativeFrame u = e(u)² conj (collarNormal u)` and `collarNormal_mul_conj` show that this is `P_h z`.
   - Whole pieces follow from `stdPath_ancestor`, `v.property`, `toPair_injective` and `injective_stdPath`, in both
     directions, so empty pieces are included.
   - `Isometry` comes from `U_h z − U_h z' = U_h (z − z')` and the norm law.
2. **One step.** `stepChart_toPair` makes `toPair ∘ stdPattern sign k` literally `postH ∘ tubeChart ∘ preH`, with
   `preH = gaugeH s ≫ twistH` and `postH = conjH m ≫ childHomeo`, by `rfl`. `cofaceParam` is
   `((R_n/2) • x.2, ρ • toCircle x.1)` by `rfl`, and `R₁ = 8`. The unclamped phase is `clampB_of_le`.
3. **Inverse.** `y = postH.symm (θ, Z)`.
   - **Hit → guard.** A hit `a` has `tubeChart (preH (toPair a)) = y` with `preH (toPair a)` in the source, so
     `map_source` and `left_inv` give the guard and `x = preH (toPair a)`.
   - **Guard → hit.** `right_inv` makes `(−x.1, C_s ξ)` a hit.
   - **Uniqueness** follows from injectivity of the homeomorphism `preH` and of `toPair`.
4. **Successor.** Use the whole-piece equality at `j = 0`. There `relStd … 1 v₀.val` is `stdPattern (T.sign (D+1) a) k`
   definitionally. Then apply injectivity of `q_h` and `toPair`, and the inverse iff at `toPair (P_h z)`.
5. **Unary.**
   - **Constants.** With one port, every factor of `innerPhaseExtension` is the `j = k` factor, so `childPhase = 1`.
     Also `childA = 0` and `childC = 7/32`.
   - **Guard.** The guard reads `(θ₀, C_m ((32/7) U_h z)) ∈ tubeChart '' stageT`.
   - **Angle.** `−cA ≡ π/2 + 3/16` and `−cB ≡ 3π/2 + 3/16` modulo `2π`.
   - **Exact union.** `slice_generic` at `θ₀` gives exactly the two meridian disks. Solving for `z` with `U_h⁻¹` and
     the `7/32` scaling gives `G_σ`.
   - **Embeddings.**
     - `G_σ` is continuous (`tubeChart.continuousOn`).
     - It is injective by `tubeChart.injOn`, using the common first coordinate `θ₀` from the slice.
     - On the compact space `B₂` it is therefore a closed embedding.
   - **Disjointness.** `σIII − σI = (3π − θ₀)/2 ∈ (0, 2π)`.
   - **Components.** The piece is the disjoint union of two closed connected sets, so
     `isPreconnected_iff_subset_of_disjoint_closed` applies.

## Receipts

All receipts come from official `environment/build.py`, under environment sha256 `21900dde…`. This scope's Mathlib
overlay has certificate `1a17cfdf…` and is not committed. Every log is empty, except the audit's, which contains only
gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIIHatchMeridianTarget (frozen, rev 1) | `-001` | `0aa91de0…` | 3.82 GB | 5 s |
| TypeIIHatchMeridianFullLiteralTarget (frozen, rev 1) | `-001` | `b74f6c41…` | 3.79 GB | 5 s |
| TypeIIHatchMeridianTarget (frozen, rev 2) | `-002` | `3faeeb1c…` | 3.76 GB | 6 s |
| TypeIIHatchMeridianFullLiteralTarget (frozen, rev 2) | `-002` | `014d3847…` | 3.80 GB | 6 s |
| TypeIIHatchMeridian | `-001` | `8d9de860…` | 3.86 GB | 9 s |
| TypeIIHatchComponent | `-001` | `9136d21f…` | 3.88 GB | 6 s |
| TypeIIHatchMeridianLiteral | `-001` | `7d4dced8…` | 3.81 GB | 5 s |
| AuditTypeIIHatchMeridian | `-001` | `fc714d0c…` | 4.57 GB | 135 s |

**Source binding.** In every receipt, `source_sha256` before and after compilation are equal. The rev-2 target hashes
equal `TARGET_FREEZE.sha256` and root's `4f115bc2b` check. MANIFEST lists every committed file.

**Development probe.** All probe runs are archived; they are not evidence. The failures were:
- 003: a namespace slip, and a line-leading `-` that continued a `let` value as binary minus;
- 007 and 008: a missing `open`, and the box point not written through a `Parameters` value;
- 012 and 013: a deprecated `dif_pos`, π-bound names absent from this import closure, the `▸` motive for `Fin` bounds,
  and `(σ', z').1` blocking a `rw`.

Probes 019–021 cover the rev-2 targets, and 022–024 the rev-2 Core.

## Audit (`AuditTypeIIHatchMeridian-001`)

- **Origin of names.** The four frozen targets come from their own modules, and every consumed original from its
  original module:
  - the trace suppliers: `Desc`, `descPiece`, `hatch`, `sourceRead`, `heightLift_proj`, `toPair_injective`,
    `stagePlacement_diskFramedBox`, `collarNormal_mul_conj`, `kappa`, `diskTwist`, `relativeFrame`;
  - the chart suppliers: `toPair`, `stepChart`, `stepChart_toPair`, `toPair_parameterGauge`, `clampB_of_le`,
    `childPhase`, `childA`, `childC`, `childHomeo`;
  - the depth suppliers: `stdPath_ancestor`, `relStd`, `injective_stdPath`;
  - the phase: `innerPhaseExtension` (HostNormalPhase);
  - the tube and slice: `slice_generic`, `norm_tubeChart_le`, `stageT`, `spanMap_hatchLow/High_apply`, `tubeChart`,
    `mem_tubeChart_source`, `cA_eq`, `cB_eq`.
- **std3 and safety.** All 98 owned declarations pass std3, including generated ones, with no
  unsafe/partial/implementedBy.
- **Exact types.** All four proofs have exactly the frozen types.
- **Direct consumption.** 46 pairs are checked, following auxiliary proofs. They include:
  - `unaryHatchComponent_holds` consumes the SAME task's `successor_holds`, plus `slice_generic`;
  - `isometry_diskU` consumes `diskU_sub` and `norm_diskU`;
  - both literals consume their proofs.
- **Definitional equivalence.** Both raw ↔ full literal equivalences hold by `Iff.rfl`, with the standard axioms only.
- **Owned supplier frontier.** 27 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87263 names and 1000 project modules. Three supplier-internal "Shrink"
  modules are reported, as before.

## Commits

| commit | content |
|---|---|
| `a5540664c` / `92fed28a3` | ACK, environment, frozen rev-1 raw and literals (`-001`), and the review request |
| `a7fa64849` / `e67587b67` | Rev 2 (the `Isometry` field, `-002`), and its handoff |
| (this commit) | The three Core modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's reviews are independent source reviews of the raw targets, with no independent
rebuild. Source integration and an independent Core compile are root's.

## Not claimed; next

This task does not claim any of the following:
- that both unary components survive all depths;
- that a general ramified step has exactly two components;
- source diameter, singletons or shrinking;
- the hairs, the mapping cylinder and Lemma 8.1;
- Casson standardness, DET or Poincaré.

Its result is that the current `Bool × Desc` labels are coarse at the first unary step.

**Open follow-up within this task.** The explicit all-port phase product and the `9/4` denominator bound. It needs its
own exact raw freeze first (root `4f115bc2b`).

**Next real consumer, per root.** A refined label that keeps the original port AND the source component. It needs
finite component sets, strict parent-room containment and singleton / separation control, and must relevel before
the final height choice.

The original 4D topological Poincaré theorem remains INCOMPLETE.
