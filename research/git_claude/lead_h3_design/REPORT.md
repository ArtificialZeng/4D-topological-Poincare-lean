# REPORT — LEAD-CL-H3-DESIGN (§10 H3: design and statement freeze)

The original theorem is INCOMPLETE. This package freezes H3 statements, proves the assembly reduction and three algebraic leaves, and lists
the open leaves. No tower, pairing, pass or request is constructed.

## 1. What was delivered

| # | Deliverable | State | Evidence |
|---|---|---|---|
| 1 | `SPEC.md` | done | Freedman lines per step; per H3a–H3d: skeleton content, missing, findings. |
| 2 | `source/H3Target.lean` (344 lines) | frozen, sha256 `93c7e29798b2…` | `build/H3Target-001.json`, exit 0. |
| 2 | Sanity: `source/H3Sanity.lean` | done | `build/H3Sanity-002.json`, exit 0 (`-001` failed, exit 1: a broken `sed` edit of a `ring` step). |
| 3 | `source/H3Assembly.lean` (274 lines), `PROOF_DAG.md` | done | `build/H3Assembly-001.json`, exit 0. |
| 4 | `source/H3Audit.lean`, this report, `HANDOFF.md` | done | `build/H3Audit-001.json`, exit 0. |

Audit output: 401 owned declarations, closure of 65128 constants, axioms `propext`, `Classical.choice`, `Quot.sound` only, no unknown
constant. The audit threw once in probe 013 (a package projection concluded an open statement); the projection was then listed by name.

## 2. The frozen statement

- Input: `B : H2R5.BlueprintR21 O`, `O : H1.H1Output R`. I used `BlueprintR21`/`PresentationExportR21` (H2 revision 2.1), which supersede
  `BlueprintR5`/`PresentationExportR5`; the consumer interface `BlueprintCore` is the same for both.
- Output: `H3.Package B` = `(T, N, C, X, J)` in the bridge types re-indexed to `BlueprintCore` (`H2R5PortBridge.RawMiddle`,
  `PassNormalization`, `PostPassConfiguration`, `PostPassTowers`, `RequestFamily`), plus `H3aCertificate`, `AugmentedNonsingular`,
  `HandlePassCertificate`, `H3dCertificate`.
- `H3Target R := ∀ O B, Hypotheses B → Nonempty (Package B)`, with `Hypotheses` = the two H2 targets ∧ `middleLevelRegularTarget` ∧
  `slabConventionR21`.
- Sub-targets `H3aTarget … H3dTarget B G` and `h3_assembly`.

Note on the imports: `dev/probe/Imp.lean` imports the bridge over `BlueprintR3` (`PostPassTowerTarget`). Those types cannot take an R2.1
blueprint. The H3 modules import `H2R5ReindexR21` and `H2R5PortReductions` instead, i.e. the generated ports of the same bridge and H6
files over `BlueprintCore`. `Imp.lean` is unchanged.

## 3. Decisions that the lead should check

1. **The provenance slot.** The certificates are necessary conditions. The intersection signs are still free `±1` labels everywhere
   (H2's `MiddleLevelRegular`, `SignedIntersectionsR2`, `PostPassConfiguration`). A sub-target of the form "for EVERY certified `T`, the
   pairing is nonsingular" would therefore probably be false. So H3b–H3d quantify over certified data that also satisfy a predicate
   `G : Provenance B.core`, and H3a must produce data satisfying it. `h3_assembly` holds for every `G`; `h3TargetAt_iff` shows H3 holds
   iff the four sub-targets hold for some `G`. The sub-targets are bounded but not yet independent: defining `G` (leaf A0) is design debt.
2. **Casson moves move only `d`.** `BSystem.a` is the raw ascending sphere, `BSystem.d = casson₁ ∘ raw d`. This is a choice, made so that
   `offB` of H5 can still be stated against raw `a`.
3. **Handle passes as an export.** H3c does not state a sequence of slides. It states that the passed spheres are the attaching spheres
   of a second exported presentation of the same `X_i` whose incidence is `boundary ∘ basis`.
4. **Slab superscripts are data.** The OCR of the superscripts at F:3823, 3842, 3847 is not legible; `SlabLevels` commits only to the
   chunk index of each slab.

## 4. Findings in existing records (details in SPEC)

- **F1.** `WhitneyActionR3.Bsupport ∧ offB` cannot both hold when a Casson move is needed: the towers pair post-Casson sheets, `offB`
  speaks of raw spheres, and the Casson isotopy is not supported in the returned tubes. Owner: H5.
- **F2.** Each B tower has two pushed copies (in `K⁺_i` and in `K⁻_i`); `RawMiddle` has one `BthreadLevel i`/`Bthread i j`. H3 certifies
  the `K⁺` copy. Owner: H4/H5.
- **F4.** `ExchangedBoundaryIdentificationTargetR21` asks for a smooth five-dimensional exchanged presentation. Freedman has it only in
  dimension 6. It should not be the H3b leaf.
- **F5.** PROVED (`exchangedComplex_iff`): an exchanged complex with a free boundary exists iff the pairing is nonsingular.
- **F6.** PROVED (`passNormalForm_iff`): `basis`, `matching`, `delta` of `PassNormalization` exist iff the pairing is nonsingular. Only
  `descending` is geometric, and before this package nothing tied it to `basis`.
- **F3.** The upside-down convention for even `i` is not represented anywhere.

## 5. Sanity

- Honest instances: `Sanity.emptyCoverage` (no sheets, no towers, any level `S`); `Sanity.passNormalForm_id`, `Sanity.passNormalForm_slide`
  (a genuine slide matrix).
- Rejected variants: `not_passNormalForm_two` / `not_forall_passNormalForm` (H3c without H3b); `TowerCoverage.not_single` (coverage of
  one intersection); `Sanity.not_h3aTarget_falseSlot` (the empty slot makes H3b–d vacuous and H3a false).

## 6. Limits

- No instance of `Package`, of any certificate that mentions a blueprint, or of `BlueprintR21` exists. The empty-handle instance is given
  only for the blueprint-free structures.
- Not stated at all: Lemma 10.2, group-ring pairings (in `N^{1/7}` and `M^{8/14}`), the surgery and gradient-flow origin of `K`, the
  identification of the levels with middle levels of slab unions, orientation of signs, Whitney framings.
- ARGUED, not proved: the signed count of a covered sheet system is zero; the K-component bijections (from the "general form" of a
  component, F:3830–3834).
- I did not check whether Theorem 10.1 (the tower supplier for A4/D2) has a frozen statement elsewhere in the repository; no module with
  that name is in the unified environment.
- The design has not been reviewed.

## 7. Attempts

Official: `H3Target` 1/1, `H3Assembly` 1/1, `H3Sanity` 1 failed + 1 passed, `H3Audit` 1/1. Probes: 14 runs in `dev/probe/runs/`
(failed: 010 `H3Sanity`, 013 `H3Audit`; 005–007 were name searches that returned nothing useful).
