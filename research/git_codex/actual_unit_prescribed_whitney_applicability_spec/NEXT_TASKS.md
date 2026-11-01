# Two bounded next contracts — specification only, not dispatched

These are proposed executable leaves with real consumers. No source file below has been created, elaborated or compiled by this SOURCE-ONLY task. Their future author must officially compile/freeze the raw before proving Core, retain all attempts, use the unchanged 240s/8-GiB/8M wrapper, audit all owned/generated declarations and actual proof/type closure with unknown constants hard failures, bind selected suppliers/first objects/Git bytes, and obtain separate independent review.

## NEXT_TASK_1 — Actual original torus angular-class sign bridge

Proposed ID `CX-ORIGINAL-MARKED-TORUS-LONGITUDE-20261101`.

Exclusive future scope `research/git_codex/actual_original_marked_torus_longitude`. Owned files: `source/OriginalTorusLongitudeTarget.lean`, `OriginalTorusLongitudeCore.lean`, `OriginalTorusLongitudeMain.lean`, `AuditOriginalTorusLongitude.lean`, own environment/evidence/report only. Do not modify existing marked chart, beta, cap or section suppliers.

Imports: `OriginalProtectedFieldConsumer`, `IncomingMarkedChartConsumer`. Use their actual native model abbreviations and original namespaces. Proposed exact auxiliary definition:

```lean
def originalTorusAngularCurve
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (beta : Circle) (u : Circle) (r : ℝ) : X :=
  c ((u : ℂ),(beta : ℂ)*(Circle.exp r : ℂ))

def originalTorusAngularSign (negative : Bool) : ℝ :=
  if negative then -1 else 1
```

Proposed exact raw (inside `noncomputable section`, `autoImplicit false`, with the same open namespaces as `OriginalProtectedFieldTarget`):

```lean
def originalMarkedTorusLongitudeTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := betaPt (T.sign 1 v j)
    ∀ (cap : ℂ → ieSet T v) (M : MarkedBoundaryFrame cap c (beta : ℂ))
      (u : Circle),
      ∃ he : originalTorusAngularCurve c beta u 0 = cap (u : ℂ),
        tangentTransport he
          (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c beta u) 0 1) =
            originalTorusAngularSign (T.sign 1 v j) •
              markedColumn cap c (beta : ℂ) M.boundary_eq u 0 ∧
        (Submodule.Quotient.mk
          (tangentTransport he
            (mfderiv 𝓘(ℝ,ℝ) JFour (originalTorusAngularCurve c beta u) 0 1)) :
            DiskNormalQuotient cap (u : ℂ)) =
              originalTorusAngularSign (T.sign 1 v j) • M.sigma.value u
```

The proof must derive, by the literal original definitions, beta=false→-I and beta=true→I; then compute the true angular curve derivative using actual c.source membership from `incoming_marked_chart_annulus`, not define the angular vector as the desired marked column. Preserve target tangent transport and the actual quotient. Do not remove c's internal sign or infer an ambient-positive frame. The result identifies the actual marked-torus tangent line; it is **not** a theorem that this line is a whole independent Whitney prescription.

Exact suppliers/source commits (current byte hashes P04/P18/P20/P21/P22 are in SOURCE_PINS):

- marked frame source `70930f303b4f960e267bc36b4a664b5b59576509`;
- literal original incoming chart `9aefa02ef9cb4a3878b9bba74be6125f9ce3b9ad`;
- actual annulus/torus marking consumer `cf491aa7662365ae37bfc28f3990aa9ba6707b42`;
- original face angles `b48dad37777cc2e3f0f503b5be30d8dc9a0a72b4`;
- original beta definition `5f3988c1a3d505b08cb5d6fc71b1b85aafbce458`;
- real original-only cap/M availability: proof `2169d07f2d31f47cb01dd682e5750843f29eba2a`.

Genuine consumer: the original Ready gives the exact cap/M/c/beta, so this theorem supplies the missing explicit original torus-sign comparison without replacing any witness. It is the first test any claimed torus-to-Whitney identification must satisfy. A later independently sheet/corner-defined field still needs its separate comparison to this torus line; this contract does not assume or claim that equality.

Future compile commands, after cloning the verified original-protected-field environment with only the new prefix and unchanged guards:

```sh
python3 research/git_codex/actual_original_marked_torus_longitude/environment/build.py OriginalTorusLongitudeTarget
# Root freezes the genuine successful raw; only then author Core/Main/Audit.
python3 research/git_codex/actual_original_marked_torus_longitude/environment/build.py OriginalTorusLongitudeCore
python3 research/git_codex/actual_original_marked_torus_longitude/environment/build.py OriginalTorusLongitudeMain
python3 research/git_codex/actual_original_marked_torus_longitude/environment/build.py AuditOriginalTorusLongitude
```

## NEXT_TASK_2 — Actual g-clear room and exact mixed-incidence transfer for capNew

Proposed ID `CX-UNIT-CAP-G-CLEAR-MIXED-TRANSFER-20261101`.

Exclusive future scope `research/git_codex/actual_unit_cap_g_clear_mixed_transfer`. Owned files: `source/UnitGClearTarget.lean`, `UnitGClearRoom.lean`, `UnitGClearMixed.lean`, `UnitGClearMain.lean`, `AuditUnitGClear.lean`, own evidence/environment/report only. Import `UnitBoundaryPolarMain`, `UnitCapInsertionMain`; use the real original disk alias and existing native notation. This does not overlap integer-change, angular, prescribed-section or normal-matching writers.

Two exact proposed raws, with the common native manifold variable context of `UnitBoundaryPolarTarget`:

```lean
def unitGClearRoomTarget : Prop :=
  ∀ (cap g : ℂ → X) (C : Set ℂ),
    IsCompact C → ContinuousOn g C →
    ∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X),
      0<a → IsOpen U → cap (theta0 : ℂ)∈U →
      cap (theta0 : ℂ)∉g '' C →
      ((theta0 : ℂ),beta)∈c.source →
      (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
      ∃ O : Set X,IsOpen O ∧ O⊆U ∧ cap (theta0 : ℂ)∈O ∧
        Disjoint O (g '' C) ∧ Nonempty (PolarRoom cap c theta0 beta a O)

def unitGClearMixedTransferTarget : Prop :=
  ∀ (cap g : ℂ → X) (C : Set ℂ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (O : Set X)
    (E : PolarRoom cap c theta0 beta a O) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller),
    Disjoint O (g '' C) →
      (∀ x∈closedBall (0 : ℂ) 1,∀ y∈C,
        L.capNew x=g y ↔ cap x=g y) ∧
      (∀ x∈closedBall (0 : ℂ) 1,
        (cap x∈g '' C ∨ L.capNew x∈g '' C) → L.capNew=ᶠ[𝓝 x] cap)
```

The first raw constructs O from the original open U and the actual compact image `g '' C`, then invokes the real PolarRoom factory. In the original application C is the retained compact cut disk, g has the retained smoothness, and the old annular g-avoidance gives the chosen circle point's clearance. The caller then chooses actual E inside O and consumes the existing insertion theorem for that E; it does not alter an already chosen arbitrary L to force clearance.

For the second raw, on `L.sourceChart '' L.V` both old baseline and actual new cutoff values lie in O: use L.baseline, L.V_physical, L.P.values_U and L.cut_values_U. Therefore neither can meet `g '' C` there. Outside that image, the entire compact footprint lies inside it and L.outside_germ applies. This proves exact true mixed collision sets and actual native equality germs at every mixed source, not only a numerical count. It is not a new self-incidence or full plumbing theorem.

Exact dependencies:

- real global L proof `fda60250bca4367adcd151233e07ef0033bd0806`; frozen source P09 `1659bbb1970d111411bd0c5f8404b82893038dc4`;
- actual PolarRoom source P10 `8c075501ae1aacae160552fdb838f027c769b280` (full literal formula and target/source values);
- original whole ledger/annulus/compact-g and SAME U supplier proof `2169d07f2d31f47cb01dd682e5750843f29eba2a`;
- all exact current source SHA256 values are in SOURCE_PINS.

Genuine consumer: equality of the actual mixed-pair relation transfers its finite source/image indexing; the equality germs transfer true mixed native derivatives and let the original mixed-transversality/isolated-plumbing lane be rebuilt on capNew. The finite self-pair packet, no-triples, new canonical plumbing, old hcol replacement and correct independent Whitney prescription still need separate proofs. No old full Ready is returned with a silently substituted cap.

Future compile commands after one nonshadowing guarded environment setup:

```sh
python3 research/git_codex/actual_unit_cap_g_clear_mixed_transfer/environment/build.py UnitGClearTarget
# Root freezes the successful two-raw source before proof work.
python3 research/git_codex/actual_unit_cap_g_clear_mixed_transfer/environment/build.py UnitGClearRoom
python3 research/git_codex/actual_unit_cap_g_clear_mixed_transfer/environment/build.py UnitGClearMixed
python3 research/git_codex/actual_unit_cap_g_clear_mixed_transfer/environment/build.py UnitGClearMain
python3 research/git_codex/actual_unit_cap_g_clear_mixed_transfer/environment/build.py AuditUnitGClear
```

Neither contract dispatches work. Neither supplies the missing full cap/g Whitney disk, corner sign correspondence, prescribed integer zero, embedded Whitney/DET/Casson/cancellation or the original theorem.
