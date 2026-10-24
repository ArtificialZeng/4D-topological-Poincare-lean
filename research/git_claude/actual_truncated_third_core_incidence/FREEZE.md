# Freeze — CL-ACTUAL-TRUNCATED-C3-INCIDENCE

- `source/TruncatedC3Target.lean`, sha256 `135b6370589f06a4f1bfabfa7b997baff4198e40751b04bbd4573dd46ffb4fed`.
- Built by `environment/build.py` into `build/TruncatedC3Target-001.json`: exit 0, zero warnings, std3.
  - olean `8d4157a6090670847151c8a211e2e35d8b2e22e88993f6ab7dbfd07d98bfd850`;
  - environment `db3e560f…`.
- Byte-identical to probe run `001-TargetProbe`. Committed BEFORE any proof.
- Environment: own `objects`, then root `actual_phase_lift_compression_repair`'s committed LEAN_PATH verbatim. That
  file is unchanged since `91cd0734a`, so it is the same at `509f08e1e` and `724f370fc`.

## Frozen objects (namespace `Poincare4D.ActualTruncatedThirdCoreIncidence`)

- `ThirdCircle T w`, `TruncatedC3Source T w t₁ = SourceDisk ⊕ {(t,z) : I × ThirdCircle // t ≤ t₁}`.
- **`truncatedExtendedC3IncidenceTarget`**: the complete type of the review proposal (`39d951e87`,
  `proposal/TruncatedExtendedC3Proposal.lean`), unchanged. For every `T`, `hT` and depth-two `w`, with
  `(v,j) = T.children 1 w`, there exist `1/8 < t₁ < 1`, `z₀`, `u`, `β` and ONE `f : TruncatedC3Source → ieSet T v`
  with:
  - compactness and continuity;
  - `fVal ∘ f ∘ inl = blockIn T 2 w ∘ coreDisk` and `fVal ∘ f ∘ inr = thirdCoreTrack`;
  - the literal time-zero seam;
  - `((u:ℂ), −(β:ℂ)) = crossingAngles`;
  - `OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f (inr (1/8, z₀))`.
- **`truncatedC3LedgerTarget`**: the same data (except the seam and phase clauses), AND for this very `f` root's
  complete opposing-ledger conclusion. The latter is verbatim root `twoLiftOpposingLedgerTarget` body, `cbcec10a7`.
- `…ExactRaw`: literal restatements.

No footprint membership, torus incidence, replacement source image or desired `f` is an input.
