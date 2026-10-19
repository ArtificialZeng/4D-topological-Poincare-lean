# Actual full regular normalized joint family

Owner: Codex proof-engineering subagent (not external Claude), `agent/codex`.
Exclusive scope: `research/git_codex/actual_full_regular_joint_family/`.

Proof and actual verification commit: `5c931b63ebe8bf6257f65f475e125113e8eef225`.

## Actual theorem

`Poincare4D.ActualFullRegularJointFamily.exists_actual_full_regular_normalized_family`
consumes the original `F : JointFamily U g f₀ f₁ u v N`, regular original slab
endpoints, `c ∈ allCriticalValues F`, positive requested size η, original native
C∞ function g with compact sublevels, and the two literal baseline identities
`g (bottom x) = f₀ x` and `g (top y) = f₁ y`.

It constructs a positive ρ ≤ η and the ACTUAL `A : JointRoundings F c ρ`.
For root's unchanged `normalizedFamily A` on the SAME actual capped W, it proves:

- smoothness jointly in space and time;
- `H (x,1) = g x - c - A.b/4`;
- compactness of the ENTIRE parameter strip
  `{(x,s) | |H(x,s)| ≤ 2*(A.b/200), s ∈ [0,1]}`;
- ambient original native-Icc spatial differential is nonzero on that strip;
- the original bottom P restriction has nonzero E4 differential there;
- the original top U restriction has nonzero E4 differential there.

All three regularity conclusions are explicit `mfderiv ... ≠ 0`. No boundary
restriction regularity is inferred merely from an ambient derivative.

## Discharged inputs and nonvacuity

The isolated band, chosen A, b-small inequality and every regularity certificate
are PRODUCED internally, not accepted as new theorem inputs. DS064's actual
`common_band_checkpoint` supplies the SAME a and isolation statements for g,
f₀, f₁. We choose `ρ := min η (a/2)` and consume DS072's actual
`joint_roundings_input`. Its positivity and size fields give the required
`A.b/4 + 2*(A.b/200) ≤ a` by linear arithmetic.

The original finite critical value membership is retained, rather than a
codimension premise that is impossible in dimension four. The proof allows
several distinct original critical points, all three strata sharing c, and
empty individual strata. It does not assume unique critical points or that
the entire W is boundaryless.

## Exact dependency consumption

- Root's already compiled `GlobalJointRegularity`, `ActualRegularJointFamily`
  and `NormalizedRegularFamily` in `actual_joint_global_regular_family/`:
  ambient strip regularity, true joint C∞ and compact parameter strip.
- Codex `4d4b348ad8bf99dc857e323428a30569f8a2137a`:
  actual global bottom/top boundary regularity, which in turn consumes the
  genuinely compiled DS077 `7fc76e2a` and actual on-kernel classifications.
- DS064: common isolated critical-VALUE band over all three original strata.
- DS072: actual roundings with their proved size conditions.
- Existing Codex `ActualJointBoundaryRegularity.noncritical_of_eventuallyEq_add_const`:
  true constant spatial shift transports each endpoint derivative to H.

No unchanged dependency was rebuilt and no DS077 proof was duplicated. Exact
root source hashes, successful compiler receipts and owned audit are recorded
in VERIFICATION.json. Failed author attempt remains separately identifiable;
only final successful source and receipts are accepted.

## Consumer and remaining scope

This provides the actual full regular normalized family needed by the
boundary-preserving moving-level flow on original W. It does NOT construct that
flow, a product structure, whole-upper handle recognition, Whitney cancellation,
DET, smoothing or the original Poincare theorem. No completion percentages,
mathematical architecture or external author's source were changed.

## Actual final verification

Official Lean 4.35.0 `FullRegularNormalizedFamily-002` returned exit0 in 3.78s,
zero warnings, standard three transitive axioms. `Audit-001` independently
enumerated the one declaration owned by this new source, rejected nonstandard
axioms/unsafe/partial/implementedBy/owned-axiom declarations, and printed its
entire actual type. It returned exit0. These are author verification gates,
not an assertion of independent mathematical milestone acceptance.
