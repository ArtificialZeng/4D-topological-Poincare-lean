# Independent review: actual bounded normal-section construction

Reviewer: `cell_stretching`. Author: `supported_avoidance`. Result: **PASS**. The entire frozen source and all 43 public declarations were read. No source or proof was changed.

Frozen source: `research/normal_section_construction/NormalSectionConstruction.lean`

SHA-256: `e3948c35d2c38b17d93f9ce058c74603188beacbadf25305ecf1bd3418dd1241`.

## Mathematical review

The definitions are actual formulas on the complex plane:

- `alpha z = min 1 (max 0 (4*‖z‖ - 7))` is continuous, between 0 and 1, identically zero for `‖z‖ ≤ 7/4`, and identically one for `2 ≤ ‖z‖`.
- `beta b z = min 1 (max 0 (4 - 8*dist z (center b)))` is continuous, between 0 and 1, identically one on the closed radius-3/8 disk about its actual center, and zero at distance at least 1/2. The support inclusion and strict positivity characterization have the correct endpoint inequalities.
- The two centers are the actual `+1` and `-1`. Their distance is 2, so the two radius-1/2 supports are disjoint. The proof derives this from the actual distance triangle inequality. Consequently `weight = beta false + beta true` remains between 0 and 1; this bound is not assumed.
- The actual cutoff polynomial is `(z^2 + (9/4)*(1-alpha z))/9`, and `field` is its real convex interpolation with 1 using `weight`. The stated plateau formulas follow by substitution. The field is actually 1 throughout each closed radius-3/8 hole neighborhood, and is exactly `z^2/9` wherever `‖z‖ ≥ 2`.

The bound is properly scoped to the actual radius-3 `SourceDisk`. For `‖z‖ ≤ 2`, the proof bounds the polynomial numerator by `4 + 9/4`, which suffices after division by 9. For `2 < ‖z‖ ≤ 3`, `alpha = 1`, so the bound follows from `‖z^2/9‖ ≤ 1`. The convex-combination estimate for `field` correctly uses the real nonnegative coefficients `1-weight` and `weight`. There is no false global claim that this polynomial field is bounded by 1 on the whole complex plane.

`normalSection negative w` is a genuinely defined continuous map from the actual source disk to the actual closed normal disk, for every complex normal-disk parameter `w`. Its value is exactly

```
w * planeTwist (!negative) (field z).
```

Its membership proof derives the bound `‖w * planeTwist(...field z)‖ ≤ ‖w‖`, using the actual norm bound and norm-preserving twist. It does not restrict `w` to be positive real or silently assume it is nonzero. The entire hole neighborhood gives the exact value `w`, since both identity and conjugation fix 1. The whole outer-band value and joint continuity in source and normal parameter are genuine formulas/proofs.

No correction is needed. There is no supplied zero-set, desired local index, transversality, framing, or normal-bound field. The source asserts continuity, **not global smoothness**: the min/max cutoff functions need not be differentiable on their transition boundaries. Local derivative applications must use the separately proved actual plateau/eventual-equality germs. Exact global zeros, actual intersection classification, compatible orientations, a relative intersection invariant, and preferred/zero framing remain separate assertions and are not obtained merely from this construction.

## Independent kernel and provenance evidence

The author's final PASS record and all frozen hashes were checked before the independent run. This review freshly compiled the complete source into its own `objects/` directory; the author object directory was not part of `LEAN_PATH`. The 43 public declarations were independently scanned from the full source, checked against the inventory, and all queried.

Actual results:

- Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- One fresh complete source, exit 0, empty diagnostics; no warnings.
- All 43 public axiom queries passed, with exactly `Classical.choice`, `Quot.sound`, and `propext`.
- 4065 actual recursively resolved import-header source files.
- 4104 total distinct source/configuration/provenance hashes; all unchanged.
- The frozen hash matched exactly; no forbidden placeholders or unresolved imports.
- No author, canonical, or reference source was edited.

Reproduce from the repository root:

```
python3 research/normal_section_construction_peer_review/verify.py
```

See `evidence/verification.json` for commands and results, `evidence/AxiomAudit.lean` for the complete query list, and the remaining evidence files for empty source logs, output, environment, fresh object hash, and before/after hashes. These records are independent of the author's evidence directory.
