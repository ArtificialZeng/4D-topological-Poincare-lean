# Immediate consumer interface

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/canonical_sphere_arc_normal/`.

Import `CanonicalSphereNormal`; namespace `Poincare4D.CanonicalSphereArcNormal`.

- `canonicalSphereArcNormalTarget_holds` proves the exact frozen target with no extra premise.
- `canonicalNativeNormal γ t` is the actual native tangent at the same `γ t`.
- `canonicalNativeNormal_continuous γ hγ` gives the actual total tangent lift on all ℝ.
- `canonicalNativeNormal_inclusion γ hγ t` gives exact outward-radius cross ambient velocity, with no second normalization.
- `canonicalNativeNormal_independent γ hγ (hr t ht)` gives the native independent pair using only the supplied pointwise rank.
- Optional import `CanonicalSphereNormalSmooth`: `canonicalNativeNormal_smooth γ hγ` gives global native C∞ of that same section.

Main source SHA256 `90ce42107da5d42f07d90050e85d9dacbede86d21bf20709d3922195e3ef707d`.
Main object SHA256 `a086633aadad5b8f5806dcb0e983b1695126e4f69f96739144916ddf8b486aff`.
Main002 receipt SHA256 `e6588ad18c5f470e6d23d7114091d24c0fccea17bcb7acfa43eae966051b5861`.

Expanded raw consumer001 and smooth001 pass. Audit001 passes ALL77 / 8 modules, private9 / other-generated18, standard-three axioms, zero warnings, safety checks, exact frozen raw-type check. `VERIFICATION.json` binds all nine successful source/object/log receipts. `REPORT.md` explains the proof and historical canonical-sphere supplier receipt limitation. No geometry/sign statement beyond this sphere primitive is claimed.

Reproduction in this same toolchain environment: run `python3 environment/prepare_overlay.py`, then `python3 environment/build.py MODULE` in dependency order CrossProduct, Target, SphereCrossAlgebra, CellSphereTangent, SphereNormalVariation, CanonicalSphereNormal, CanonicalSphereNormalConsumer, CanonicalSphereNormalSmooth, AuditCanonicalSphereNormal. The first two full module names are `Mathlib.LinearAlgebra.CrossProduct` and `CanonicalSphereNormalTarget`. The source-bound verifier references the accepted receipt numbers listed above; fresh rebuilds create additional receipts without overwriting the accepted evidence. `python3 environment/verify.py` checks the accepted pins without rebuilding a dependency bank.

All current math bytes are sealed. Root handles any Git record. The host manifest excludes object banks and local namespace symlinks; the complete manifest records the local generated objects and link targets separately.
