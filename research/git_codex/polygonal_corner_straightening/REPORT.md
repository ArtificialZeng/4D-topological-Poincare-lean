# AUTHOR FINAL PASS — one actual polygonal corner

`PolygonalCorner.lean`: 175 lines, SHA `e60223aa2a0ca7b25e590d33a28caafcaf5b17eedf788984a43af25d117d7097`.
Official Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
Empty-prefix fresh whole-source build: EXIT0, zero diagnostics. Native ALL
module-owned declaration audit: **26 = 18 noninternal + 8 internal; 0 private**,
standard three axioms only and strict safety. The 18 noninternal include the
automatically generated `Homeomorph.mk.congr_simp` owned by this new module;
we audited actual native ownership, not a Lashof namespace prefix.
Verification SHA `9c3f2b0496373a013ee1cef344cac0215d7adb0530ea8e60e55d248cfc13cf57`.

## Exact mathematical result and witness

For arbitrary independent u,v in the SAME E4, `exists_corner_straightening`
constructs B and H, rather than taking an ambient map as an assumption.
B(e0)=−u, B(e1)=v+u. The explicit invertible shear is
S(x)=x+max(x0,0)e1, with inverse subtracting the same term. H=B∘S.
It sends each nonpositive axis parameter t to (−t)u and each nonnegative t
to tv. Its full axis image is EXACTLY the two nonnegative physical rays.
On the whole halfspace x0≤0, H(x)=B(x).

The arbitrary independent-pair step uses native span coefficient equivalences
and `Submodule.exists_linearEquiv_restrict_eq`, then finite-dimensional
continuity. No prechosen basis completion, desired ambient homeomorphism,
normal chart, support, or tube certificate is an input.

`exists_translated_corner` preserves an arbitrary ORIGINAL vertex z and
proves the exact local pair image on EVERY physical set O:
H''(H⁻¹(O)∩axis)=O∩corner(z,u,v). `exists_corner_arc_chart` takes the
actual independent differences a−z,b−z and proves H0=z, H(−e0)=a,
H e0=b, and exact image equality of the complete closed axis interval
[−1,1] with both original finite segments z→a and z→b. Both set inclusions
and all original endpoints are proved; this is stronger than mere containment.

Actual nonvacuity: strict native-calibrated proof terms exhibit a nonidentity
ambient witness for u=e0,v=e1 and an original finite arc with nonzero vertex
e0+e1. Neither calibration assumes a homeomorphism or local-flatness result.

## Reuse, attribution, and concurrent work

Codex authored this 175-line proof. Native Mathlib provides linear span
extension, finite-dimensional continuity, translations and set-image identities.
Its shearAddRight is the basic triangular-addition mechanism; we construct
the required max-dependent shear explicitly. Root reports concurrent DeepSeek
`positiveShearAtHomeomorph`/`shearSeq` author-only work. We acknowledge that
elementary-shear overlap and do NOT count a second finite-shear-sequence result;
we neither imported nor reviewed that changing file. The distinct new target
here is arbitrary independent-pair basis extension plus exact original finite
arc/local pair equality.

## Mechanical scope and old cache

Only this one new mathematical module was freshly compiled. Its actual loaded
main object is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/polygonal_corner_straightening/evidence/objects/PolygonalCorner.olean`, SHA
`61c0e05ac42147b31d42aa693c616defcc1b8f7618d6fa1afbdfd76e1e437f62`. All final target loads
select it; no author/development target fallback exists.

Actual loader: 4847 modules = this fresh target +
4846 old native source/main pairs. All old physical
selections and source/main SHA bindings exactly match the prior frozen bank
`relative_formal_front_peer/evidence/inherited-source-object-pairs.json`.
9730 tracked hashes are identical before/after. No old closure
was rebuilt or granted new acceptance. Despite reuse of that bank's mechanical
prefix, NO research theorem, RegularFamily contract, canonical tangent formal
result, or provisional DeepSeek proof is imported by the mathematical source.

All 26 actual compiled owned declarations, including generated/internal ones,
were checked by native collectAxioms and safety queries. Only propext,
Classical.choice, Quot.sound are permitted; custom axioms, sorryAx, unsafe,
partial and implemented_by substitutions are rejected. Both calibration terms
receive the same strict checks.

The initial source compile's two ordinary PiLp-continuity API errors and the
first calibration's numeric normalization error are preserved in development/
logs. The final source and calibration both compile cleanly. TARGET's pending
status records the pre-gate contract; this REPORT and frozen verification
record the actual author-final result.

## Precise boundary

The incoming halfspace is relative to the ACTUALLY SELECTED B. This does not
match an arbitrary old TOP chart or prescribed normal frame. There is no
identity neighbourhood containing the bend, no prescribed compact support or
corridor, no infinite patching, global proper ray, normal-tube producer, or
S2/Poincare conclusion. Arbitrary older ray pieces are not automatically
straight in the new Euclidean chart. Independent nonauthor review is pending;
this author gate is not reciprocal or opposite-agent acceptance.

All author source/evidence is frozen after this report. No Git mutation or
other/shared/DeepSeek worktree edit was performed.
