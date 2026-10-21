# Scoped actual finite shell source integration

At integration snapshot `7ae6f2515735b6e58d1aeb6b5a01d16c3d03d7c6`, candidate shell commit `2d51dc6a22f169b161c825040b5c9aa358d778bd` and DS166 `a23a34541a10925a11ba95a7174857c7450c76e7` need **two additional fixed suppliers** for this scoped source integration:

| Module | Missing source path | Exact author/host commit |
|---|---|---|
| CofinalCompactCuts | research/git_deepseek/DS-152-cofinal-compact-cuts/source/CofinalCompactCuts.lean | c707f888d9caf84bec8f1a30d83d8bb62c5f931b |
| ActualPhysicalCompactCuts | research/git_deepseek/DS-153-actual-physical-compact-cuts/source/ActualPhysicalCompactCuts.lean | a45b075241dd5180dddf67109c5d1751bf4dc478 |

Integrate DS152, DS153, DS166 and the shell candidate (DS166 can be anywhere before the shell). All six mathematical module sources in these four commits match their fixed Git blobs exactly. Without DS152/153, the candidate may still load inherited objects in its author environment, but those two source imports remain absent on integration.

The following exact-source existing packages are already present at the integration snapshot and form explicit **inherited boundaries**, rather than being re-expanded:

| Entry module | Fixed source package |
|---|---|
| ActualChangedCutMarkedHomeomorph | 958e8b824bfbd773865f9b4b5746543098a78794 |
| ActualOppositePhysicalPairAtlas | 14bac81d5518cf2e422963953462e3430fe56a81 |
| CofinalPhysicalHalfhandles | 1cb323e4af1420e0460fa9f961f2d49fe3cee43b |

Their current source Git blobs equal both the specified fixed commit blobs and integration snapshot blobs. DS152/DS166 terminate at Mathlib.Topology.Compactness.SigmaCompact / Mathlib.Topology.Closure. All stable435/formal canonical Poincare4D, DG and Mathlib are frozen reference boundaries under the clarified scoped rule. Reference source roots are the original project's `stable435/formal/Poincare4D`, `stable435/differential-geometry/DifferentialGeometry`, and `stable435/differential-geometry/.lake/packages/mathlib/Mathlib`. The canonical preservation baseline is `611ef5cffea2c42b666ac9d690cf3b0d47e70126`; DG upstream is `fd2f07fba4c6c102ba626c59153ad98da8f0d442` with the already preserved compatibility patch; pinned Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`. These are explicit inherited reference pins, not fresh source/object validations; the tested author environment remains the supplied actual_proper_next_stage environment, not a newly reconstructed library.

Thus the scoped import plan is safe **after adding the two additional suppliers alongside shell+DS166**, while retaining the explicit fixed-package/reference boundaries. This does not claim a full historical source closure, source-to-object rebuild or full clean build.

Only read-only Git/source comparisons and source import-header inspection were used. No compiler, dependency rebuild, object contents/hashes, mathematical edits or Git mutations occurred. The early over-expanded historical/canonical traversal is preserved locally as excluded diagnostic evidence and superseded by this scoped report; its 917/420 counts and 44 ambiguous banks are not the scoped integration todo list, and those banks were not investigated further.

`scoped-closure.json` records the nine bounded source associations, exact fixed/integration blobs and import edges. `host-files.txt` is relative to the Codex repository root and excludes the over-expanded diagnostic files.
