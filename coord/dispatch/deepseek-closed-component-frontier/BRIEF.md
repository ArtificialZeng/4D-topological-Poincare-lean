# DS-121-CLOSED-COMPONENT-FRONTIER
Owner DeepSeek. Independent successor; previous DS120 complete. Worktree /Users/zeng/Lean4D-worktrees/deepseek-4, branch agent/deepseek-4. Exclusive scope research/git_deepseek/DS-121-closed-component-frontier/. No Git/source edits elsewhere.

## Exact Lean obligation
Import Mathlib.Topology.Connected.LocallyConnected (and its required existing imports only). Namespace Poincare4D.ClosedComponentFrontier. For {X : Type*} [TopologicalSpace X] [ConnectedSpace X], S : Set X, hS : IsClosed S, hproper : S ≠ Set.univ, x : S, and hlocal : IsOpen (connectedComponent x) (the intrinsic component in S), PROVE:

((connectedComponentIn S (x : X)) ∩ frontier S).Nonempty.

No desired frontier witness or ambient-open-component premise. No assumption LocallyConnectedSpace S. Helper: if that component avoids frontier S, it is ambient open. Closedness follows by hS.isClosedMap_subtype_val.

## Real consumer and literature
Freedman1982 printed440-441: finite actual boundary components control remaining original noncompact tail components before finite 1-handle exchanges. DS119/120 proved the actual frontier compact/LC/finite; root owns the original-R instantiation/finite-tail-components consumer. Current task supplies missing closed-tail component meets frontier lemma, not the earlier OPEN complement compact-hole theorem. Not a handle exchange/Whitney/DET/product theorem. Nonvacuous e.g. closed ray in R with intrinsic open components.

## Verified API and proof route (avoid inventory)
connectedComponentIn_eq_image x.property : connectedComponentIn S x.val = Subtype.val '' connectedComponent x.
isClosed_connectedComponent : IsClosed (connectedComponent x).
hS.isClosedMap_subtype_val maps this closed component to ambient closed C.
isOpen_induced_iff : IsOpen T ↔ ∃ V, IsOpen V ∧ f ⁻¹' V = T. Apply intrinsic hlocal to obtain ambient open V and C = S ∩ V.
If C misses frontier S, then C⊆interior S (use hS.closure_eq and frontier=closure\interior). Thus C = V ∩ interior S, ambient open.
C contains x. Its ambient clopen property and IsClopen.eq_univ (requires nonempty) force C=univ by ConnectedSpace X, contradict C⊆S and hproper.
Prove direct lemma with hlocal for this x; optional global all-components version only if actually needed. Do not reprove DS119/120, collar or density.

## Execution and budget
FIRST tool create actual source, own environment/build helper/.gitignore then compile. Reuse existing DS116 environment /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-116-instant-push-clopen-locus/environment.json (if exact filename differs, inspect ONLY that directory). Prepend own objects; no dependency rebuild/download. Official4.35 toolchain from that environment. Existing DS120 build helper shows source-root layout if useful.
Reserve final6 tool steps for audit and handoff. One all-owned transitive axiom audit: standard propext/Classical.choice/Quot.sound only, no sorry/admit/new axiom/unsafe/partial. Record source-bound successful PRIMARY math receipt, not just Audit. Author candidate immediately usable, independent review at later milestone.
Write REPORT.md and READY_FOR_COMMIT.json with task_id, files LIST of every own Lean/receipt/log/helper/report/manifest (EXCLUDE .gitignore), source_files DICT of full repo-relative Lean paths to SHA256, build actual primary successful receipt object, next_step. Reinclude !build/*.log in own .gitignore for host. Do not run Git; guarded host commits. No parallel/model subprocess. No broad project scan. If exact statement invalid report concrete counterexample; never say original Poincare/known DET is an open mathematical problem.
