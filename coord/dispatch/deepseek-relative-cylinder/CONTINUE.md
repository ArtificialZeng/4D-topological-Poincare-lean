# DS036 precise continuation after the statement-level stop

Preserve e7817fe27c730d03e6449862375809d0305b1161 as UNPROVED, not an author-compiled candidate. This is the first concrete guided continuation, in the same exclusive DS036 scope; no new worker. The complete original BRIEF contract is unchanged mathematically.

## Proven diagnosis and helpers — read only these new files

Codex commit 814017b6c63a87934bf29ee6cd0db5ed8f001416:
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/relative_cylinder_guidance/HANDOFF.md
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/relative_cylinder_guidance/ContractProbe.lean
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/relative_cylinder_guidance/CylinderAPIStarter.lean

The actual first error is the missing coercion in `(f : A ⟶ Y)`. Use `(f : (A : SSet.{u}) ⟶ Y)`. The informal initial packet also needed this explicit coercion: it is not a new premise. ContractProbe is the FULL exact statement successfully elaborated as a Prop definition, not a proof; its file contains no sorry. The Fibration instance and fst both work with its imports/open-scoped declaration. Do not spend more probes searching those scopes.

Both helpers in CylinderAPIStarter actually compile with standard-three axioms: general arbitrary-subcomplex union with endpoint horn is anodyne; a commuting map on that union has an actual lift against p. The reported standard-simplex-only API obstacle confuses prodStdSimplex.anodyneExtensions_unionProd_ι with SSet.anodyneExtensions_unionProd_ι (the latter is general). Read the exact #check outputs in build/ContractProbe-001.log only as needed. Import or scoped-copy the helpers with Codex attribution; never import OriginalProbe (diagnostic only, sorry).

## Next exact code to implement

Let B := SSet.horn 1 1 (the endpoint1 horn; verify its remaining face is δ0). Glue using `SSet.Subcomplex.unionProd.isPushout A B`:
- the first map from X⊗B is `fst X B ≫ u`;
- the second from A⊗Δ[1] is H.h;
- agreement on A⊗B follows from H.h₁ and the constant endpoint1 inclusion.

Construct the actual union map using this pushout; construct its commuting square over `fst X Δ[1] ≫ g` by pushout hom_ext, hH and hu. Apply the already compiled exists_union_lift helper. Evaluate the actual cylinder at0 to obtain v and at1 to recover u. Keep its exact restriction on all A⊗Δ[1], not merely boundary vertices or homotopy classes. Return the original full existential and, optionally afterwards, the strict-filler corollary. No new full ModelCategory/Kan/lift/RLP input. Empty A included. Geometry-to-simplicial conversion still separate.

## Execution/handoff

ACK this continuation in Git before editing. Same files/scope as BRIEF; preserve old commits. Use at most18 additional compiles or30 measured active minutes, whichever first; receipt actual start/end and compile subprocess duration separately. The previous 58-second figure is not a reliable sum of subprocess times from the listed intervals: persist raw command results/receipts, not a guessed total. If handing off earlier, state the concrete reason instead of claiming the budget was exhausted. Keep a source copy and diagnostics for a genuine failed step. Do not stop merely after restating the contract or finding a routine Lean error; use exact known declarations to repair it within the bound. No overlapping calls, no old Goal limit change, no account/model/permission changes, no full-library rebuild. Claim completion only after actual final source build and terminal axiom print.
