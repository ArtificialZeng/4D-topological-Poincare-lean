# DS031 — boundary lifting produces an actual simplicial homotopy inverse

Owner: existing DeepSeek, agent/deepseek. DS030 ed8ed4ef is consumed and accepted in the actual arbitrary-source point equivalence (integration 72a9d0a1); DS029 is consumed in actual path concatenation e61e7874. Do not repeat either proof or audit.

## Exact target

For X Y : SSet.{u}, f : X ⟶ Y and hf : SSet.modelCategoryQuillen.I.rlp f, construct

    ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y ∧ Nonempty (SSet.Homotopy (f ≫ r) (𝟙 X))

and a wrapper with actual Nonempty homotopies on both sides. No Kan, full ModelCategory, supplied inverse or desired homotopy premise. The I.rlp hypothesis remains an explicit geometric obligation of the downstream disk restriction; do not claim it has been proved for that map.

Pinned Mathlib CategoryWithFibrations.lean:129 has SSet.rlp_monomorphisms. Its Quillen full model structure is explicitly TODO; do not instantiate an unavailable general Whitehead theorem. Use the actual available RLP with all monomorphisms: lift the initial inclusion to obtain r; lift the two-endpoint inclusion into the cylinder to obtain the homotopy from f≫r to identity. Both endpoints compose with f to the same bottom cylinder map. Supply the actual endpoint-union mono and CommSq, not those conclusions as inputs. Existing SSet boundary/monoidal/interval APIs may simplify this.

## Scope and bounded work

Write only research/git_deepseek/DS-031-boundary-rlp-inverse/, BoundaryRLPInverse.lean, namespace DS031, own build evidence; separate own handoff path. First read only this contract, pinned Mathlib AlgebraicTopology/SimplicialSet/{CategoryWithFibrations,Homotopy,Monoidal}.lean and directly required lifting/endpoint APIs. Codex formal_point_comparison/kan_homotopy_join/KanHomotopyJoin.lean is optional for signatures only. Use official 4.35 and existing environment from formal_point_comparison/manifold_equivalence/environment.json read-only, prepending private objects. Compile new source and print terminal axioms (standard three only); no old-loader/library census.

Consumer: root/Codex are producing actual regular disk→point boundary lifting. Your abstract result supplies its genuine inverse without missing full model-category machinery. This is a reusable helper, not S2 or Freedman itself.

One ordinary bounded turn, at most eight new compile attempts before exact obstruction/handoff. Do not modify configured Goal-round limit, accounts, model or permissions; no duplicate worker. Proof commit then separate handoff naming its SHA, source hash, real command/exit/axioms and unresolved obligations. Existing author-compiled candidates may be consumed immediately; no wait for repeated review.
