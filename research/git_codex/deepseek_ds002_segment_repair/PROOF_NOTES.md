# Proof provenance and exact consumer

DeepSeek authored the draft geometric proof. Codex repaired only native Lean
elaboration/tactic usage in a copied new scope, following root's actual finite
whole-segment proof target. Exact original bytes and original source SHA are
frozen, and DRAFT_DIFF.patch records every repair. The original source,
DeepSeek worktree, Git, old cache and existing mathematical sources were not
modified. This is mixed author repair evidence, not independent acceptance.

The real theorem chooses z in the original nonempty open U outside the finite
union of affineSpan{a,b,u_i,v_i} and affineSpan{a,b}. Four-point affine spans
have direction dimension≤3, so are proper closed subsets of E4 with empty
interior. A finite induction removes such closed sets from open U, producing
an actual vertex rather than assuming it. The three-point dimension lemma is
retained and repaired too, though the current vertex uses the stronger
four-point avoidance and its dimension≤3 bound.

If a point q belongs both to [a,z] and a forbidden [u_i,v_i], then q≠a by the
actual endpoint avoidance. Collinearity of a,z,q and q in the forbidden span
places z in affineSpan{a,u_i,v_i}, contradicting chosen z. The right leg uses
the same real argument from b. If q≠z belonged to both new legs, the common
line(q,z) contains both a and b, contradicting z off line(a,b). Convexity of
U proves BOTH ENTIRE LEG containments in U; these already are public output
fields of the original main theorem. No redundant containment wrapper or
weakened desired-geometry input is introduced.

Actual changes: native Matrix.range_cons/range_empty and set singleton-union
identities replace nonexistent Fin.exists_fin_three/four and fragile finite
existential set-order simplification; remove ring after field_simp had already
closed its goal; remove one already-unused membership simp argument. No
hypothesis or conclusion is changed. No Fin4/square/circle/model replacement.

Calibration1 is a real nondegenerate forbidden segment between 2e0+e1 and
2e0−e1, with new endpoints0,e0 in ball0 4. The main theorem supplies the
actual vertex with whole-leg U containment, full-segment avoidance, exact
intersection and noncollinearity. A second calibration exercises Empty ι,
retaining the genuine noncollinear-vertex requirement. Both six named
calibration definitions/proofs are queried for standard3/safety.

Preserve limits: a parameterized injective Path is NOT constructed, nor are
local-flat corner charts, proper rays, locally finite global ray assembly,
normal tubes, or a TOP atlas in which all older ray pieces are affine. These
remain separate real consumers, not automatic consequences stated here.

Development full01 compiled with one unused-simp warning; full02 passed with
zero diagnostics. The first extra calibration had an unnecessary ring after
simp already solved the goal; that exact attempt/log is retained, and the
corrected calibration02 passes. Formal verification uses a NEW empty prefix
and audits all native module-owned declarations (including private/generated)
with strict safety and only the standard three axioms. Old selected source/
main bindings are fixed to the frozen relative_formal_front_peer bank and
reused read-only, not rebuilt or newly independently reviewed here.
