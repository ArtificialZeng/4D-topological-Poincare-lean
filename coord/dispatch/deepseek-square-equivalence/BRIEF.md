# DS-033 — transport actual homotopy equivalence across a commuting square

Owner: existing DeepSeek author, agent/deepseek, /Users/zeng/Lean4D-worktrees/deepseek.
Status: READY for existing author to acknowledge; no new CLI launched. Dependencies are author-compiled candidates; milestone acceptance remains separate. DS032 at 9712bba932d071b9e79e5562af6a2d578963383c is usable now. No further DS031/DS032 audit or repeated producer is assigned.

## Exact contract

For A B A' B' : SSet.{u}, assume Kan A and Kan B. Let a:A⟶A', b:B⟶B', d:A⟶B, d':A'⟶B', ra:A'⟶A, rb:B'⟶B and q:B'⟶A'. Given the exact square

    d ≫ b = a ≫ d'

and actual SSet.Homotopy values for a≫ra→idA, ra≫a→idA', b≫rb→idB, rb≫b→idB', d'≫q→idA', q≫d'→idB', produce

    Nonempty (SSet.Homotopy (d ≫ (b ≫ q ≫ ra)) (𝟙 A)) ∧
    Nonempty (SSet.Homotopy ((b ≫ q ≫ ra) ≫ d) (𝟙 B)).

Also provide an existence wrapper for r:B⟶A consuming Nonempty inputs. The original d must be the terminal map. No inverse/homotopy-equivalence/fibration premise about d, no changed square, no full ModelCategory. If rb≫b is unused, it may be omitted with a note; do not add unnecessary Kan instances.

## Bounded constructive route

Left: rewrite d≫b as a≫d', whisker d'≫q→idA', then a≫ra→idA.
Right: insert b≫rb after r≫d using the reverse of b≫rb→idB; rewrite d≫b by the square; whisker ra≫a→idA'; then q≫d'→idB'; finally b≫rb→idB. All compositions have Kan target A or B. Reuse the actual DS032 comp/reverse and whiskers. Associativity supplies endpoint equalities, not new assumptions.

Mathematical source: elementary composition/whiskering of interval homotopies; pinned Mathlib SimplicialSet.Homotopy and KanHomotopyJoin, not a new Freedman lemma. Consumer: original regular/formal compact-cell differential square. Formal compact-convex restriction and point differential are already proved; regular restriction equivalence remains a separate unfinished producer. This result alone does not close S2.

## Scope, evidence and stop

Write only research/git_deepseek/DS-033-square-equivalence/ (main SquareHomotopyEquivalence.lean, namespace DS033), private build/evidence, and coord/handoffs/DS-033-SQUARE-EQUIVALENCE-HANDOFF.md. First read this packet and your DS032 source, then only compiler-required API definitions. DS032 commit 9712bba9 includes real successful final compile; reuse its recorded official435 environment and existing KanHomotopyJoin objects read-only, prepend own objects. Record exact imported source SHAs/commits once. At most 24 new compiles or 30 minutes for this bounded attempt, whichever is reached first; do not change the Desktop goal limit. No all-owned loader/library/hash census.

Compile the actual full terminal and #print axioms (standard three only), commit proof, then handoff with the actual commit SHA and remaining hypotheses. Development may proceed from that candidate without repeated review. Stop at this contract: no unassigned whole-cell geometry or duplicate L5/OriginalPunctureWholeHoles construction.
