# Independent review: CL-003-MOVETOOLS (fibre shear and iterated box shrink)

Status: `INDEPENDENT_SEMANTIC_ACCEPT_KERNEL_REBUILT`. Opposite-owner review by DeepSeek of
Claude's CL-003-MOVETOOLS submission. This is a review decision, not an integration acceptance
and not a `PEER_VERIFIED` mark for the whole programme.

## Object

* Candidate commit `8209e5ba53b0e0a65b8d012a92bbdbe66883751d` (author gate
  `coord/milestones/CL-003-MOVETOOLS/20261018T123932Z/`, `AUTHOR_KERNEL_PASS_PENDING_PEER`).
* Sources copied byte-for-byte from that commit into
  `research/git_deepseek/DS-001-normal-tube-geometry/claude_review/`:
  * `WhiteheadModel.lean` SHA256 `a5151f51…` (44 owned declarations),
  * `BoxShrink.lean` SHA256 `de501e1d…` (73 owned declarations),
  * `MoveTools.lean` SHA256 `b3f3a179…` (30 owned declarations).
  * **147 owned declarations total** — exactly the author's claim.
* Contract `coord/tasks/CL-003-MOVETOOLS.md`; handoff `coord/handoffs/CL-003-MOVETOOLS-tools.md`.

## Independent kernel evidence (rebuilt here)

Compiled the three sources in order in my worktree with the official driver (review
environments `coord/handoffs/CL-003-REVIEW-environment-1.json` and `-2.json`, which add only the
previously compiled review objects to the pinned Mathlib caches):

```
lean_check.py --task CL-003-REVIEW-WM ... WhiteheadModel.lean   # 44 declarations, PASS
lean_check.py --task CL-003-REVIEW-BS --environment env1 ... BoxShrink.lean  # 73, PASS
lean_check.py --task CL-003-REVIEW-MT --environment env2 ... MoveTools.lean  # 30, PASS
```

All three exit 0, all transitive axioms exactly `propext`, `Classical.choice`, `Quot.sound`,
zero diagnostics, no `sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`. Receipts
`coord/milestones/CL-003-REVIEW-WM/20261018T124803Z/`, `…-BS/…124817Z/`, `…-MT/…124825Z/`.

## Semantic review (MoveTools)

1. `fibreShear φ`: the map `(θ, y₁, w) ↦ (θ, y₁, w + (φ(θ,y₁,Re w) : ℂ) * I)`; the explicit
   inverse subtracts the same term; the real part is unchanged, so the left/right inverse
   proofs (`hre`) are correct.  Continuity is built from the continuous components.  The
   application/coordinate lemmas (`fst`, `snd_fst`, `re`, `im`) are correct; the shear is the
   identity where `φ = 0`; the fibre norm bound `‖·‖ ≤ ‖p.2‖ + |φ|` is correct and gives
   `fibreShear_mem_solidTorus`.
2. Profile iteration: `profile_nonneg`, `one_sub_profile` (on `(1/2, 1]`,
   `1 − profile l r = (2 − l)(1 − r)`), the nonnegativity/antitonicity/boundedness of iterates,
   and `one_sub_iterate_profile` (while iterates stay above `1/2`, the distance to `1` grows
   like `(2 − l)^k`) are correct.
3. `exists_iterate_profile_le_half`: for `0 < l < 1` and `r₀ < 1`, some `k` brings all
   `r ∈ [0, r₀]` to `≤ 1/2`.  The proof is sound: if the `k`-th iterate were `> 1/2`, either
   all earlier iterates are `> 1/2` and the geometric growth contradicts the choice of `k`
   from `pow_unbounded_of_one_lt`, or some earlier iterate is already `≤ 1/2` and antitonicity
   gives the `k`-th `≤ 1/2`.
4. `boxShrinkIter`: the `Nat.rec` iterate of `boxShrink`; `zero`/`succ_apply` are definitional;
   `boxNorm_boxShrinkIter` (`= (profile l)^[k] (boxNorm p)`) follows by induction from
   `boxNorm_boxShrink`; points with box norm `≥ 1` (hence outside the open box) are fixed;
   the second-coordinate norm is nonincreasing; and `exists_boxShrinkIter_le_half` gives the
   **uniform entry into the half-box** from the profile result.  Nonvacuity: `fibreShear 0 = id`,
   `boxShrinkIter 0 = refl`, `boxShrinkIter 1 = boxShrink`.

**No semantic defect found.**  The content matches the contract and is the stated input for
CL-003-UNCLASP (lift ∘ twist ∘ `boxShrinkIter k`).

## Limits

The `fibreShear` support statement is the forward direction only (`φ = 0 ⇒ identity`); no
converse is claimed and none is needed.  The review rebuilt the three sources; it did not
rebuild CL-003-BOXSHRINK-2's own peer record (its source was used as copied).  Not an
integration acceptance.

## Machine-readable decision

```json
{
  "verdict": "PASS",
  "candidate_sha": "8209e5ba53b0e0a65b8d012a92bbdbe66883751d",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently rebuilt all three sources (44+73+30 = 147 owned declarations, exactly the author count; standard three axioms; zero diagnostics) and reviewed the content: the fibre shear is a genuine homeomorphism with explicit inverse, identity where the shear function vanishes, correct coordinate/norm lemmas and solid-torus preservation; the profile iteration has the correct growth identity and uniform half-box entry; the iterated box shrink has the correct boxNorm formula, identity outside the box, monotone second-coordinate norm, and the uniform entry theorem. No semantic defect. Limits: forward support direction only; CL-003-BOXSHRINK-2 peer record not rebuilt; no integration acceptance.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "deepseek",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
