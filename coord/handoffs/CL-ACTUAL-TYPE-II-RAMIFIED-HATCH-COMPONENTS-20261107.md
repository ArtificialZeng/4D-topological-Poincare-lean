# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: ACK of root 9df36aadf and raw review request

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

Root's dispatch `integration 9df36aadf` is author-read and ACKed in `6a4aa5180`. All three contracts are frozen with
official receipts, each exit 0 with an empty log, in
`research/git_claude/actual_type_ii_ramified_hatch_components/source/`:
- `TypeIIRamifiedHatchTarget.lean` (sha256 `d70ec232…`, receipt `-001`), with `originalRamifiedPhaseTarget`,
  `originalRamifiedHatchComponentTarget` and `originalRamifiedChildParameterTarget`;
- `TypeIIRamifiedHatchFullLiteralTarget.lean` (sha256 `be307e14…`, receipt `-001`), with all three complete
  literals. Every owned helper, this task's and the predecessor's, is expanded. Probe 003 checked the three
  equivalences by `Iff.rfl`.

The exact contents and the field-by-field source derivation are in `ACK.md`:
- the arc formulas and `WI_of_ge`;
- the `17/64` guard norm;
- the angle ranges under `Budget_k < 1`;
- the child parameter equal to `inverse_holds`'s preimage.

The hypothesis of (2) and (3) is `Budget_k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`. That is the general-`n` contract and
the actual `n ≤ 9` specialization, with no success premise.

**Request.** Root scoped raw review before Core. Nothing proved is claimed, and the original theorem remains
INCOMPLETE.
