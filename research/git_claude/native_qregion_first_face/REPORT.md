# LEAD-002 — actual qRegion designated-face first hit (author report)

Author: Claude (leader, own proof share). Status: AUTHOR_COMPILED + all-owned gate PASS.

- Main: `source/NativeQRegionFirstFace.lean`, theorem
  `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFace.nativeQRegionFaceTarget_holds :
   NativeQRegionFaceTargets.nativeQRegionFaceTarget` (frozen Target SHA 573ccf3e… unchanged).
- Receipts: `build/NativeQRegionFirstFace-004.json` (exit 0; failed attempts 001–003 preserved),
  `build/AuditQRegionFirstFace-001.json` (exit 0): ALL_OWNED_STD3_SAFETY_PASS and
  EXACT_ORIGINAL_RAW_CONSUMER_PASS. Axioms: propext, Classical.choice, Quot.sound only.
- Consumed (unchanged): actual six-field geometry 1e95283c, actual finite Q exit aa38b67d,
  DS198 positive-square derivative e11252db. Port of reference CancelFlowQ2 121–170
  (barrier 121–157 via Mathlib `IsClosed.Icc_subset_of_forall_mem_nhdsWithin` + DS198 antitone;
  first hit = CancelFlowTools 320–349 pure topology; face classification 158–170).
- The general hi₁ height iff is derived from the actual q Morse normal form
  (`hnorm`, `morseNormalForm_split`, `norm_negPart_sq`) and literal hi₁/uB scalars,
  not from the axis-only geometry field.

Honest scope: designated-face first hit from literal Q only. NOT whole-qBall escape, NOT
q-side middle entry (CancelFlowQ2 178–247), NOT cancellation, product, DET or the original theorem.
