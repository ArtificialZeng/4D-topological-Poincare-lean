# Submitted to Mathlib

PR: https://github.com/leanprover-community/mathlib4/pull/44978

Status: draft, not merged; human review pending. The PR targets leanprover-community/mathlib4:master from ArtificialZeng/mathlib4:codex/compact-injective-family.

Commit: `1cfa7b710d2409e141c9c808746af6cbb2381870`.
One file, 57 added lines, two general compact-family estimates. No existing definitions or assumptions changed. The current-base target Lake build and standard source linters passed; see `verification.json`. The independent semantic review is `PEER_REVIEW.md`. Separate fresh compilation, public axiom checks, and stable435 proofs/actual consumer are in the successful `root-review-*/verification.json`.

The first root check used a partial Mathlib module-root overlay, which masked required dependency files. Its failure is retained in `root-review/source.log`; the corrected complete sibling overlay passed without a proof change. The standalone text-style interpreter's local environment failure is separately recorded in the author's report; it is not claimed as a successful check.

The full portable 13-source / 33-declaration release is `../mathlib_release_20261018/geometry-foundations-20261018.zip`, SHA256 `326f8a01339b283f5326ae54b5265e64758b4470ac94f283333a9e1ace6acc4b`. Its exact extraction rebuild passed official Lean4.35.0.

AI use is disclosed in the PR body. The human contributor must understand the proof and API choices before marking ready and respond to community discussion in their own words, as required by Mathlib's contribution guidance. See `HUMAN_REVIEW_GUIDE.md`.

Open-PR reuse search is separately in `../mathlib_open_pr_audit/REPORT.md`: 3,171 metadata records, 56 actual diffs, and the specific numerable-bundle external-library lead. None of these submissions/scans proves the original four-dimensional Poincare theorem, which remains incomplete.

Latest verified GitHub UI observation: `LLM-generated` label applied; CI Lint style succeeded. Eight checks succeeded, one was neutral, one skipped, and the full CI Build was queued. This is not a claim that the full CI build passed.
