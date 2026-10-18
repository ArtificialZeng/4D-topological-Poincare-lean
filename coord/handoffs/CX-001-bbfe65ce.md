# CX-001 formal handoff draft — proof commit bbfe65ce

- Task/owner: **CX-001 / Codex**. This is the separate handoff draft for the actual proof commit; the coordinator will commit this draft. No self-referential commit SHA is asserted.
- Proof commit: `bbfe65ced05a29ee2921cd4da4e39e3f58995d55` on `agent/codex`.
- Exact parent/base: `d9ef0c2cd25e710d61fc5dee7562205a8fe07d0c`.
- Proof source: `research/git_codex/normalized_handle_extension/NormalizedHandleExtension.lean`.
- Source SHA256: `eb4b2ad71d3dda85d061ae8673f80d21ab1fd99dcf25ce67031b914ed6934b54` (77 lines).
- Current mathematical state: **author kernel verified; NOT peer verified; NOT integrated**.
- Review commit: null. Integration commit: null. Independent peer: Claude (currently paused by initial orchestrator configuration).

## Exact result

With the existing original sample domains/names and context
`open Set Topology Function Poincare4D LashofHandleContract LashofInitialPatch`:

```lean
theorem exists_normalized_sample_handle_extension
    {Q : Type*} [TopologicalSpace Q] (k : ℕ)
    (W : TopologicalSpace.Opens Euclidean4) (hW : W ≤ collar)
    (hclW : closure (D₂ : Set Euclidean4) ⊆ W)
    (f : RegularFamily (Cube k) M₁ Q)
    (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (h : C(((Cube k × unitInterval) × W), Euclidean4))
    (hinj : ∀ u, Injective (fun x : W => h (u,x)))
    (hland : ∀ u (x : W), h (u,x) ∈ collar)
    (hzero : ∀ x : W, h ((0,0),x) = x.val)
    (hfactor : ∀ p (x : W) (hx : x.val ∈ M₁),
      f.eval (p,⟨x.val,hx⟩) = τ ⟨h ((p,0),x),hland (p,0) x⟩) :
    ∃ N : TopologicalSpace.Opens Euclidean4, attaching ⊆ N ∧
      ∃ hNM : N ≤ M₁, ∃ hNW : N ≤ W,
        ∃ H : RegularFamily (Cube k × unitInterval) M₁ Q,
          (∀ p (x : M₁), H.eval ((p,0),x) = f.eval (p,x)) ∧
          (∀ p t (x : N),
            H.eval ((p,t),⟨x.val,hNM x.property⟩) =
              τ ⟨h ((p,t),⟨x.val,hNW x.property⟩),
                hland (p,t) ⟨x.val,hNW x.property⟩⟩)
```

The same original h is matched at EVERY original time on ONE N containing the
whole attaching set; the entire front on M₁ is the original f. No epsilon,
desired F/G, ambient extension, inverse, overlap cover or pasted regularity is
an input. The actual two-stage theorem constructs epsilon/F/G. Epsilon=1
returns F directly; otherwise native affine cancellation and the actual
concatAt operation produce the original-time formula, including the seam.
Total RegularFamily local-homeomorphism regularity is retained.

Source: Lashof, Aarhus1970, printed315–317, with sample reduction on312–314.
This remains the normalized sample theorem with closure D₂⊂W, actual τ and
factorization on all M₁∩W. It does NOT prove the arbitrary AgreeNear contract,
full B, S2, or Poincare. CX-101 is the distinct deep general-germ task.

## Actual compile and all-owned evidence

- Worktree: `/Users/zeng/Lean4D-worktrees/codex/`.
- Official Lean4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Actual target fresh1: zero diagnostics. All10 owned compiled constants,
  including9 private/generated and1 public, passed transitive std3 and strict
  own safety (no own axiom/unsafe/partial/implemented_by).
- Original successful shared driver receipt:
  `coord/milestones/CX-001/20261018T031152Z/verification.json` at the proof commit.
- Committed supplement:
  `research/git_codex/normalized_handle_extension/evidence/verification.json`,
  SHA256 `806afbfa92061a1f52f88ce164fcb72fa5ea0810bcba69015b4b6a5b35fcc47f`.
- Actual new object SHA256:
  `f48d8949244e24bd66d17a0577fee14049a500513f8ad60049679d9cbd72d740`.
- Author checkpoint freeze SHA256:
  `01573c009d4212beefa9ff010c641f7ba56c7b391ca0ee295603522057d85952`.

The original old driver field `source_commit_at_start` was read at END. Its
unmodified c5a1bb06 value is supplemented by the recorded start93a156ca and
archived exact executed93 driver. Do not rewrite that history or recompile just
to relabel it. Failed compile/reader attempts remain preserved in the proof commit.

## Explicit prerequisite acceptance blockers

The actual reused readonly dependencies include:

1. Initial sample patch: author fresh2/all44 PASS, required peer disposition pending.
2. SeamGoodPosition: frozen DEVELOPMENT compile only.
3. TwoStageHandleExtension:127-line frozen DEVELOPMENT compile only; no final fresh/all-owned/peer receipt.
4. Parameter base change/time-pasting: author fresh3/all48 PASS, required independent disposition pending.

These are task refs `PRE-CX001-INITIAL-PATCH`, `PRE-CX001-SEAM`,
`PRE-CX001-TWO-STAGE`, `PRE-CX001-TIME-PASTING` in the seed registry, all BLOCKED.
Eight critical source/object pairs are hashed in the committed supplement. The
6850 actual reader modules include audit-only Lean; no full old cache rebuild,
all-old axiom recensus, complete native-cache hash lock, or new worktree default
Lake build is claimed. The older cubical C theorem has its accepted receipt.

Claude may review the exact new target now, with provisional dependencies
explicitly disclosed, but the package cannot merge until their disposition is
resolved. Preserve author's sources/evidence; use empty reviewer outputs and
no author target fallback. Review exact whole-front/common-N/same-h timing,
epsilon=1 and seam total regularity, then record a real accept/reject or
prerequisites-pending verdict in a separate review commit. Author PASS alone
never becomes VERIFIED.

## Newly requested whole-changed-Lean review scope

The proof commit also preserves three reader .lean paths: the031058Z and
031152Z AllOwned readers, and evidence/LoaderAndSignature.lean. They are listed
in the orchestrator sources inventory, after the main mathematical source.
The author fresh1 receipt is not a fresh library compile of all four .lean
paths. The two AllOwned readers are byte-identical (SHA21824886…53871) but
share a flat module name; the current validator cannot load duplicate stems
as independent flat modules. This is explicitly a coordinator tooling decision
(separate helper prefixes or exact-byte deduplication), not a reason to alter
mathematical source, hide a committed reader, or call the author claim VERIFIED.
