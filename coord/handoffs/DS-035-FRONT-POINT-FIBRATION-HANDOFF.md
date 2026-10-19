# DS-035 handoff — actual whole-front preservation and regular disk→point fibration

**Source**: `research/git_deepseek/DS-035-front-point-fibration/DS035PointRestrictionLift.lean`
(namespace `DS035`), the frozen Codex consumer `EuclideanPointRestrictionLift.lean` from checkpoint
`141b40bd` with only three mechanical changes: the first import is now `PointAmbientRepair`, the
producer namespace is `LashofPointAmbientRepair` (Codex's `ac11fad2` actual producer, used directly),
and the consumer namespace is `DS035`.
**Environment**: `ac11fad2`'s recorded official435 LEAN_PATH with the read-only
`point_ambient_repair/objects` prepended; own objects in `/tmp/ds35`.
**Evidence**: `coord/handoffs/DS-035-EVIDENCE.md` (measured UTC window, both compile durations, the
exit-0 run, the four terminal axiom lines and the source SHA256).

## Result — the frozen consumer compiled **as is**

Attempt 2 was **exit 0** with no source change beyond the three renames, and all four terminals have
the standard three axioms:

```lean
theorem exists_front_preserving_lift (h4) (k) (V U) (x₀) (f : RegularFamily (Cube k) V E)
    (g : RegularFamily (Cube k × unitInterval) U E)
    (hfg : AgreeNear {x₀} f.eval (g.along (front k))) :
    ∃ F : RegularFamily (Cube k × unitInterval) V E,
      (∀ p x, F.eval ((p,0),x) = f.eval (p,x)) ∧ AgreeNear {x₀} F.eval g.eval
theorem neighborhood_lift_point (h4) (K) (x₀) : LashofNeighborhoodLiftTransport.NeighborhoodLiftOn E E K {x₀}
theorem standard_face_lifting_point (h4) (K) (x₀) (hxK) :
    LashofLocalStandardFaces.StandardFaceLifting E E K {x₀} hxK
theorem disk_point_restriction_fibration (h4) :
    Fibration (LashofRegularGermSSet.restriction (Q := E)
      (LashofRegularDiskBoundary.origin_subset_disk (E := E)))
```

The front-preserving lift is the actual family `F` on the **entire** original `V` with
`F.eval ((p,0),x) = f.eval (p,x)` for every front parameter `p` and `x : V` (not only the zero
vertex), and `AgreeNear {x₀} F.eval g.eval`; the construction keeps the draft's non-trivial
renormalization `B(p,t)` composed with the inverse `B(p,0)` and the literal original `f` on `V`.
The final fibration is for the original unit closed ball and origin, under `finrank E = 4` and the
ambient instances only.

## Assumptions / limits

No supplied `F` or ambient-extension premise; no desired lifting or fibration assumed.  The actual
fibration is the output; no boundary RLP, homotopy equivalence or S2 follows from this alone, and no
global smoothing or Freedman claim is made.  No other worktree's source was edited; the frozen
Codex scopes are untouched.  No unchanged-library rebuild, blanket hash census or routine review.

## Measured budget

Started 2026-10-19T02:46:44Z; compile 1 at 02:46:54–02:46:59Z (5 s), compile 2 at 02:47:02–02:47:05Z
(3 s, exit 0).  **2 of 24 compiles**, **8 s of compile time**, so the 30-minute bound was not
exhausted and is not claimed to be.  The old 256-round Goal, accounts, model and permissions were
not modified; no overlapping worker was launched.
