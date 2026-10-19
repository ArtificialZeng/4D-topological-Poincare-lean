# DS063 — compact/closed radial clearance, real consumer in Claude geometry

Implement a reusable two-checkpoint Lean module NOW, using the already configured isolated deepseek-4 worktree. Exclusive writable scope: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-063-compact-radial-clearance/`. New module CompactRadialClearance.lean, namespace DS063CompactRadialClearance. No other author is writing this module. Do not modify other worktrees or shared math source; no nested agents or dependency rebuilds.

Concrete consumer: Claude WhiteheadUpperDiagonal.lean, fixed-layer positive radial clearance for finite tagged compact placed disks and finite future closed gap boxes. Claude owns actual disk geometry and is informed not to duplicate this generic lemma. These hypotheses are elementary compact/closed separation, not an assumed positive margin.

Checkpoint1: prove EXACTLY the following general theorem (names/argument order fixed):

```lean
 theorem exists_uniform_radial_clearance
    {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    (A : Set Z) (K : Set X) (F : Set ℝ)
    (spatial : Z → X) (height : Z → ℝ)
    (hA : IsCompact A) (hK : IsClosed K) (hF : IsClosed F)
    (hs : Continuous spatial) (hh : Continuous height)
    (havoid : ∀ x ∈ A, spatial x ∈ K → height x ∉ F) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, spatial x ∈ K →
      ∀ a ∈ F, r ≤ dist (height x) a
```

Checkpoint2: same result simultaneously for two arbitrary FINITE families, including empty families:

```lean
 theorem exists_finite_uniform_radial_clearance
    {Z X I J : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [Finite I] [Finite J]
    (A : I → Set Z) (K : J → Set X) (F : J → Set ℝ)
    (spatial : Z → X) (height : Z → ℝ)
    (hA : ∀ i, IsCompact (A i)) (hK : ∀ j, IsClosed (K j))
    (hF : ∀ j, IsClosed (F j))
    (hs : Continuous spatial) (hh : Continuous height)
    (havoid : ∀ i j x, x ∈ A i → spatial x ∈ K j → height x ∉ F j) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j x, x ∈ A i → spatial x ∈ K j →
      ∀ a ∈ F j, r ≤ dist (height x) a
```

Proof direction: A∩spatial⁻¹(K) is compact; its height image is compact and disjoint from closed F. Reuse Mathlib compact/closed metric separation to get positive distance. For checkpoint2 use the finite product I×J and a finite positive lower bound; handle empty cases honestly. No nonempty/bounded/compact-F/T2 assumptions may be added. F need only be closed; no positive distance is supplied as input.

Start with `import Mathlib.Topology.MetricSpace.ProperSpace`; add directly needed ordinary Mathlib imports if necessary. Relevant frozen source lookup root: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/`. Search compact-closed separation lemmas narrowly instead of reading the whole repository. No old Freedman context is needed for this elementary obligation.

Build command:
`python3 research/git_deepseek/DS-063-compact-radial-clearance/compile.py /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-063-compact-radial-clearance/CompactRadialClearance.lean CompactRadialClearance`

Print axioms for both endpoints; official435 actual build required. No sorry/admit/new axiom or weakened contract. Complete CP1 and continue CP2 without waiting for root review. If budget ends, retain real source and errors. After success write HANDOFF.md containing results, exact hypotheses, build receipt and unresolved issues. Host commits your exact scope after process completion: do not spend tool steps probing Git permissions. No install/account/API/security changes/public pushes.
