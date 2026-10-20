# DS095 — actual embedded Whitney boundary circle

Owner DeepSeek, slot deepseek-4, branch agent/deepseek-4.
Exclusive scope `research/git_deepseek/DS-095-actual-whitney-circle/`.
Prerequisite DS094 author proof `092c064dfbefb211c0269b308c12633e1794730e`;
its actual environment and objects are in the preceding task directory.
No old writer remains live. Preserve every prior task's files.

The actual two source arcs and endpoint-only intersection law are now PROVED.
The next real consumer is a genuine embedded circle in the SAME ambient X,
with exact parameter laws. This is still not a Whitney disk or move.

First prove the following reusable lemma (names may be scoped here):

```lean
open DifferentialGeometry.Topology

def firstHalf (s : unitInterval) : loopCircle := ((s.val/2 : ℝ) : loopCircle)
def secondHalf (s : unitInterval) : loopCircle := ((1-s.val/2 : ℝ) : loopCircle)

theorem exists_embedded_circle_of_two_arcs
    {X : Type} [TopologicalSpace X] [T2Space X] {x y : X}
    (γ δ : Path x y) (hγ : Function.Injective γ) (hδ : Function.Injective δ)
    (hcross : ∀s t, γ s=δ t ↔
      (s=0 ∧ t=0) ∨ (s=1 ∧ t=1)) :
    ∃e : C(loopCircle,X), IsClosedEmbedding e ∧
      (∀s,e (firstHalf s)=γ s) ∧
      (∀s,e (secondHalf s)=δ s) ∧
      Set.range e=Set.range γ ∪ Set.range δ
```

`loopCircle` is the existing actual quotient-circle type, not a new abstract
boundary certificate. Do not introduce a desired embedding as an assumption.
Use the ALREADY EXISTING quotient-loop implementation:

* Minimal import:
  `DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.BasedCircle`
* Namespace `DifferentialGeometry.Topology`:
  `pathToCircle (p : Path x x) : C(loopCircle,X)`;
  `pathToCircle_coe p (s : unitInterval)` evaluates it exactly on the original
  interval representative;
  `unitInterval_to_loopCircle_surjective` gives such a representative of every
  quotient-circle point;
  `pathToCircle_zero`, `continuous_pathToCircle` are already proved.
* Construct `e := pathToCircle (γ.trans δ.symm)`; do not reimplement AddCircle
  quotient continuity. Mathlib `Topology/Path.lean` has `Path.trans_apply`,
  `Path.trans_range`, `Path.symm_apply`, and the exact endpoint laws.
* Every original representative s∈[0,1] belongs to the first or second half.
  Rescale to `2*s` or `2*(1-s)`. Given the two exact half formulas, the paths'
  injectivity and hcross identify all coincident circle points. The seam 0=1
  is the existing period-one quotient identity, not equality of real numbers.
* Continuous+injective from compact loopCircle to Hausdorff X supplies the
  closed embedding. Do not assume local flatness from a topological embedding.

Then prove the actual DS094 consumer:
`exists_actual_parallel_whitney_boundary_circles`. Its original X/O/T/f/hf/
closed-embedding/normal-frame/radius/epsilon inputs are EXACTLY DS094's. It
internally invokes DS094 to choose one small normal value a and retain all
its actual transversality and finite-meeting conclusions. For every i and
distinct actual meetings p,q return the two DS094 source paths γ,δ and an
`e : C(loopCircle,X)` with:

```lean
IsClosedEmbedding e ∧
(∀s,e (firstHalf s)=normalSlice O T a (γ s)) ∧
(∀s,e (secondHalf s)=f i (δ s)) ∧
Set.range e=Set.range (normalSlice O T a ∘ γ) ∪ Set.range (f i ∘ δ)
```

The actual ambient endpoint equalities needed for `Path.cast` come from p,q
being actual meetings. Actual injections are compositions of DS094's source
arc injections with the proved normalSlice/f closed embeddings. No chosen a,
finite list, desired arcs, desired circle, or sign pairing is a new original
input. Keep actual γ,δ source domains in the final existential if useful.

Minimal reading is this packet, the DS094 theorem source and the named
BasedCircle/Path APIs. Search only a named `.lean` file for a concrete compiler
error; no repository census, old proof reimplementation or unchanged library
rebuild. Reuse the DS094 environment, prepending this new objects bank. Write
main source early and compile; do not spend the call exploring other routes.

After BOTH generic and actual consumer compile, compile an all-owned
standard-three-axiom/safety audit. BEFORE optional linter or documentation
improvements, write the truthful exact READY_FOR_COMMIT.json with all changed
Lean sources, successful source hashes and build/log receipts. All .lean
probes must be compiled/listed or preserved with an explicitly documented
non-source extension. Host performs exact allowed-path Git commit. No sorry,
admit, unsafe/partial escape or new mathematical axiom.

The consumer gives an embedded actual topological Whitney-boundary circle.
Opposite signs, smoothness/local-flatness, nullhomotopy in the correct working
space, Whitney disk, framing, disk embedding, moves, cancellation and the
original Poincare theorem remain distinct unproved inputs.
