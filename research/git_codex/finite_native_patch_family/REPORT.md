# Actual finite native chart-patch master family

## Delivered mathematical object

Namespace: `Poincare4D.FiniteNativePatchFamily`.
`Parameters n := Fin n → Ambient` with `Ambient = ℂ × ℂ`.
The definitions are the actual original chart perturbations:

```lean
patchStep e ρ i v f := (e i).patchMap f (fun x => e i (f x) - ρ i x • v i)
orderedFamily e ρ d l v := l.foldl (fun f i => patchStep e ρ i v f) d
prefixFamily e ρ d k := orderedFamily e ρ d ((List.finRange n).take k)
masterFamily e ρ d := orderedFamily e ρ d (List.finRange n)
```

`finiteNativePatchFamilyTarget_holds` proves the frozen exact target from original
smooth d, the given finite actual charts e, smooth scalar bumps, compact K_i containing
their actual supports, `d(K_i) ⊆ e_i.source`, and the original bump bounds.
It derives one OPEN parameter neighborhood V containing zero such that:

- Every actual prefix k=0,…,n is jointly smooth on V × the **entire** complex source.
- Every intermediate prefix, for every v∈V, maps every original future K_j into the original e_j.source.
- Each current translated coordinate lies in the actual e_i.target wherever the current prefix is in its source.
- The actual master at zero is d on the whole source.
- The actual master is fixed off the union of the original topological supports, for **all** parameters.

No successful smooth family, uniform chart containment, local embedding family, or desired product
is a raw input. No Boundaryless instance, global metric embedding of X, or chart covering all of X is used.
The bump bound is retained in the original target; the compact-tube proof in fact does not need it.
The conclusion includes n=0, empty supports and empty K_i.

## Real proof chain

`compact_parameter_open_tube` uses the compact-set neighborhood-product theorem:
actual pointwise continuity at (0,x), x∈K, and old open membership give one parameter neighborhood.
`exists_patch_step_control` applies this separately to the old family on K_i and the actual translated coordinates.
Outside K_i the scalar bump vanishes, so the translation is literally the original coordinate.
`exists_smooth_patch_step` invokes the original `PartialDiffeomorph.contMDiffOn_patchMap` on
parameter × source, with its closed support and all target/source conditions genuinely supplied.
`exists_ordered_joint_smooth` inducts on the actual finite fold; it does not replace the family.
`exists_finite_family_control` derives all future compact chart constraints from original zero-parameter data.
The final intersects the finitely many prefix neighborhoods, retaining all intermediate-stage conclusions.

## Exact equations for the finite coordinate chooser

`FinitePatchPrefixEquations` provides actual function equalities:

- `prefix_length`: prefix n equals the actual master.
- `prefix_succ i v`: prefix (i.val+1) equals patchStep i of the SAME prefix i.
- `prefix_update_before i v w`: updating coordinate i leaves the OLD prefix i unchanged.
- `master_eq_prefix_of_tail_zero k v`: if all j with k≤j.val have v_j=0, master v equals prefix k v.
- `master_after_coordinate_update i v w`: if all later v_j vanish, then

```lean
masterFamily e ρ d (Function.update v i w) =
  (e i).patchMap (prefixFamily e ρ d i.val v)
    (fun x => e i (prefixFamily e ρ d i.val v x) - ρ i x • w)
```

These algebraic equalities hold without smallness assumptions: zero-entry patches are exactly inactive.
They connect the finite master to a fixed-bump Sard step while keeping every earlier parameter unchanged.

`exists_master_uniform_near_diagonal` is a genuine downstream consumer of the previously proved
`parametric_uniform_separation`: construct the finite family FIRST, THEN choose its uniform epsilon.
For an originally immersed compact S with original interior images, it produces a common smaller OPEN
parameter neighborhood with uniform near-diagonal injectivity and all prefix/future chart constraints.
It does not reprove rank stability, Sard, or genericity, and introduces no epsilon-dependent family definition.

## Actual builds and ownership

Frozen target: `FinitePatchFamilyTarget-002`; actual whole-fold smoothness: `FiniteMasterJointSmooth-001`;
raw Final: `FinitePatchFamilyFinal-001`; prefix/update equations: `FinitePatchPrefixEquations-002`;
expanded raw consumer: `FinitePatchFamilyConsumer-001`; near-diagonal consumer: `FiniteMasterNearDiagonal-001`.
All exited 0. Exact hashes and the full std3/safety gate are recorded in `VERIFICATION.json`.
`AuditFiniteNativePatchFamily-001` exited 0: **ALL49 PASS** (38 authored, 11 original vendor), including generated declarations.
Warnings are only unused section assumptions and one unnecessary-simpa style suggestion.

The pinned `DifferentialGeometry.Topology.Manifold.MapPerturbation` object was absent.
Only its **byte-identical** original source was compiled in this scope's PRIVATE overlay;
original library objects are linked read-only to avoid package-root shadowing. No foreign source/object was overwritten.
Its exact compile receipt is `build/DifferentialGeometry.Topology.Manifold.json`.
All other mathematical dependencies were reused; no dependency-library rebuild was performed.
`SUPPLIER_PINS.json` binds the original and private source bytes.
`environment/prepare_overlay.py` reproduces only the private read-only links without overwriting existing files;
run it before replaying the private original-module build and then the authored modules in receipt order.

Gate: `AuditFiniteNativePatchFamily` audits every declaration in all nine authored mathematical modules
PLUS the private unmodified original MapPerturbation module, including private/generated declarations.
It allows only propext/Classical.choice/Quot.sound and rejects owned axioms, unsafe, partial, implementedBy.
No Git operation, new model call, or source edit outside this scope was performed.

## Honest remaining work

This MASTER FAMILY task has no remaining mathematical gap after the recorded gate passes.
Finite original self-pair cover production, local fixed-bump Sard, global finite coordinate selection,
self-transversality/no triples, global disk framing, DET and the Freedman theorem are not proved here.
Independent milestone semantics acceptance and Git integration belong to the parent.
