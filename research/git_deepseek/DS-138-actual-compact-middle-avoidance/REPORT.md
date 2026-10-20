# DS-138 actual compact middle avoidance

Status: **DS-138 primary target complete at both physical ends**.  The parent
whole relative(1)-handle assembly and any global product/trace claim remain
open and are not asserted here.

## Actual mathematical result

The module `Poincare4D.ActualCompactMiddleAvoidance` proves, for the SAME
actual `OriginalRealization R` and the SAME original regular level `m`, that a
genuine chosen compact end collar can be run for one positive reduced time so
that its whole compact middle block misses the literal original-stage retained
set.

Bottom end
(`exists_positive_scaled_time_avoiding_retained_bottom`): given the actual
whole tube

```
N : NeatTube T R.bottom_function (R.inputs.level m)
      {x : P | bottom (U : Set P) x ∈ retainedSet R m}
C : BottomCompactCollar R N.map
```

and `0 < δ < 1/2`, there is `e : unitInterval` with `0 < (e : ℝ) < 1` such
that for every `t ∈ Icc δ (1-δ)`, every `v ∈ closedBall_sup3 0 N.radius`, and
every `s : unitInterval`,

```
C.map ((inclusion_t_to_Icc01 t, v), scaledTime e s) ∉ retainedSet R m.
```

Top end (`exists_positive_scaled_time_avoiding_retained_top`): with the whole
tube living over the open `U` itself,

```
N : NeatTube T R.top_function (R.inputs.level m)
      {x : U | top (U : Set P) x ∈ retainedSet R m}
C : TopCompactCollar R N.map
```

the identical conclusion holds for `C.map` at the top end.  The SAME `C` is
used throughout; no replacement collar map or desired avoidance certificate is
constructed.

## Proof route

* The compact block `K = Icc δ (1-δ) × closedBall_sup3 0 N.radius` is compact
  (`isCompact_Icc` and `ProperSpace.isCompact_closedBall`), and
  `inclusion_t_to_Icc01` includes its first factor into `Icc 0 1` while
  preserving the real coordinate.  Hence
  `i : K → ClosedArcTubeDomain N.radius` is continuous by `fun_prop`.
* `F : K × unitInterval → CappedCylinder (U : Set P)`,
  `F (z,s) = C.map (i z,s)`, is continuous from `C.continuous`.
* At time zero, `C.zero` reads `F (z,0)` as the actual bottom (respectively
  top) copy of `N.map (i z)`.  The actual field `N.interior_outside`, together
  with `0 < δ ≤ t` and `t ≤ 1-δ < 1`, proves this point is outside the
  literal retained set.  This is an actual deleted-region test; it never
  infers `g < a` and does not assume raw height negativity.
* Openness of the retained complement is the original regular-stage identity
  `original_retained_eq_compl_interior_filledHull R m` together with
  `isOpen_interior.isClosed_compl`.  Thus no arbitrary-`a` retention
  closedness and no new `H`/flow input is used.
* `ActualCompactEndCollar.exists_uniform_time_in_open` then yields one
  `e` with `0 < e < 1` that works simultaneously for the whole compact block
  and all `s`.  The same proof works at the top because `S` is the top
  preimage of the retained set.

## Verification

* Primary build: `build/ActualCompactMiddleAvoidance-003.json`, exit code `0`,
  source stable at SHA-256
  `caf854a620c84e213ae98a0f5fb8a4f6330dc4298450b1f71a22b448f9aeeec5`.
  The log contains only non-fatal linter/style warnings (unused named
  hypothesis and `haveI` style); there is no error.
* All-owned transitive axiom/safety audit: `build/Audit-001.json`, exit code
  `0`; all 11 declarations owned by the module use only
  `{propext, Classical.choice, Quot.sound}`, and owned axioms, unsafe/partial
  declarations and `implementedBy` are rejected.
* No edits outside this task directory.  DS-136/DS-137 frontiers are not
  imported or rebuilt.  No Git/index writes were made by the author.

## Next

Consume the actual middle-avoidance time `e` (and, where needed, the positive
native width `C.width * e`) at both physical ends of the whole relative(1)-
handle input, feeding the actual endpoint rounding/attachment consumer.  Do
not infer a full product, full trace, DET, or the final Poincaré statement from
this local middle-block theorem.
