# LEAD-CX-ROWS34-LEAVES

All four requested leaves are proved and author-compiled with Lean 4.35.0. Theorem 5.1 and `poincare_4d_topological` remain incomplete. Independent semantic review is pending.

## Proved results

All result names below are in `Poincare4D.Thm51Rows34`.

### A1

`R34SpineConverse.lean` proves both exact comparison-image equalities.

```lean
spine_pushforward (T : LevelTree) :
  compare T '' ThreeStageMeridian.lowSpine T =
    Subtype.val '' lowerSpine (carriedSpines T 2) 1
rootSpine_pushforward (T : LevelTree) :
  compare T '' ThreeStageMeridian.coreImage T 0 (rootVertex T) =
    Subtype.val '' lowerSpine (carriedSpines T 2) 0
```

The forward containment uses the two core levels and the reversed attachment-track parametrization. The reverse containment uses explicit block witnesses and `spine_pullback`. The root-core result has no cylinder case.

### A2

`R34LowSpinePi1.lean` proves the following result.

```lean
lowSpinePi1_of_noTerminal (T : LevelTree)
  (hT : CoreCassonTarget.NoTerminalVertices T) :
  (lowerSpine (carriedSpines T 2) 1)ᶜ.Nonempty ∧
  ∀ x : SpineComplement (carriedSpines T 2) 1,
    Function.Bijective (FundamentalGroup.map
      (spineInclusion (carriedSpines T 2)
        (j := 0) (k := 1) (by decide)) x)
```

The construction gives homeomorphisms of both complement carriers. The induced-map square is checked using `Path.Homotopic.Quotient.map_comp`. The supplier is `ActualLowSpinePi1Proof.lowSpineComplementPi1Target_holds` from `CollarInj`.

The frozen `lowSpinePi1Target` assumes only `LowNonterminal T 2`. The imported supplier assumes `CoreCassonTarget.NoTerminalVertices T`, a condition on every level. Removing that stronger hypothesis remains open.

### A8

`R34CylinderSphere.lean` proves the requested homeomorphism.

```lean
cylinderSphereHomeomorph :
  CylinderSphere ≃ₜ CoreReembedding.GeometricDualMeridian.Sphere
```

The affine coordinate `(z,t) ↦ (z,2*t-1)` identifies the cylinder boundary with the unit sphere of the product max norm on `ℂ × ℝ`. Radial normalization transports this sphere through a real continuous linear equivalence to `EuclideanSpace ℝ (Fin 3)`. The module proves both inverse laws and continuity.

### B1

`R34ZeroNegligible.lean` proves the universal zero-tower instance.

```lean
zeroInternal_negligible (m n : ℕ) (D : Spines zeroTree m) :
  (zeroInternal m n).Negligible D
```

In zero-stage coordinates the internal image is exactly `‖w‖ ≤ scale z * normalRadius`. The exterior inclusion into the core complement is a homotopy equivalence. At time `t` the homotopy sends the base to `(1-t) • z` and the normal coordinate to `(1-t+t*normalRadius/‖w‖) • w`. The base moves inward and the normal norm increases, preserving the strict exterior inequality. At time one the image has base zero and normal norm `normalRadius`. This handles the base-boundary issue identified by the reviewer.

The module also proves a nonempty path-connected exterior, using polar coordinates of the punctured normal disk and the constructed homotopy.

## Verification

Each mathematical source first passed the supplied probe runner. Each official command used `python3 environment/build.py Module`. All receipts are in `build/` and bind source snapshots and object hashes. Every official attempt stayed within the supplied 240-second, 8-GiB and 8-million-heartbeat limits.

| Leaf | Official receipt | Exit | Failed official builds | Failed probes |
|---|---|---|---|---|
| A1 | `R34SpineConverse-001.json` | 0 | 0 | 1 |
| A2 | `R34LowSpinePi1-001.json` | 0 | 0 | 4 |
| A8 | `R34CylinderSphere-001.json` | 0 | 0 | 2 |
| B1 | `R34ZeroNegligible-001.json` | 0 | 0 | 5 |

`R34LeavesAudit.lean` checks the five displayed result types, including the root-core equality. It rejects owned axioms, unsafe/partial declarations and compiler overrides. Its explicit closure walk rejects every unknown constant, unsafe/partial dependency, and axiom outside `propext`, `Classical.choice`, `Quot.sound`. Types, opaque bodies, constructors and recursor rules are traversed.

| Root | Transitive constants |
|---|---|
| `spine_pushforward` | 81,474 |
| `rootSpine_pushforward` | 81,457 |
| `lowSpinePi1_of_noTerminal` | 83,115 |
| `cylinderSphereHomeomorph` | 27,009 |
| `zeroInternal_negligible` | 81,284 |

Each root closure has exactly the three standard axioms. The all-owned walk over the four mathematical modules checks 122 declarations and a closure of 83,340 constants. Audit probe 020 passed. The official audit receipt `build/R34LeavesAudit-001.json` records exit 0.
