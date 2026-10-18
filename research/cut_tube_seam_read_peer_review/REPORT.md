# Independent review: actual cut-tube endpoint hemisphere coordinates

**PASS.** I independently read all three frozen proof sources and the consumed physical/hemisphere interfaces, then rebuilt all three into a new peer object directory with official Lean 4.35.0. No author source, canonical source, reference source, or project configuration was modified. No mathematical correction is requested.

## Reproduction and kernel evidence

From the workspace root, run:

```sh
python3 research/cut_tube_seam_read_peer_review/verify.py
```

The checker first requires the author's final PASS and checks the frozen hashes. It clears the peer object files and compiles, in order, `CutTubeQuarterRead`, `HemispherePhysicalRead`, and `CutTubeHemisphereRead`. The only research object directory in `LEAN_PATH` is this review's freshly generated `objects/`; author objects are absent. All imported canonical/reference/library source headers are resolved recursively, excluding hidden package staging directories. The recorded commands and environment are in `evidence/verification.json` and `evidence/environment.json`.

- Three complete source checks: exit 0, empty diagnostic logs, zero warnings.
- All **25** public declarations (7 + 5 + 13), independently scanned after trimming indentation and excluding private declarations, agree exactly with the author's declaration list and are queried in `evidence/AxiomAudit.lean`.
- Their transitive axiom set is exactly `Classical.choice`, `Quot.sound`, and `propext`.
- No forbidden proof escape tokens or unresolved imports.
- **5,048** actual import-header source files; **5,088** distinct tracked source/configuration/verification records: every hash unchanged before/after the gate. All three frozen source hashes match.
- Final machine-readable evidence: [verification](evidence/verification.json); source inventories: [before](evidence/source-hashes-before.json), [after](evidence/source-hashes-after.json); fresh object hashes: [objects](evidence/fresh-object-hashes.json). Full semantic read records: [semantic-read-hashes.json](semantic-read-hashes.json).

## Frozen sources

| Source | Public declarations | SHA-256 |
|---|---:|---|
| `CutTubeQuarterRead.lean` | 7 | `9a3005b615a45dd29c5fb282f334980725f2d75fd9b6074a782227bb66d093a7` |
| `HemispherePhysicalRead.lean` | 5 | `9471f10e8aa9e5c187fc4b928d04473e73632e1ee7eb65d8a9e7cb7bebba499d` |
| `CutTubeHemisphereRead.lean` | 13 | `45917401bca61f2af6b50c8399bc811233dc33e70ec46b7d3c50d75011972781` |

## Mathematical contract review

### 1. Actual cut paths, endpoint times, and all transverse parameters

`cutFamily_first_quarter` and `cutFamily_last_quarter` unfold the two actual nested `Path.trans` operations. Their speeds are respectively `4t` and `4t−3`, with the first quarter weakly closed and the last quarter strictly beginning after `3/4`. `endParameter false τ=τ` and `endParameter true τ=1−τ`, with `0≤τ<1/4`, therefore use the valid quarters at both genuine endpoints, including `τ=0`.

`outsideParameter` is the original outside-family time `1/2−2τ` or `1/2+2τ`, rather than the rescaled quarter-path time. The two side memberships of `endOutside` are proved using the actual `gamma_re_nonneg` and `gamma_reflect`; they are not supplied as assumptions. `cutFamily_end_read` derives the exact point in the selected original half-outside copy. `cutTube_end_read` specializes the existing literal map using `(Re w, Im w)`, retaining the entire original closed complex disk, including its boundary. There is no replacement by only the center section, by a real-only slice, or by an unrelated chosen tube.

### 2. Physical normalization and signed inverse-chart read

`unsigned_coordinates` uses the actual real-coordinate homeomorphism and undoes the right-hand `signedSwap`; it proves the inverse physical vector rather than assuming the target chart value. The sign is arbitrary. In the negative plumbing, both complex coordinates are conjugated by the actual signed interchange, and its real-linearity and involutivity justify all cancellations.

For a physical long vector `(L/rho) • rayVector b a Y`, the proof establishes its norm after common positive normalization to be `k*L`. The actual hemisphere inverse thus reads precisely `(Y/a, N/L)`: the first coordinate has the correct `centerSign b`, while the second divides by the positive long norm. The sphere's common radial normalization cancels out. Positivity `a>0`, `L>0`, `k>0` is used to establish genuine hemisphere membership and nonzero denominators. Although this generic intermediate lemma accepts an explicit physical-vector equality, the actual tube consumer derives that equality from its frozen cut path and actual collar.

`longLength` is the existing absorbed arm radius `R*(1+3s)` at the genuine inverse half-collar time `s∈[0,1]`. `cutCross_half_coordinates` applies the actual collar homeomorphism and its complete normal-coordinate inverse. It does not reset the long radius or change the original normal parameter.

### 3. Exact roof, varying radius, and both endpoint hemispheres

`endOutside_vector` computes the shifted base vector on both sides, preserving the imaginary coordinate under the genuine reflection. `outsideParameter_normalAngle` explicitly expands the reflected smoothstep polynomial; `endOutside_normal` consequently retains the original imaginary transverse parameter in the angle.

`seamLength_eq_longLength` substitutes the already proved cut-plane roof into the actual inverse half-collar, giving

`L = 1 − (1−R)*rho(a,Y)*(1−a)/(rho(a,Y)−R*a)`.

The proof uses the stated coordinate-domain conditions `a>0` and `|Y/a|≤3`. Positivity of `L` follows from the genuine collar time. `cutTube_end_physical` then gives the whole physical vector, with signed interchange on the right and unchanged short norm `r`.

`sphereTube_end_chart` uses the proved boundary formula of the **same** actual cut-parent ball homeomorphism. Nonvanishing of the normalized physical vector is derived from the fact that the actual target has sphere norm one. It applies the generic inverse-chart calculation with positive normalization, obtaining exactly

`(Y/a, (r/L) • exp(i*seamAngle))`.

The normal radius in the hemisphere is therefore the genuinely varying **`r/L`**, not a fixed `r`. `sphereTube_end_mem_hemisphere` derives actual range membership from this exact equality. `sphereTube_end_inverse` then applies the actual homeomorphism's inverse and proves the complete coordinate pair, for every original closed normal-disk parameter. Both Boolean sides and both signs occur throughout these statements.

## Exact limits

The final endpoint formulas retain `τ:I`, `τ<1/4`, and the explicit computed coordinate conditions `a=seamA(τ,Re w)>0` and `|seamY(τ,Re w)/a|≤3`. The batch does **not** prove one uniform near-end neighborhood where these inequalities always hold, a local inverse for the three-dimensional tube coordinate map, or an ambient chart flattening the whole dumbbell. It also does not claim local flatness, a global bicollar, simultaneous ambient standardness, a Kirby comparison, or a framing invariant. These are coordinate identities and actual membership/inverse reads on their stated domain.
