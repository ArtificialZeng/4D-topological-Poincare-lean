# Merged H3 R5 for master R4

The accepted base `H3XStatementsR5.lean` is preserved byte for byte.
Its three official attempts are used. The merged contract lives in
`H3XStatementsR5Final.lean`, with its exact consumer in `H3XFinalR5Port.lean`.
The master R4 path can consume one `CanonicalPackageR5 I T`. It reads
`p.middle`, then `p.ident : IdentOnR5 I T p.middle.toMiddleAtR5`, then the
pass and towers on those same data. Downstream receives
`(p.toAccepted I T).toR3 I T` and `p.casson I T`. The middle is literally
`T` and no universal export check is required.

## Defect and blocking field

| Tested obstruction | Blocking field or exact treatment |
|---|---|
| R2 COMPARE contradicts the populated complex | The selected input is `H345.R3.ExportDraft`, with no COMPARE field. |
| R3 universal IDENT contradicts every B-active package | `CanonicalPackageR5.ident` identifies only the original selected `T` and its certificate. `finalR5_old_universal_ident_impossible` checks the incompatibility with old R3. |
| Short slab count | `middle.a.slabs.slab_injective`. The anchored frame has six slabs by definition. The generic under-five obstruction still holds and that input is VACUOUS on the anchored export. |
| Missing B frames, attachment and collar geometry | `BsourceFrame`, `BtargetFrame`, `Bsource`, `Btarget`, `Battachment`, `plus_pushed`, `minusRequest`, `minus_attachment`, `minus_pushed`. |
| Nonconstant N7, M1 or M2 height | `middle.N7_level`, `middle.M1_level`, `middle.M2_level` on the one exported flow. The B source level uses `a.xsys.thread_level`. |
| Positive regular flow segment wholly in N7 | `N7_level` and `I.draft.flow.strict` exclude the two endpoints on the same N7. |
| A kept plus point on a trapped orbit | `middle.provenance` retains the exact `DirectFlowR3`. Its target must lie in M1, and `M1_level` supplies the precise bound tested at the limit. |
| Plus or minus root hit by a passed D | `pass_off_plus_collar` and `pass_off_minus_collar`, together with the selected attachment's `root_covers` and the selected collar's `collar_root`. |
| Unjoined B tower root and first paired B hit | `Battachment` and `Btarget` give a joined pair via the attachment shadow. |
| An M2 component covered by passed D and A | `pass_negligible` gives a complement point in every component before H3d is asked. |
| Bare-middle wall and lack of ambient charts | `bare_ascending_complement_connected` excludes a separating augmented trace, including its off-main part. `bare_ascending_closed` supplies an open clearance region. The bare route uses the connected complement. `no_sphere_crosses_with_finite_wall_preimage` discharges the finite-preimage case. `initial_charts` names the native chart on the exact original augmented hit in M2. A change of presentation still needs its final charts. |
| Disconnected bare middle | `middle_connected` on the actual X regular level. H2 input `H2LowerConnectedLeaf` is on `(I.read.frame.layout.X i).lower`. D2 transfers connectedness from that frame's X carrier when supplied. |
| Casson confinement stops at N1 | `casson_N7_shell` and `casson_N7_boundary` give the exact retained master `CassonExtensionAtR5`. |
| Changing the raw incidence in place would change the input to IDENT | The pass keeps `M.toMiddleAtR5` fixed. Its new D presentation and G0pass are separate from the raw `T.unverifiedCoefficients`. |
| One row in each adjacent X block | The distinct-label transvection is VACUOUS on this minimum. The four-handle reference checks active counts and two physical B hits. A geometric slide test needs two rows in one X chunk. |

These exclusions are conditional geometric reads where they quantify over
the selected middle or pass. Producing the canonical fields on the actual
anchored blueprint is a separate obligation.

## Master R4 policy wiring

The read-only R4 contract is `r4/source/H345SelectedR4.lean:29–35`.
Its `H3LeafTypes` takes `CanonicalMiddleR5 I T`,
`CanonicalPassR5 I T` and `CanonicalTowersR5 I T`, with the reads
`toMiddleAtR5`, `toPassAtR5` and `canonicalTowerRead` from the
request family and H3d certificate. The tower read can use the same
`ULift` pattern as the master's accepted policy. This keeps the
master's existing selected IDENT and nonsingularity proof on the very
same `T`. The master uses the compiled R3-base projection, so the
current H3 environment stays pinned.
