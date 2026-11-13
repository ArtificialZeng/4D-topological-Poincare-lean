# LEAD-CX-TRIAD-R5 report under corrected D2'

The frozen R5 target and an honest nonempty-side product instance have compiled.
D3 uses its precise-reason alternative. A compiled theorem proves that the
mandatory totalized side collar excludes empty sides in the frozen target.
The original theorem `poincare_4d_topological` is INCOMPLETE.

## Requested deliverables

| Item | Result |
| --- | --- |
| Updated PLAN.md and HANDOFF.md | Current D2' state, frozen field diff, Freedman printed page and OCR line references, and lower-relative homology choice. |
| TriadContractR5Target.lean | Official exit 0, TARGET_FREEZE.sha256. OneTriad5 retains the actual R4 adjunction, regular, homology, classes and marks requirements with generalized corner geometry and side compatibility. |
| TriadR5Instances.lean | Full OneTriad5 on X = ([0,1] times S3) times [0,1], with nonempty side, no handles and derived zero incidence. Official exit 0. |
| TriadR5Adapter.lean | Empty-side topological/horizontal data constructors, plus OneTriad5.side_ne_empty and no_emptySide_upgrade. Official exit 0. These prove the precise obstruction to the requested full empty-side adapter. |
| Throwing audit | TriadR5AuditFinal checks every owned module and the transitive dependency closure. Final receipt and metrics appear in VERIFICATION.json. |

## Exact product proved

P is unitInterval times the unit sphere in EuclideanSpace real (Fin 4), hence
the cylinder [0,1] times S3. Its compact Hausdorff topology is the product
topology. TriadR5CylinderCharts constructs its smooth half-space-four charts
by a continuous linear coordinate equivalence and changeModelCharts. It also
constructs a diffeomorphism to its original interval-times-sphere model.
TriadR5CylinderSide.boundary_eq proves its intrinsic boundary is the set of
points whose interval coordinate is zero or one. base_boundary_nonempty
supplies an explicit point of that boundary.

The final X has the exact old corner model (real half-space four) times
(real half-space one). noHandles5_side_eq identifies the side with the
inverse image of the intrinsic boundary of P under fst. noHandles5_side_nonempty
supplies an explicit side point. The side product, both stage products, the
end labels, side collar, inter-stage collar agreement, and the chosen chart
normal forms are all fields of noHandles5.

Both characteristic stage inclusions are identities. The attachment and cell
domains have zero labels, and their adjunction quotients are explicitly
homeomorphic to the same X. The regular initial and middle realizations are
separate homeomorphisms to actual height sublevels at 1/3 and 2/3. The height
is smooth and its derivative is surjective, with actual smooth regular-level
collars. Both transports are ProductTopology.transport, whose body invokes
verticalTransport with factor (1-s)*c+s. They preserve the side and its
horizontal coordinate, and fix the lower face pointwise.

The side collar is constructed from two disjoint interval half-collars,
combined using OpenPartialHomeomorph.disjointUnion and exchanged interval
coordinates. Its full smoothness, inverse smoothness and zero-face equation
are proved. The injective derivative of the side inclusion follows from the
collar giving a smooth left inverse at the face. The four-dimensional end
faces carry their actual intrinsic boundaries at the two corner strata.

Homology stays relative to the lower face alone, following Specification 3,
Freedman p.444, F:3614–3621. All relative groups and homology maps are the
existing actual singular homology constructions. Empty-layer bases use the
relative homology of (X,X), and faithfulness of the final/lower comparison
uses the explicit deformation retraction to lower. noHandles5_boundary_zero
proves the derived incidence map equals zero. The off-corner characteristic
smoothness requirements have empty index sets in this instance.

## Precise D3 obstruction

CollaredFace X side contains a total function X -> side times half-space one,
as part of its OpenPartialHomeomorph. OneTriad5 has resident in L, and its
lowerCollar.face sends that resident into X. Applying the total collar
function supplies a side point even when that point of X is outside the
partial source. OneTriad5.side_nonempty proves this implication directly.
OneTriad5.side_ne_empty and no_emptySide_upgrade exclude every R5 term with
side equal to empty. The obstruction is a property of the frozen Lean
representation. It does not use a pointwise side-fixation hypothesis.

Consequently R4's nonempty side-free examples cannot be sent to an R5 term
with empty side while the mandatory sideCollar field retains this type.
The target remains frozen and D3's explicit precise-reason alternative is
used. A full empty-side recovery would require a later target revision.

## Official builds

Every Lean invocation used the supplied wrappers with the prepared Lean 4.35.0
environment. Receipts, source snapshots and logs are in build/. All completed
official attempts have exit 0 and no watchdog kill.

| Module | Latest receipt | Exit |
| --- | --- | --- |
| TriadContractR5Target | TriadContractR5Target-001.json | 0 |
| TriadR5Adapter | TriadR5Adapter-002.json | 0 |
| TriadR5Audit | TriadR5Audit-001.json | 0 |
| TriadR5AuditFinal | TriadR5AuditFinal-001.json | 0 |
| TriadR5AuditFinal | TriadR5AuditFinal-001.json | 0 |
| TriadR5CylinderCharts | TriadR5CylinderCharts-001.json | 0 |
| TriadR5CylinderCollar | TriadR5CylinderCollar-001.json | 0 |
| TriadR5CylinderSide | TriadR5CylinderSide-001.json | 0 |
| TriadR5Instances | TriadR5Instances-001.json | 0 |
| TriadR5ModelTransfer | TriadR5ModelTransfer-002.json | 0 |
| TriadR5NormalForm | TriadR5NormalForm-001.json | 0 |
| TriadR5ProductSides | TriadR5ProductSides-001.json | 0 |
| TriadR5ProductSmooth | TriadR5ProductSmooth-001.json | 0 |
| TriadR5ProductTopology | TriadR5ProductTopology-001.json | 0 |
| TriadR5Sanity | TriadR5Sanity-001.json | 0 |
| TriadR5SideObstruction | TriadR5SideObstruction-001.json | 0 |
| TriadR5TwoEndCollar | TriadR5TwoEndCollar-001.json | 0 |

TriadR5AuditFinal-001.json records official exit 0, also summarized in VERIFICATION.json.
All latest source, snapshot, object and log hashes are checked there. The
frozen target hash remains 5f448f9e82e980f090268bfabd3d32b7de97238c7b799a88ed98033da68d0de4.

## Audit and failure accounting

The final throwing audit checks exact product and zero-boundary types, actual
side nonemptiness, both off-corner tangent projection types, all 34 OneTriad5
fields and the eight D2' Horizontal fields. The latter inventory excludes the
old pointwise side-fixation premise. It checks all owned declarations,
including generated/private declarations, rejecting owned axioms, unsafe or
partial code and implemented-by replacements. A shared traversal of every
root's type and value, including inductive/constructor/recursor dependencies,
rejects any transitive axiom outside propext, Classical.choice and Quot.sound.
Both the audit probe and official build passed with 749 owned declarations
and 46,599 closure constants, and exactly those three permitted axioms.

The probe history and failed-probe counts are summarized in VERIFICATION.json.
Probe 011-TriadR5Instances hit the time cap and was terminated by the wrapper
with signal exit -15 at 240 seconds. It is failed probe evidence. Later probes
and the official instance build passed.
All remain below fifteen failures per module. The initial empty probe-run
002 was a driver path error before Lean launched and is preserved. The
three-official-failure limit was never approached. dev/history preserves the
initial obstruction-only documentation. The accepted old D2 obstruction and
its official audit remain available as historical evidence.

All writes stayed inside the assigned scope. Frozen external files, synced
sources, environment and configuration remained read-only. No Git state
change, network, install, sub-agent, cancelling-pair instance or section 10
export was used in this package.
