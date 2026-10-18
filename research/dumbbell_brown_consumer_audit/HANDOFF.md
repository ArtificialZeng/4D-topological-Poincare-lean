# Brown / Schoenflies consumer checkpoint

Stopped on the human request to checkpoint/package for Claude. No Lean proof was started in this audit directory. No compiler remains live for this subtask. No frozen, canonical, reference, or configuration source was changed.

## Completed immediately before this audit

The actual global exterior collar is complete and independently verified:

- `research/dumbbell_exterior_global_collar/CollarBoundaryTransport.lean`: 11 public declarations, SHA256 `d939e60335d72603f5a735a4977a6c8095e5b2edf82957b0b650f7a744c20fb1`.
- `research/dumbbell_exterior_global_collar/DumbbellExteriorGlobalCollar.lean`: 21 public declarations, SHA256 `4f9194c8d56b2bb4024499ca5e41e8d22ee634505d1de1fe09062b89ceefdb6a`.
- Author fresh2/32: `research/dumbbell_exterior_global_collar/evidence/verification.json`, PASS, zero whole-source diagnostics, standard three axioms, 5773 actual import-header sources / 5810 tracked hashes unchanged.
- Independent fresh2/32: `research/dumbbell_exterior_global_collar_peer_review/REPORT.md` and `evidence/verification.json`, PASS, zero diagnostics, standard three axioms, 5773 headers / 5811 tracked hashes unchanged.
- Final imports use canonical507 plus the two own sources only, with no raw dependencies. Promotion by the root may have occurred subsequently; inspect the root's current main record for its actual integration status.

Namespace `Poincare4D.DumbbellExteriorGlobalCollar` has the actual original sphere parameter type `BoundaryParameters := sphere (0:CocoreBall.E3) 1`. Its `exteriorTubeInExterior negative` maps the whole `BoundaryParameters×I` into the literal exterior `S3 \ interior D`, where `D=range(CutDumbbell.sphereBall negative)`. `exteriorTube negative` is the same map valued in the same original S3. The public results prove:

1. Actual closed embedding of the full cylinder.
2. `exteriorTube negative (b,0)=CutDumbbell.sphereBoundary negative b` point by point.
3. Full-cylinder marked frontier membership iff time zero.
4. Full-cylinder membership in the entire closed D iff time zero; positive times lie strictly outside D.
5. The whole initial-strip image is open relative to the entire actual exterior, not only relative to the tube image.

The root owns `research/two_sided_collar_glue/TwoSidedCollarGlue.lean` and its actual inner/exterior application. Do not duplicate or assume their final validation status. Its candidate generic proof was read: it pastes the two closed half cylinders, derives cross-side injectivity from the strict side property, and derives ambient openness from the actual finite closed cover. The actual inner collar uses the same sphere boundary marking after time t↦t/2. A generic theorem alone is not the actual application.

## Existing source interfaces read

The following files were read completely for their exact relevant interfaces/proofs:

- `stable435/differential-geometry/DifferentialGeometry/Topology/BicollarNeighborhood.lean`.
- `stable435/differential-geometry/DifferentialGeometry/Topology/Schoenflies/BrownSchoenflies.lean`.
- `stable435/differential-geometry/DifferentialGeometry/Topology/Schoenflies/CollaredSphereMap.lean`.
- `stable435/formal/Poincare4D/FlatCellHeightCollar.lean`.
- `stable435/formal/Poincare4D/FlatSphereStraightening.lean`.
- `stable435/differential-geometry/DifferentialGeometry/Topology/FixedPoint/Brouwer.lean`.

The exact manifold open-image theorem and its proof at the end of `DifferentialGeometry/External/ClassificationOfSurfaces/Topology/InvarianceOfDomain.lean` were read. The entire long underlying approximation/Brouwer development was not freshly independently audited in this task; it is an existing controlled dependency. No new Lean probe or new axiom check of this interface was run during this read-only audit.

`BicollarNeighborhood.exists_twoSidedCollar_of_closedInterval` takes compact S, an actual embedded closed strip ρ:S×[-a,a]→X, exact zero marking, and `range ρ∈𝓝ˢ(range e)`. It then produces an actual open two-sided collar. An actual ambient-open middle strip containing the zero section supplies the neighborhood hypothesis directly; it must not be assumed merely from closed embedding.

`BrownSchoenflies.exists_side_disks_of_height_collar` (around line182) takes:

- `eX : X ≃ₜ sphere (0:EuclideanSpace ℝ (Fin(m+2))) 1`;
- a real continuous height t on all X;
- an actual homeomorphism `Φ:S^m×SuspensionInterval ≃ₜ {x | t x∈[-1,1]}`;
- exact `t(Φ(s,u))=u`.

It constructs both closed disks with exact ranges `{t≤0}`, `{0≤t}` and their common full boundary `{t=0}`. For the actual S3 use m=2 and eX=refl. It does not take the desired complementary disk as a premise. Its proof constructs the two-pole sphere collapse, derives cellularity through the proved two-fibre theorem, and recognizes the two disks.

`FlatCellHeightCollar.exists_flatCell_height_collar` already constructs all these height/band data from an actual whole-space open embedding φ:E3→S3. It additionally gives `{t≤0}=φ''closedBall01` and `{t=0}=φ''sphere01`. Thus a literal whole-space chart preserving the original D is a short route to the existing Brown endpoint.

`FlatSphereStraightening.exists_two_cell_straightening` is generic in m, despite some later four-dimensional specializations in that file. Given two actual closed disk embeddings, full cover, full boundary intersection, and matching boundary images, it constructs an ambient sphere homeomorphism and preserves the complete first-disk parameterization. It is proved by actual Alexander boundary correction and closed pasting. For m=2 it is applicable to the original actual D plus a genuinely constructed complementary disk.

## Shortest proposed next implementation (not yet proved)

An explicit whole E3 chart appears to avoid separately constructing a global saturated height from the two-sided strip. Let r=‖x‖ and use the already proved exterior collar:

- for r≤1: `φ x := sphereBall negative ⟨x,‖x‖≤1⟩`;
- for r≥1: `φ x := exteriorTube negative (⟨x/r, norm=1⟩, ⟨1−1/r, bounds⟩)`.

At r=1 the formulas agree **point by point** by `exteriorTube_zero` and the literal definition of sphereBoundary. The outer branch never divides by zero on its closed domain r≥1. Its time is in [0,1) for every finite r, and positive exactly when r>1. Therefore:

1. Prove continuity by actual closed pasting on r≤1 and r≥1, including r=1. No formula involving x/r is needed near the origin.
2. Prove full injectivity: inside use sphereBall; outside use the actual collar's injectivity, then injectivity of r↦1−1/r and the recovered unit direction; mixed branches are excluded by the strict whole-D side property except the shared r=1 face, where original sphere marking injectivity applies.
3. Prove φ is an open embedding using actual three-dimensional invariance of domain, **for every open source U**, not just openness of range φ. The read endpoint is `DifferentialGeometry.Topology.isOpen_range_of_isOpen_of_continuous_injective (𝓡 3) hU (fun x:U=>φ x)` with its genuine continuity and injectivity. Its range is φ''U, so this yields IsOpenMap φ, then `IsOpenEmbedding.of_continuous_injective_isOpenMap`. The necessary existing `HasInvarianceOfDomain E3` instance comes from the controlled Brouwer import; verify the exact cache/instances with an official Lean probe before claiming this consumer compiled.
4. Retain the strict whole-closed-ball restriction `∀d:closedBall01,φ d=sphereBall negative d`, not merely an image equality. Hence φ''closedBall01 is the same actual D and φ''sphere01 is the same marked frontier.
5. Apply `FlatCellHeightCollar.exists_flatCell_height_collar hφ`, then `exists_side_disks_of_height_collar (m:=2) refl ...` to obtain the complementary actual 3-disk. Identify `{0≤t}` with `S3\interior D` using the height's exact zero set and nonpositive side. Derive the full cover/intersection identities, then apply generic `exists_two_cell_straightening (m:=2)` while keeping the original sphereBall parameterization as its first disk.

This route is a candidate implementation, not a verified source or a replacement global-homeomorphism hypothesis. The preceding actual exterior collar is strong enough to make the formulas meaningful; it is not itself a standard-position theorem. After the complementary-disk/ambient comparison is proved, relative markings, co-cores/feet, and framing comparisons for a Kirby consumer remain separate obligations. Nothing here closes the full 4D Poincaré theorem.
