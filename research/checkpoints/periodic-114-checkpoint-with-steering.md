# 最新用户校正（优先于下面旧快照）

2026-10-16 用户明确：任务是已有四维拓扑庞加莱数学证明的完整 Lean 形式化，
并在最新 Lean 版本编译通过。不要再含混报告“数学定理仍未证明”；应报告
“本工程的完整 Lean 形式化尚未完成”。已浏览官方 releases/latest，当前正式
Latest 为 v4.35.0；旧 rc3 编译只阶段证据。最新主验收要求已追加 problem.md。
本轮新建实际 protected attachment / retained collar / inward collar 多模块，
尚待全部加入统一入口核验（旧下文114快照仍仅覆盖上一轮；其114 proofhash未改）。
Root当前最后两新文件 ChildOuterCollarAbsorption 与 AttachingTubeInwardCollar
已实际分别2527/3468jobs零warning；前者7public std3，后者authoraudit刚完成。
所有新源码已停止编辑；完整本轮集成及正式版4.35.0迁移是下一立即动作。

# Checkpoint — 2026-10-16

## Exact objective and current status

Prove EXACT `poincare_4d_topological`, then submit/pass. The user accepts a
complete original theorem checked sorry-free with Lean 4.35.0-rc3 or newer
as fallback. Original theorem remains ABSENT. No comparator/nanoda, upload
or submission. Goal ACTIVE, unbudgeted. This turn made actual mathematical
progress: a full periodic transverse family, all local inverses, and an
actual uniformly embedded boundary solid torus about a PROVED generator.
Do not mark completion or blocking merely because the remaining work is hard.
No current external/input impasse. `sources/` read-only and untouched;
reference tracked sources untouched.

Exact final target, without extra hypotheses:
```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

## Authoritative unified verification

Own `formal435/` requires `../differential-geometry`. Official SHA-checked
Lean 4.35.0-rc3; autoImplicit=false. Prepend PATH with
`toolchains/lean-4.35.0-rc3-darwin_aarch64/bin/` from project root.
Reference HEAD `fd2f07fba4c6c102ba626c59153ad98da8f0d442`; Mathlib
`c55e6e786f49471c72fbddbec5415808896aec1e`. Required closure only, not entire lib.
Frozen lean-eval `3f3786f3b4d9a4b64a5859b3036aca190cd25613`, Lean 4.32.2 /
Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`. Upstream required closure
failed 4.32 Relative homology/+2 APIs; endpoint compactification independently
passed 4.32. Keep fallback full-original objective unchanged.

FINAL unified **114 local modules / 4435 jobs / exit0 / zero warnings**.
**2054 actual axiom queries** passed; only `propext`, `Classical.choice`,
`Quot.sound`. No sorry/admit/new-axiom tokens in local proof code. All local
modules imported; every recorded proof hash stable; upstream tracked clean.
Previous99 foundation hashes independently rechecked unchanged before
integration: `research/build435/pre-periodic-foundation-hashes.json`.
Fifteen new modules add451 queries: `research/build435/periodic-integration.json`.
`research/build435/main-verification.json` records verification_passed=true,
full_original_theorem_proved=false, submitted=false, comparator_run=false.
Reproduce: `python3 research/build435/verify-current.py` from root.
All proof sources FROZEN. All command/build handles terminal. All three
subagents have finished; no pending implementation or permission request.
Documentation changes are outside hashed proof sources. Counts do not prove
the absent original target.

## Actual new periodic tube: what was proved

1. `ParametricCirclePasting`: joint continuous circle descent of two actual
interval families agreeing on both ENTIRE parameter faces, for arbitrary
transverse space (proper quotient × arbitrary B, no compact-B assumption).
2. `BoundaryPeriodicLocal`: explicit global real3 homeomorphisms, negative
piecewise graph shear and positive straight band; actual local boundary
family with exact full endpoint faces. `Transverse=Ioo(-gap,gap)×R`.
3. `BoundaryPeriodicOutside`: actual cubic Bezier planar family, quartic
transverse correction; common positive outside-strip membership including
endpoints, strict interior chart membership; actual core embedded arc;
four actual partial derivatives and positive central Jacobian on ALL Icc01.
4. `BoundaryPeriodicFamily`: chosen uniform width, actual closed local and
outside boundary families, ALL u/v faces equal, actual joint periodic map
`C(loopCircle×Transverse,BoundarySpace)`. v unbounded; whole strip NOT injective.
5. `BoundaryPeriodicCore`: actual core-circle injectivity from physical norm
difference/phase-window and actual quotient collision classification. Actual
closed embedding; not an injectivity input field.
6. `BoundaryPeriodicGenerator`: actual whole-Space coordinate composed with
this SAME circle homotopic to circle negation. `coreCircleHomotopyEquiv`
target WHOLE compact Space, forward EXACT actual core inclusion. Not boundary
homotopy-equivalent to circle. Whole-map nullity consumer is derived.
7. `BoundaryPeriodicLocalInverse` and `BoundaryPeriodicOutsideInverse`:
actual open real3 charts along open arcs; actual planar derivative columns
and bijective CLM → strictIFT. Outside planarIFT includes endpoints, outside
3D chart only Ioo times. Full physical formulas retained.
8. `BoundaryPeriodicInteriorInjectivity`: actual AddCircle source chart,
2t / 2−2t actual time homeomorphisms, full u/v comparison, actual same
periodicFamily open embedding neighborhoods on both open arcs.
9. `BoundaryPeriodicPortInverse`: wholeface low/high planar value + actual
full firstjet matching; actual piecewise derivative field continuous, strict
IFT at center; continuous phaseOffset explicit global homeomorphism gives
actual real3 seam open embedding. Does NOT assert 3DC1 or abs/shear smooth.
Full ALLtransverse actual localFamily and outsideFamily comparison bridges;
low τ≤0 and 3Rτ≥−gap/2 genuinely retained and supplied by consumer.
10. `BoundaryPeriodicSeamSource`: actual piecewise linear homeomorphism of
τ, btrue increasing about1/2, bfalse decreasing about0; actual AddCircle
open chart × actual transverse window. `centerTime`, `sourceMap_center`,
low localTime/2 and high modulo1 formulas are actual proofs.
11. `BoundaryPeriodicSeamInjectivity`: actual open sourcePatch around0,
full low/high comparison to SAME periodicFamily, correct τ0/half/modulo1
cases; `exists_open_embedding_seam negative side` has NO geometry premise.
12. `CompactCoreTube`: generic compact-core injection expansion and tubelemma
produce uniform open V; actual inverseLocus open → uniform openEmbedding.
Metric closed-ball variant requires ProperSpace D. Actual open strip is NOT
assigned ProperSpace; do not use that variant on it.
13. `BoundaryPeriodicDiskRestriction`: actual Transverse→Complex openembedding,
positive complex closedBall inside uniform V image, actual inverse homeo
back to V; constructs real closedDisk map, compact closed embedding, exact
core center and openEmbedding of disk interior. This generic consumer still
has all-core hloc premise; final module below actually DISCHARGES it.
14. `BoundaryPeriodicTube`: all circle representatives split 0/1/half/two
interiors, so `core_mem_inverseLocus` actual noextra inputs. Actually applies
DiskRestriction. `radius_pos`; `tube : C(loopCircle×closedBall0radius,Boundary)`;
`isClosedEmbedding_tube`; `interiorTube` openEmbedding and open range;
`core_mem_range_interiorTube`; exact `tube_center`; actual rangeHomeomorph.
`central_inclusion_eq_generator` exact same whole-Space hEq forward map.
No tube, local-inverse, injectivity or generation premise in final tube result.

Every new module has full-public author axiom audit plus fresh independent
semantic/direct-Lean/key-axiom/hash review. Root reviewed Outside; cell reviewed
all except finalTube; geometry independently reviewed finalTube. Reports use
`research/boundary-periodic-...-semantic-audit.md` (Parametric and Compact have
matching names). Evidence under corresponding snake_case directories.

## Frozen new source hashes and public query counts

- `BoundaryPeriodicCore`: 14 queries; SHA `fa54d13029df68b8f5094be01d65f24357ff83432074b8aad37be4f9aaacc927`.
- `BoundaryPeriodicDiskRestriction`: 6 queries; SHA `58f678676f38b7deffdaa968dd22b0697482cc1f03069b782c6937d9b276f179`.
- `BoundaryPeriodicFamily`: 30 queries; SHA `a463ff2b626313fea9ff740afe5171b7b902d23ebd17f76456746b3e6500b426`.
- `BoundaryPeriodicGenerator`: 12 queries; SHA `c43b3a3b5acdcd383f9b0513febb34ce53242c0e9db5f2f4d8c895928a78c4a2`.
- `BoundaryPeriodicInteriorInjectivity`: 28 queries; SHA `1e836fea444738eed51c6196a923a15419f6738b38c78c52bd562dfce72999b0`.
- `BoundaryPeriodicLocal`: 69 queries; SHA `bf7e4bbfb8f2210d6fc01ee01c042d1ee06f63de48f915bac455e338fc3b9206`.
- `BoundaryPeriodicLocalInverse`: 21 queries; SHA `134c12169b37b116c10cd0a4fb128c0a3056f3eb89042eb038269148e45303af`.
- `BoundaryPeriodicOutside`: 49 queries; SHA `c332c0db35101dd7ef5056c6e5347739e7d181a1bb7e36eeea4be59daf504341`.
- `BoundaryPeriodicOutsideInverse`: 36 queries; SHA `df890517d870f94f4c1001e3f7439a91d250a1148e9af5179e7255620a7adf17`.
- `BoundaryPeriodicPortInverse`: 87 queries; SHA `fc33aa8b7b7d1b6461cfb75050d0ea4976e2e5dfe05bb0513c7bca0180462034`.
- `BoundaryPeriodicSeamInjectivity`: 19 queries; SHA `18ab3c9906f73a1aa0e5d077ceb56fce9bee100c5c61b6559c1c79acdc0fcbfd`.
- `BoundaryPeriodicSeamSource`: 40 queries; SHA `ac7b1dbc56e9628505d34b086fc291b0de60f3bd1caa2eaefb4f7d54e5cd8119`.
- `BoundaryPeriodicTube`: 16 queries; SHA `287e8e6ebc98eddce14ee456d3087be41b58cb246e67fa36d42cfbf2b18febc4`.
- `CompactCoreTube`: 11 queries; SHA `82663239fe28a16fe3c49d87002957b1265516165b5bf3fe180ef587ceb42f26`.
- `ParametricCirclePasting`: 13 queries; SHA `69fdb3bfc44068a293edafc14df8ac76bbdc84a2867bc7d76f2f3efbaed4d0d3`.

## Retained99 foundation (do not redo)

Full scope in STATUS.md and formal435/README.md; previous checkpoint preserved
as research/checkpoints/flowbox-99.md. Original hypotheses yield compactness,
secondcountability, SC, puncture integral acyclicity/SC/SCI, pi2=pi3=0 and all
S2/S3 maps null. Original exact goal iff existence of a Euclidean puncture.
Full puncture contractibility is NOT proved: Hurewicz/CW/Whitehead bridge missing.
Actual finite/alternating/relative-fixed-closed shrinking STANDARD S4→STANDARD
S4 under explicit HasFlatCellNeighborhoods Singf+ND, genuine relation-limit
homeomorphisms/complement restrictions. Do NOT circularly use already-standard
source Schoenflies for arbitrary original M. No tameness equivalence claim.
Actual polynomial immersed sphere with one transverse double, actual smooth
ambient axes chart; selected disk parameter only continuous. Actual 2D singular
core finite tower, each stage circle type; whole old map null successor. Finite
stages NOT SC, closed stage maps cannot instantiate openSeqSystem.
Actual compact signed GlobalSelfPlumbing: outside disk3 minus open holes±1
R=1/4 times normaldisk r=1/8 and actual compact local cross quotient. Derived
compactT2; actual outerMark solidtorus and actual outer collar. WholeSpace SDR
to its actual core; wholeSpace circlehEq. Actual ClosedCell2 filling along child
outerMark. Actual interior open 4-manifold charted on original subtype, actual
open core quotient+SDR/circlehEq; NOT S1×R3 homeo or rounded compact4Mwb.
Actual boundary quotient, annulus seam charts, local concave lateral chart,
original embedded boundary polygonal generator and whole-Space q coordinate.
Previous four flowboxes + low/high full transverse transitions are frozen;
the NEW actual periodic tube does not require the old polygonal circle as center.

## Next genuine work; do not refine completed tube again

Read `research/after-periodic-tube-next-gap.md` (fresh primary pp376–377 audit).
Read `research/periodic-boundary-direct-assembly.md` implementation update and
`research/casson-handle-core-entry.md` remaining global distinctions.

Shortest next construction: actual child OuterTorus=sphere0Complex3×diskr
homeomorphic to parent's new circle×diskδ, with exact orientation/fullnormal
coordinate; compose actual tube then boundary inclusion to a closedembedding;
form actual compactT2 adjunction of actual 4D pieces. Use actual child
coreDisk_boundary to fill exact attached central generator and derive whole old
map null. CompactT2 quotient is NOT yet a recognized 4-manifold.

For retaining original attaching pair, prove whole smaller tube disjoint from
old retained compact outer collar using actual continuous tube and compactness.
Core disjointness alone is insufficient. Public chosen tube has no exposed
range-in-periodicFamily contract; shrink actual tube or strengthen a consumer
with a new proof, not an unprovided range assertion.

Parent's new tube currently has no proved inward4Dcollar. Child existing outer
collar is NOT parent's inward collar. A promising actual short-time original
SDR candidate has local lateral ordered radii ((1+t)A−2tr,(1−t)r) forR=2r;
recover t from minradius then A/phases, portcompatibility exact. MUST PROVE
injectivity/fullquotient inverse and open neighborhood image; SDR≠collar.
Then actual R3×R seam charts and T2 edge corner-flattening; full remaining
boundary charts/rounding/regularneighborhood and 1-handlebody recognition.

Zero framing remains separate: raw child outerMark normal product differs
from source-required zero longitude (Freedman printed pp376–377). Parent tube
product framing also has no proved zero comparison. Need actual signed-model
push-off/intersection/peripheral integer computation; actual closedSolidTorusTwist
can implement a COMPUTED correction, never silently assumeinteger0 or±2.

Still missing genuine recursive4D stages/open inclusions, finite cancellation/
graph ambient compression, true open tower, absolute CH compatible nestedballs,
relative CH marked-standardness/design-gap quotient, and placement/smoothing/
recognition in ORIGINAL punctureM. Interior(CH) standardness does not supply
relative attaching-pair statement. No n≥5 theorem at4, no missing standardness
axiom/field or extra final premise. Original target absent, no submission.
Primary PDF research/sources/freedman1982.pdf SHA
`e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`.

The next turn should pursue actual attachment/framing/collar geometry, not
repeat completed flowboxes, SDRs, local inverses or tube-existence helpers.
Goal remains ACTIVE with substantive actual progress this turn.
