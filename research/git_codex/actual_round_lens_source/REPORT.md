# Actual round-disk to original polynomial lens source — both assigned targets complete

The unchanged frozen `Poincare4D.ActualRoundLensSource.roundLensHomeomorphTarget` and `roundLensSmoothSourceTarget` are proved by their corresponding `_holds` theorems. `RoundLensRawConsumers.lean` proves both literal expanded frozen statements without additional premises. The original unit disk, polynomial lens, formula and two-point corner set are unchanged. The target SHA256 remains `c1250a867cd912a6756c814edf8d95f5f85ac3a20bfa778c8e64a1f8b7b831d9`.

The supplied dispatch pin is `4b1cf8bd4473542d6a512ee8c3505fe4309ab003`, spec pin `982bc9179dc9508f7b2bdf3a2ee83669cdf73d80`, and predecessor host pin `92eaa08388758748f51eff2004c439f0c8f6ed76`. These are coordinator-supplied provenance labels, not author-verified Git assertions. The root's historical `SPEC_FREEZE.json` correctly records that the target was only typechecked at dispatch. Author `RoundLensSourceTarget-001` compiled, then `TARGET_FREEZE.json` was recorded before any proof build. Target bytes were never changed.

## Checkpoint 1: literal homeomorphism and actual interior

`RoundLensGeometry.lean` proves continuity of the literal formula on all complex numbers, the actual disk inequality in real and imaginary coordinates, membership of its disk image in the original lens, and injectivity on the whole closed disk. The square-root degeneracy at the two endpoint coordinates is handled by deriving that the imaginary coordinate is zero.

`RoundLensHomeomorph.lean` proves surjectivity onto the original lens explicitly. For a lens point (u,v), set x=2u−1 and t=1−x². When t>0, choose imaginary coordinate (8v−t)/sqrt(t). The original lens inequalities put this coordinate between −sqrt(t) and sqrt(t), proving that the constructed point lies in the closed unit disk. The t=0 case is handled separately and gives the correct corner point. The resulting continuous bijection from the compact closed disk to the Hausdorff lens produces the actual homeomorphism with the exact pointwise formula.

The proof also derives, from the original polynomial inequalities, that a plane point is interior to the lens exactly when 0<y<x(1−x). Necessity uses small upward and downward vertical variations inside an interior ball; sufficiency uses the genuine open strict-inequality region. Substituting the literal formula proves open-unit-disk membership iff original lens-interior membership, including correct exclusion of all boundary points.

`CHECKPOINT1_LITERAL_HOMEOMORPHISM.json` records this compiled full target with checkpoint objects. Work continued immediately to the next checkpoint.

## Checkpoint 2: actual global finite-exception smooth source and rank

The raw square-root formula is not claimed smooth away from just the two corners: outside the disk it is nonsmooth along the two vertical lines. `RoundLensGlobalAlpha.lean` constructs the required global correction.

Write t(z)=1−re(z)² and χ(r)=Real.smoothTransition(3−r). The actual smooth scalar cutoff satisfies 0≤χ≤1, χ=1 for r≤2 and χ=0 for r≥3. The constructed alpha has first coordinate (1+re(z))/2 everywhere. Its second coordinate is χ(im(z)²/t(z)) times the raw formula's second coordinate when t(z)>0, and is zero otherwise. This defines a map on all complex numbers.

In the open strip t>0, the quotient, cutoff and square-root expression are genuinely smooth. On the open set 3t<im², the cutoff vanishes on the strip side and alpha equals the smooth baseline ((1+re)/2,0). Every noncorner point outside the strip lies in this second open set. These two genuine smooth neighborhoods prove smoothness on all complex numbers outside the original two-point set.

At the two corners the raw second coordinate is zero, and the corrected second coordinate has norm bounded by the norm of the continuous raw second coordinate everywhere. The squeeze theorem proves continuity there; smoothness supplies continuity at every other point. Thus alpha is globally continuous.

On every noncorner disk point, t>0 and im²≤t<2t. The open set {t>0 and im²<2t} is therefore an actual equality neighborhood on which alpha equals the literal raw formula. Direct endpoint checks establish agreement at the two remaining disk points, giving equality on the whole closed disk.

`RoundLensNativeRank.lean` computes the actual real derivative using the real continuous linear re/im maps, polynomial derivative, product rule and square-root derivative. Its first row is re/2. Equality of derivative outputs therefore forces equal real components; the remaining equation has the positive coefficient sqrt(t)/8 on the imaginary component, forcing equal imaginary components. This proves injectivity of the actual `fderiv`, with no rank premise. The open equality germ transfers this result to alpha at every noncorner disk point and closes the unchanged full global-source target.

`CHECKPOINT2_GLOBAL_SOURCE_AND_RANK.json` records these compiled statements and their objects. This source packet does not assert smoothness at the permitted corners or claim that the raw formula is globally smooth elsewhere.

## Checkpoint 3: literal consumers, kernel checks and provenance

The final `AuditRoundLensSource-001` gate passes **ALL57** owned declarations in seven modules, including 16 generated/internal declarations and 0 private declarations. All owned declarations, without restricting to a namespace or excluding helpers, have recursive axiom closure contained in `[propext, Classical.choice, Quot.sound]`. Owned axioms, unsafe/partial declarations and implementedBy are rejected. The gate also checks actual proof-body dependencies through owned helpers: explicit bijection and compact-to-Hausdorff conversion, polynomial interior proof, genuine smooth scalar cutoff, global continuity bound and squeeze theorem, strip/baseline smoothness, open germ, actual real derivative rank, both final theorems and literal consumers.

Official Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled the packet. Every author build used a 240-second, 5-GiB RSS watchdog and 8-million-heartbeat wrapper bound. Peak measured RSS was 4108550144 bytes. There were 16 author attempts: 7 passed and 9 failed. No watchdog kill occurred. Every failed source snapshot, receipt, compiler log and wrapper/environment snapshot is preserved. All current successful sources have zero warnings.

Failures were ordinary compiler work: an invalid compactness import path; a graph-notation parsing collision with unspaced inequalities and the needed unfolding of an open set; missing registered smooth re/im facts resolved through their real continuous linear maps; tactic indentation and an unspecified limit point; derivative API argument order and constant-division method; explicit scalar/derivative elaboration; and simplification of the component derivative expressions. The final derivative proof is `RoundLensNativeRank-006`, not a successful-rank assumption. Deprecated if/linear-map simplification names in failed attempts were corrected. Failed artifacts remain unchanged.

The immutable original `WholeCollarTarget` source and resolved object have a matching historical successful receipt, copied with its source/log snapshot. Seven directly relevant Mathlib sources and resolved objects are pinned by hashes; their legacy bank has no per-module receipt recorded here, and none is invented or rebuilt. The two named intended clearing-consumer sources are pinned as read-only signature context. Those consumer theorems themselves are not applied by this coordinate packet. No whole dependency-bank scan, hash or rebuild was performed.

## Honest residual DAG and host handoff

Both assigned frozen source targets are complete with no remaining obligations or added success hypotheses. The next separately owned work is composing the actual global source with the independently prepared original mixed-position disk beta and discharging the existing clearing-family geometry. The full original protected-family clearing and final assembly are not proved here. This packet claims neither embedded Whitney/infinite Casson nor DET or the whole Poincare theorem. See `REMAINING_DAG.json`.

`RECEIPT.json`, `BUILD_ACCOUNTING.json`, `CHECKPOINT3_BOTH_RAW_TARGETS_AND_SAFETY.json`, `FINAL_VERIFICATION.json`, `HOST_COMMIT_FILES.json` and `MANIFEST.json` bind the exact sources, two literal targets and consumers, compiler, all attempts, environment/wrapper snapshots, supplier/source-object pins and final gate. `environment/verify_delivery.py` verifies and seals the handoff. Object directories are local rebuild artifacts excluded from the exact nonobject host manifest. The root owns the commit. The author used no Git, dispatched no models, made no foreign writes or predecessor edits, and made no push, UI action, account/billing/security or network change.
