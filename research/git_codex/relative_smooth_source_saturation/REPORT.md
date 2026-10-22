# Relative smooth source saturation — assigned frozen target complete

`Poincare4D.NativeInteriorWorkingRegion.sourceSaturationTarget_holds` proves the unchanged `sourceSaturationTarget`. `exact_raw_source_saturation` proves its literal expanded statement. For every R>1, this constructs a globally C-infinity map sigma:Complex→Complex with output norm strictly below R everywhere, identity on a specified open disk of radius greater than one, and output norm strictly above one at every input outside the original unit disk. No successful sigma, diffeomorphism, radial cutoff carrying desired conclusions, or global injectivity premise is an input.

The frozen target SHA256 remains `543966e4b24730f15ee53cb17b654c2fc558441586ee2e00efd511eda2b91b6f`, identical to the immutable integration packet. Author `SourceSaturationTarget-001` compiled before `TARGET_FREEZE.json` and all proof builds. The supplied dispatch pin is `f2610c760d8f4e18311e5c62119df08348e8196f`; the preceding host commit supplied by the contract is `0d80b748c2fcff692c7b88079ed5c31b8b0818d9`. These are supplied provenance labels, not author-verified Git assertions. No Git was used. The upstream target's genuine successful `-003` receipt and pre-freeze earlier attempts are copied with source snapshots/logs and checked separately from author attempts.

## Actual smooth radial construction

`SmoothRadialPrimitive.lean` uses the true polynomial squared radius s(z)=re(z)^2+im(z)^2 and proves its equality to norm(z)^2. Smoothness follows from the actual real continuous linear re/im maps, including at zero; smoothness of the nonsmooth norm at zero is not assumed.

For positive a<b, define chi(s)=Real.smoothTransition((s−a)/(b−a)). The actual Mathlib transition gives a globally smooth cutoff, values in [0,1], zero for s≤a and one for s≥b. The constructed coefficient is sqrt(1−chi(s)+chi(s)*a/s), and sigma(z) is that real coefficient times z.

The radicand is proved strictly positive on nonnegative squared radii. When s≤a it equals one. Otherwise s>a>0, and positivity follows from the actual cutoff bounds and the positive a/s term. The whole map is globally smooth: on the open region s<a it agrees with identity; at every remaining point the denominator and radicand are nonzero and the ordinary quotient, square-root and scalar-product smoothness theorems apply. Thus the apparent division by s causes no singularity at zero. Its locally constant identity extension is proved, not assumed.

The exact squared-norm identity is

    norm(sigma(z))^2 = (1−chi(s))*s + chi(s)*a.

Its algebraic proof treats s=0 explicitly and cancels the nonzero denominator elsewhere. This is the actual norm of the constructed map, rather than an assumed radial bound.

## Bounds, identity neighborhood and full raw producer

`RadialSaturationBounds.lean` proves the strict global upper bound whenever 1<a<b<R^2. For s≤a the map is identity and its squared norm is at most a. For a<s<b the convex combination is at most s<b. For s≥b the squared norm is exactly a. Each case is therefore strictly below R^2, yielding the required norm bound.

For an original outside-unit point, s>1. If s≤a the new squared norm remains s>1. If s>a the convex combination is at least a>1. Thus no original outside-unit point can move onto or into the unit disk.

The same actual map fixes the whole open disk of radius sqrt(a)>1. The explicit epsilon is sqrt(a)−1>0. Any point in that disk has squared radius below a and hence coefficient one.

`SourceSaturationMain.lean` chooses a=(1+R^2)/2 and b=(a+R^2)/2 directly from R>1, proves all strict radius inequalities, and consumes these proved facts to close the unchanged full raw target. Continuity is derived from the globally proved C-infinity property. The target introduces no extra hypotheses.

`CHECKPOINT1_ACTUAL_SMOOTH_BOUNDED_RADIAL_PRIMITIVE.json` records the real compiled primitive and norm/identity bounds. `CHECKPOINT2_OPEN_DISK_AND_FULL_RAW_TARGET.json` records the explicit radius choice and full frozen target. Their compiled objects are preserved separately. Work continued through all authorized checkpoints without review wait.

## Literal and exact corner consumers

`SourceSaturationRawConsumer.lean` states the original raw proposition literally and applies the proved producer.

Only after the full raw target compiled, `SourceSaturationGerms.lean` consumes that theorem to produce a bounded globally smooth sigma that fixes the entire original closed unit disk, agrees with identity on a full open germ at every disk point, and has actual real derivative equal to the identity continuous linear map there. It also proves the exact literal equality

    sigma preimage {-1,1} = {-1,1}.

If sigma(z) is a corner it has norm one; the outside-unit strict lower bound forces norm(z)≤1. Closed-disk identity then gives sigma(z)=z. The converse follows from the same fixation. This argument asserts no global injectivity, embedding, properness, or derivative rank outside the original disk.

## Kernel checks, preserved attempts and bindings

The final gate is `build/AuditSourceSaturation-002.json` and its `.log`: **ALL32 PASS** across seven owned modules, including 6 generated/internal declarations and 0 private declarations. It audits every owned declaration via module ownership, including declarations outside a chosen namespace and generated helpers. Recursive axiom closure is contained in `[propext, Classical.choice, Quot.sound]`; owned axioms, unsafe/partial declarations and implementedBy are rejected. It also verifies actual proof-body supplier edges through owned helpers: smooth scalar cutoff, identity neighborhood, positive radicand, exact convex norm identity, both strict norm bounds, explicit raw producer, literal consumer and the derived closed-disk/corner consumer.

Official Lean 4.35.0 Release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled every successful current source. Each author build used the 240-second/5-GiB RSS watchdog and 8-million-heartbeat wrapper bound. Peak measured RSS was 2445672448 bytes. There were 10 author attempts: 7 passed and 3 failed, with no watchdog kill. Current sources produce zero warnings.

The primitive, bounds, full raw producer and literal raw consumer passed their first attempts. The optional closed-disk consumer first needed an explicit Set Complex annotation, then explicit reduction of id in set membership; both failed compiler attempts remain with full snapshots/logs. The first audit was mistakenly started before that consumer passed, and its missing-module failure is preserved as well. The corrected consumer is `SourceSaturationGerms-003`; the final passing audit is AuditSourceSaturation-002.json. No failed receipt is presented as success, and the final recursive gate permits no error axiom.

The actual inherited official435 environment is snapshotted in this scope; only the new objects directory was prepended. Five directly named Mathlib source modules and resolved objects are pinned, with local source snapshots. Their legacy bank has no new per-module compilation receipts here, and none are invented. The target imports only Mathlib, and no dependency bank was rebuilt or fully scanned/hashed.

## Honest residual and exact host handoff

There is no remaining obligation within the assigned sourceSaturationTarget or its literal and derived consumers. The intrinsic-interior author separately owns the continuity margin R>1. The root and that author own the genuine boundaryless workspace atlas/lift, composition with the already prepared original round disk, and preservation/application of the original clearing-family geometry. This packet neither repeats those constructions nor changes any prepared predecessor. Full original Whitney/Casson assembly, DET and the original Poincare theorem are not claimed. The exact boundary is recorded in `REMAINING_DAG.json`.

`RECEIPT.json`, `BUILD_ACCOUNTING.json`, `CHECKPOINT3_FULL_RAW_CONSUMER_CORNERS_AND_SAFETY.json`, `FINAL_VERIFICATION.json`, `HOST_COMMIT_FILES.json` and `MANIFEST.json` bind the fixed target, all sources, literal consumer, compiler, current objects, all preserved attempts, environment/wrapper snapshots, checkpoints and gate. `environment/verify_delivery.py` checks and seals this packet. Object/checkpoint-object directories are local rebuild artifacts excluded from the exact nonobject host list. The coordinator owns the commit. No Git, models, foreign writes, previous-scope edits, dependency rebuild, push, UI control, or network/account/billing/security change was made.
