# Actual proof and provenance

For each original nonzero q, the map t↦t·q is continuous on the compact closed interval [0,2]. Its image is compact and closed in E4. The inverse image of that closed segment under val:P→E4 is exactly stem(q): t=0 is excluded by the subtype's nonzero proof. Thus closedness is in the correct P, with no false ambient closedness assertion.

If t·q_i=u·q_j with t,u>0, multiplying by t⁻¹ gives q_i=(t⁻¹u)·q_j with a positive scalar, contradicting the actual original separation input. The upper bounds t,u≤2 are not needed for this step.

At x:P, norm(x)>0. The open neighborhood U={y:P | norm(x)/2<norm(y)} contains x. If U meets stem(q_n), a witness y=t·q_n has norm(y)≤2 norm(q_n), so norm(q_n)>norm(x)/4. Only finitely many such n occur by the original positive-threshold condition. This supplies the exact LocallyFinite definition on P without invoking a hidden locally-finite-ray hypothesis.

For each n, W_n={x:P | norm(x)<3 norm(q_n)} is open and contains its entire actual stem: norm(t q_n)≤2 norm(q_n)<3 norm(q_n). The explicit Mathlib EMetricSpace.Paracompact import supplies the actual metric-to-paracompact instance. The unchanged DS003 theorem takes the just-proved closed/disjoint/locally-finite stems and these original norm bounds, and constructs the desired corridors and disjoint closures. This is a real use of the accepted corridor producer, not a replacement of its output by a premise.

The calibration uses a_n=(n+1)⁻¹ and q_n=a_n e0+a_n² e1. Its zeroth coordinate is positive. Triangle inequality gives norm(q_n)≤a_n+a_n²≤2a_n. For ε>0, choose a natural N>2/ε; if ε≤norm(q_n), the norm bound forces n<N, so the threshold set is a subset of finite Iio N. For positive-radial separation, the first two coordinate equations imply a_i(a_i-a_j)=0; positivity implies a_i=a_j, injectivity of inversion and the natural cast implies i=j. The final theorem calls the same producer and retains every center in its own corridor.

Only DS003 and Mathlib references are imported. DS003's source SHA is 2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda, originally accepted as module DisjointCorridors. The selected filename alias DS003CorridorsReview was already freshly compiled and all four of its owned declarations audited in the frozen DS006 peer gate; its exact selected source/main is bound in the centered bank. DS003_PROVENANCE.json records the old source, original independent acceptance and renamed-module fresh verification separately. The current gate counts no DS003 declaration as new authorship.

The first development attempt lacked the explicit metric paracompactness import. The second compiled the whole main producer. The third calibration attempt used inaccurate norm lemma names; the fourth compiled the entire source with zero diagnostics. All attempts remain immutable. No linter was disabled, no conditional desired-output wrapper was added, and no previous source or cache was edited.
