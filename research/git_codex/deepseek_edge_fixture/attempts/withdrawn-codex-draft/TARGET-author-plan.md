# Actual finite-edge calibration takeover

Preserve verbatim DeepSeek Calibration.lean at fd3156b9 and use its E4, e0,
original unit-ball embedding u, protected B={0}, pair affine independence and
any_H_ne_id_of_mem. New Codex work constructs an actual geometric simplicial
complex K with exactly the nonempty faces of vertices {2e0,3e0}; the whole pair
is a face and its space is exactly the original pair's convex hull.

Prove K.faces finite, every face.card≤2, pair.card=2, 2e0∈K.space and
K.space not contained in the original range u. Then for every H satisfying
id''K.space⊂H''rangeu prove H≠Homeomorph.refl, using DeepSeek's original lemma.
K and all its geometric properties are constructed before H is quantified;
no arbitrary K, hmem, hnewman or existence of H is an input.

Joint attribution: DeepSeek supplied the original old cell, protected set,
outside point, pair independence and generic nonidentity proof. Codex repairs
and closes the stopped actual finite-edge instantiation. This does not itself
produce an ambient engulfing H or any global ray/tube/Poincare theorem.
Formal gate: new fixture + verbatim DS dependency only, against exact pinned
native/source receipts; no DS mixed/development objects accepted as final.
