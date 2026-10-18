# Actual half-disk interior-position transport

Author: `cell_stretching`, 2026-10-17. **Official 4.35 author FINAL PASS**.

Frozen source: `HalfDiskInteriorPositionTransport.lean`, SHA `e9dfc1137c9f5349fb94a0792258b72e8a59ca0fb7251be9c11c0348553fbdf8`.

The complete source was rebuilt into a fresh object prefix with zero diagnostics and warnings. Its unique public theorem was queried; only `propext`, `Classical.choice`, `Quot.sound`. All 13 explicit source/object/config/checker hashes stayed fixed. Actual author gate 23310 completed exit 0. Evidence: `interior-transport-evidence/verification.json`, exact commands, logs, query and before/after hashes. The normal same-directory 4.35 object is available. Cached earlier verified parameter and historical objects are reused, not claimed freshly rebuilt; this is an author check, not an independent peer review.

## Exact public API

Namespace `Poincare4D.WhitneyFillingPosition.HalfDiskInteriorPositionTransport`:

`parameterized_interior_position g f hg hf E hE hEH havoid hfinite htrans hordinary`.

Here g and every fᵢ are globally smooth maps from ℂ to actual Ambient=ℂ×ℂ. E is finite and contained in `closedHalfDisk`. The four geometric inputs concern every external hit on the **whole** `openHalfDisk`: it avoids E, its source-pair set is finite, the derivative of `difference g (f i)` is bijective, and the hit has a unique preimage in the external surface's whole source. The index type is arbitrary; no finite-index assumption is added by this transport theorem.

The output is a five-part conjunction, all for the **same literal map** `g ∘ phi`:

1. `exceptionalParameters E` is finite.
2. Every hit with ‖z‖<1 avoids `exceptionalParameters E`.
3. For each i the entire set `{p : Ambient | ‖p.1‖<1 ∧ (g ∘ phi) p.1=f i p.2}` is finite.
4. At every such interior hit, `fderiv ℝ (difference (g ∘ phi) (f i)) p` is bijective.
5. Every such hit retains uniqueness of its external preimage among **all** external source points.

## Actual proof and scope

Interior points have norm strictly less than one, so they are neither corner. Their phi image lies in the actual open half-disk. If an interior hit parameter were in `psi '' E`, E⊆closedHalfDisk and the actual identity `phi (psi w)=w` would put its phi image in E, contradicting the original avoidance. Corners are independently excluded by their norm exactly one. No image-preimage assertion is taken from a merely local inverse.

The full finite pair set is transported by the concrete map `(w,u)↦(psi w,u)`. Each actual interior pair is in that image because `psi(phi z)=z` holds on the closed unit disk. Global injectivity of the whole-plane phi is never assumed.

For the derivative, the proof constructs the actual parameter pair map `Prod.map phi id`. Its derivative is `block(Dphi,id)`. Injectivity of Dphi at the actual noncorner disk point is already proved by the literal vertical inverse; the block is then proved injective componentwise and bijective as a finite-dimensional endomorphism. The actual equality

`difference (g ∘ phi) (f i) = difference g (f i) ∘ Prod.map phi id`

and the real Fréchet chain rule show the new derivative is the composition of the original bijective difference derivative and this bijective block. Thus the conclusion is about the genuine difference map, not a declared desired matrix. External whole-source fibre uniqueness follows at the same actual external parameter without restriction or relabeling.

This source transports already constructed interior-position data. It does not construct the initial filling, choose an exit arc, create an ambient Whitney move, or resolve the original four-dimensional theorem. The larger whole-interior filling consumer is a separate module. Frozen earlier Lean/reference/canonical sources and original environments were not modified.

## Reproduction

`python3 research/whitney_filling_position/verify_interior_transport.py`

The gate excludes this author's normal object and uses fresh evidence objects. `interior-transport-environment.json` preserves the direct-development environment; the precise final fresh LEAN_PATH is in `interior-transport-evidence/environment.json`.
