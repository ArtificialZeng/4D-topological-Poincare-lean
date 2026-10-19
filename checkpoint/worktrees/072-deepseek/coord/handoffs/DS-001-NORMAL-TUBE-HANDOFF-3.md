# DS-001-NORMAL-TUBE-GEOMETRY handoff 3: the exact-overlap gluing lemma

Date 2026-10-18. Owner DeepSeek. Proof commit **`87eaa97f`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`2660441e57f2d1b7a018dba056dea9210dc3da824fdeda9c048a365700d72ff1`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched (imports
the frozen `TubeAssembly` olean from receipt `20261018T115428Z`).

## What this round proves (compiled)

`homeomorph_of_closed_cover_exact_overlap`: let `X = T₁ ∪ T₂` and `Y = R₁ ∪ R₂` be **closed
covers**, and let `f : T₁ ≃ₜ R₁`, `g : T₂ ≃ₜ R₂` satisfy

* **agreement** on `C = T₁ ∩ T₂`: `f c = g c` in `Y`;
* **exact overlap**: `f '' C = R₁ ∩ R₂` and `g '' C = R₁ ∩ R₂`,

then the pasted map `X → Y` is a homeomorphism, and it restricts to `f` on `T₁` and `g` on
`T₂`.

**The exact-overlap condition is necessary.** The naive version with agreement only is false:
with `X = T₁ ∪ T₂` two half-lines meeting at `0`, `Y = [0, ∞)`, `f = id` on `[0, ∞)` and
`g(x) = -x` on `(-∞, 0]`, both charts are homeomorphisms onto `Y` and agree at `0`, but the
pasted map is `x ↦ |x|`, which is not injective. The failure is that `R₁ ∩ R₂ = Y` while
`f(C) = {0}`; the exact-overlap hypothesis rules precisely this out. In the tube assembly the
condition has a geometric meaning: the two chart pieces overlap in a **collar**, and their
coordinates agree there; the pieces' images cover the target exactly on that collar.

Proof ingredients: closed-cover pasting (`ContinuousOn.union_of_isClosed`) for continuity; the
overlap injectivity argument (`f x = g y` lands in `R₁ ∩ R₂ = f '' C`, so `x ∈ C` and the
agreement identifies `x` with `y`); and the closed-map characterization of homeomorphisms
(`isHomeomorph_iff_continuous_isClosedMap_bijective`) for the inverse continuity, using that
the pieces' images of closed sets are closed because `R₁, R₂` are closed.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T120904Z/`: official Lean
4.35.0, **25 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Where this sits

* Proved in this scope: the anchored structure, center-in-tube / center-in-disc /
  center-interior-of-disc, the consumer bridge, and now the exact-overlap gluing lemma.
* Next: the **relative finite tube-extension lemma** using this gluing tool — two chart
  pieces of a tube extending each other along a collar, with the collar data supplied by the
  local product charts of the ray. The gluing lemma is the pure-topology half; the remaining
  geometric input is the collar overlap data (from DS-002's locally flat rays) and the
  closedness/local-finiteness bookkeeping of the countable assembly.
* Then: the countable compatible assembly along the proper ray, and the 4-manifold
  inhabitant of `AnchoredFlatChartFamily M 3 ι`.

## Honest boundaries

No consumer additions; the consumer body is frozen. The imported snapshot is author-checked
pending independent review; these 25 declarations are author-checked only. The relative
tube-extension, the countable assembly and the 4-manifold inhabitant are **open**. No
integration or peer acceptance is claimed.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
