# Interior filling with the original H3 frontier fixed

`originalLensBoundary_interior` proves that both physical edge reads lie in the interior of the chosen smooth atlas on `T.N i 7`. It covers every parameter using the full first corner band, the closed middle trim, and the full second corner band. On the corner bands, the existing corner chart maps both axes from the boundaryless Euclidean model into the actual level. On the trim, the selected rooms put the two coordinate curves inside their respective admitted closed disks.

`originalInteriorLensFilling_holds` takes the caller's existing `χ : Lens ≃ₜ ClosedDisk`, disk map `D`, and lens map `F` with their literal boundary equations from [f01b048d77](../lead_whitney_h3_original_lens_filling/REPORT.md). It applies the prior interiorization theorem to this exact `F`. The output is an interior-valued continuous map `F'` and a typed `F.Homotopy F'`. The homotopy and its terminal map agree with `F` on an open neighborhood of the entire lens frontier. The diameter retains the original descending arc and the upper edge retains the original reversed ascending arc.

The input includes the two actual corner charts and the chosen rooms with their alignment and disk admissions. Endpoint chart admission alone does not supply native interiority on the middle. The resulting filling is continuous and can be passed to the existing collar-to-immersion theorem after the four smooth collar patches agree on their full open overlaps.

## Verification

| Final official build | Elapsed | Peak RSS |
| --- | ---: | ---: |
| [Raw statement 001](build/H3OriginalInteriorLensFillingRaw-001.json) | 21.77 s | 4.63 GiB |
| [Proof 002](build/H3OriginalInteriorLensFilling-002.json) | 13.84 s | 4.66 GiB |
| [Audit 001](build/H3OriginalInteriorLensFillingAudit-001.json) | 15.82 s | 4.96 GiB |

The final Lean 4.35.0 builds completed without warnings within the 240 s, 8 GiB and 8 million heartbeat guards. The first proof attempt needed the literal ascending edge expression exposed before rewriting.

[VERIFICATION.json](VERIFICATION.json) binds the final builds to their sources, object hashes, and compiler-resolved imports. The eight supplier modules are pinned to the original lens filling at `f01b048d77`, the actual rooms and their chart admissions at `f9f61cf385`, and the retained interior filling theorem at `32099c8a73`. The [audit](build/H3OriginalInteriorLensFillingAudit-001.log) checks both exact types, direct supplier dependencies, ten owned constants, and 61,988 constants in their dependency closure. Both proofs use exactly `propext`, `Classical.choice` and `Quot.sound`. The known Lean Init runtime override implementations are absent from the kernel proof closure.
