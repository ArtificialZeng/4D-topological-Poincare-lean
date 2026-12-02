# Continuous retained Whitney lens for the original H3 circle

`originalLensFilling_holds B p` fills the original `physicalCircle p` in the actual level `T.N i 7`. The proof uses the same chosen `BSystem T i`, paired hits and two physical arcs. It invokes the based contraction from [07d11b0282](../lead_whitney_h3_original_circle_nullity/REPORT.md), then applies the existing retained-lens filling theorem to that exact circle.

The disk boundary agrees pointwise with `physicalCircle p (retainedWhitneyCircleRead z)`. The lens map is the disk map composed with the supplied homeomorphism `χ : Lens ≃ₜ ClosedDisk`, with the original `BoundaryComparison χ`. Its diameter reads `B.d p.k (p.dArc t)`, and its upper edge reads `B.a p.j (p.aArc (unitInterval.symm t))`. The upper edge is parameterized from the first hit to the second. The existing circle traverses the ascending arc from the second hit to the first, so the proof uses `1 - t/2 = ((1-t)+1)/2` for the second half of the very same circle. The real-time auxiliary maps are clamped outside the original interval and agree with the original maps at every boundary parameter.

The filling is continuous. The smooth middle tubes and corner collar, the prescribed normal data, and the embedded Whitney disk remain separate proof obligations.

## Verification

| Final official build | Elapsed | Peak RSS |
| --- | ---: | ---: |
| [Raw statement 002](build/H3OriginalLensFillingRaw-002.json) | 11.96 s | 4.60 GiB |
| [Proof 002](build/H3OriginalLensFilling-002.json) | 8.58 s | 4.64 GiB |
| [Audit 001](build/H3OriginalLensFillingAudit-001.json) | 14.90 s | 4.92 GiB |

Official Lean 4.35.0 ran with 240 s, 8 GiB and 8 million heartbeat limits. All final runs completed with zero warnings. The initial raw and proof builds also succeeded using both inherited search paths. The final runs use only the original H3 search path and the new scope. The verified existing unified environment resolves the retained-lens imports to their exact author objects. [VERIFICATION.json](VERIFICATION.json) records hashes and direct compiler resolutions for the three final runs and seven accepted supplier modules, including the integrated lens supplier at `1a1bd9d35a` and exact nullity at `07d11b0282`.

The [audit](build/H3OriginalLensFillingAudit-001.log) checked the two literal theorem types, original source owners and direct proof dependencies, eight owned constants, and 61,601 constants in their dependency closure. The proofs use exactly `propext`, `Classical.choice` and `Quot.sound`. None of the six existing Lean Init runtime override implementations occurs in the kernel proof closure.
