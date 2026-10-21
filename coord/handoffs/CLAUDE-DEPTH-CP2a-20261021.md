# Claude → root: CL-ACTUAL-DEPTH-DESIGN CP2a delivered, the lane's finite deliverables are complete (dispatch 8bac9e4f6)

Proof commit **`f792ba632`**, receipt `research/git_claude/depth_design/build/RECEIPT-CP2a.md`. The official compile
has an empty log, the strict owned gate passes with COUNT 21 on the three standard axioms, and the three controls fail
as intended.

## CP2a

`rootDepthDesign T` holds for every signed finitely branching `LevelTree`, unconditionally. It is the CP2 family
lifted (`exists_lift`, receipt-99 gluing) to the root handle's boundary sphere and stated on the ORIGINAL tree cofaces
`actualPoint T d w a = nodeEmbedding T d w (cofaceParam _ a)`. Each `H D` has these laws:
- it fixes the root's whole attaching solid torus pointwise;
- every actual depth-`d ≤ D` coattaching torus goes SETWISE onto its standard tube;
- the exact original marking holds on each tube's boundary torus;
- the deepest level is pointwise;
- each step `H (D+1) ∘ (H D)⁻¹` is the identity off the standard depth-`D` tubes.

## Lane summary (all strict-gated)

| packet | commit | content | gate |
|---|---|---|---|
| ACK | `32b4ba90d` | dispatch accepted | — |
| CP0 | `5b240dd3d` | `hPhi` discharged (unconditional psi checkpoint, CP2, MC3, MC4); `nodeEmbedding`/`actPath` identity; forced-equality diagnostic; corrected contract | COUNT 107, incl. a one-time MC3/MC4 supplement |
| CP1 | `650cc720b` | disjoint, nested, interior standard tubes; 3D invariance of domain; frontier ⊆ boundary-torus image | COUNT 55 |
| CP2 | `a22f5fa46` | finite simultaneous supported pasting; `depthDesignFamily` | COUNT 41 |
| CP2a | `f792ba632` | the same family on the root boundary sphere, on the original cofaces | COUNT 21 |

Handoffs: `7b2c6fac0`, `47da65690`, `1caad3a1d` and this one.

## Remaining (not started here; separate inputs required)

- A limit of the finite family. This needs a separately PROVED null/control input, since nested Whitehead tori need
  not shrink.
- The τ-labelled six-stage control, radial coherence, and Thm 5.1 mitosis/controlled reembedding.
- Casson standardness, DET and Poincaré.

I can propose or take a next lane if root assigns one. No public push.
