# Theorem 8.1 on the model side — architecture and work plan (Claude, 2026-10-19)

Source: Freedman 1982 §5 pp. 401–403 (the design as `A/Wh_S`), §6 pp. 405–407 (holes, threading disks and their
properties (1)–(4)), §8 pp. 426–431 (`D(α)`, Steps 1–3, Lemma 8.1, Stages 1–4). Coordination note:
`coord/handoffs/CLAUDE-NOTE-20261019-theorem81-model-side.md`.

## 1. Model coordinates

Freedman works in `Y = D² × (D² − D') = D² × S¹ × (0,1)` (p. 426) and adds the type III cell `D' × D'` and the
collar of the attaching region at the end ("preliminary reduction", p. 426). In the Lean model
`Ambient = Real.Angle × ℝ × ℂ`:

| Freedman | Lean |
|---|---|
| circle `S¹` of the second factor | `p.1 : Real.Angle` (`θ`) |
| radial collar coordinate `(0,1)` | the level `p.2.1` (`y₁`) |
| first factor disk `D²` (`D'` inside) | `p.2.2 : ℂ` (`w`) |
| 3-dimensional solid torus `D' × S¹_c` at level `c` | `levelSet V c`, `V ⊆ Real.Angle × ℂ` |

So the type I elements are exactly the level-set situation of `LevelStages`.

## 2. The design datum (interface to the CH side)

A Cantor tree of charted 3-dimensional ramified Whitehead stages: for every word `e ∈ {0,2}ⁿ`, finitely many
pairwise disjoint 3-dimensional charted solid tori. The children of a torus are charted standard tubes
(`levelTube (1/64)`) in parallel sub-tori of its chart, with one sub-torus per ±-labelled child and a reflection
`w ↦ w̄` for `−`. Transverse diameters tend to `0`. The 4-dimensional stages are
`X_n = ⋃_{|e| = n-1} X^e_n × I_e`, with `I_e` the closed Cantor intervals. The CH side (Theorems 5.1–5.3) must
produce such a datum, together with the embedding `f` of the design, for an actual `CH_Q`. The model side works for
every datum (Addendum A).

## 3. The decomposition and the three steps (p. 426–431)

- `Wh` = components of `⋂ X_n` (Cantor-level generalized Whitehead continua).
- Boxes `B^j_k` = components of `int X_k ∩ (k-th middle thirds)`.
- Disks `d^j_k` = graphs `δ + θ(δ)` over 3-dimensional immersed spanning disks with clasps (p. 407). They satisfy
  (1) embedded in `A − J_k`, (2) pairwise disjoint, (3) each meets each element of `Wh` in at most one point,
  (4) each element of `Wh` meets at most one disk.
- `D(α⁻)`: set 1 = `Wh` elements meeting no disk; set 2 = `d ∪ hairs(d)`; the `Q_i` = box closures with the `Wh`
  elements of `∂B` collapsed.

| step | content | toolbox | status |
|---|---|---|---|
| Step 1 | `α₁ : Y → Y/Wh` ABH (Addendum D) | `shrinksInside_of_localLevelStages` (local unclasping into the free middle third, `LocalLevelUnclasp.lean`) + `nearHomeomorphismRel_of_definingSequence`; alternatively the global `nearHomeomorphism_of_standardLevelStages` | model move done; design charts missing |
| Lemma 8.1 | `α₁` ABH rel each `d`, so `α₁ d` is flat | `shrinksInside_rel_of_localLevelStages` (`LocalLevelRelUnclasp.lean`: disk-fixing local unclasping `exists_localRel`) + `nearHomeomorphismRel_of_definingSequence` + `NearHomeomorphismRel.image_flatTwoCell` (FLATPERSIST) | model move and criterion done; design charts (straightened disks) missing |
| Step 2 | `α₂` (images of disks): Theorem 7.2, null + flat | `theorem81_assembly` hypotheses `hnull₂`, `hflat₂`, `largeFiberValues_finite_of_nullFamily` | ready given Lemma 8.1 and nullity of the disks |
| Step 3 | `α₃` (`Q_i`): star-like neighbourhoods via the mapping cylinder `M(S³ → d)`, Addendum C/E product structures, Corollary 7.1 transport (Stages 1–4) | `theorem81_assembly` `hstar₃`; Addenda C/E from the level move (Theorem 7.4) | open |
| III + collar | `D' × D'` and the attaching collar | `nearHomeomorphismRel_of_single_flatFourCell`, `Localization` | ready |

Key distinction (found while planning): Step 1 and Lemma 8.1 shrink Cantor-level continua whose 4-dimensional
stages are separated by free middle thirds, so a **local** unclasping into the middle third works and can fix the
disk. Theorem 7.4 proper (all levels, used through Addenda C/E in Step 3) needs the **global** Andrews–Rubin twist
(`LevelUnclasp`).

## 4. Order of work

1. `DesignModel.lean`: Cantor words and intervals, the 4-dimensional stage sets from a datum, `Wh`, boxes; the
   level charts (3D chart × piecewise-linear level map onto a neighbourhood of `I_e`); Step 1 absolute from
   `nearHomeomorphism_of_standardLevelStages` (checks `hsrc`, `hdisj`, `hcomp`, `hvert`, `hslab`).
2. A self-similar standard datum (one chart per child, parallel sub-tori for ramification): shows the interface is
   inhabited and gives the unramified/ramified Whitehead decompositions of the design concretely.
3. `LevelRelUnclasp.lean`: the disk-fixing local move for level-type stages, then the relative criterion.
4. The disks in standard position, with properties (1)–(4) and nullity.
5. Step 3 (Addenda C/E pair forms, the mapping cylinder neighbourhood), then `theorem81_model`.
