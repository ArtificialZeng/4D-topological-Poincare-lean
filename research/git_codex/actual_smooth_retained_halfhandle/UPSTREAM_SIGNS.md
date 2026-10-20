# Upstream signed-derivative connection — bounded source diagnosis

**Conclusion: the actual upstream family already supplies both required signed derivatives of the original end function on the exact piece used by C/H. No new signed-derivative geometry producer is missing.** A bounded family consumer must retain the returned `RetainedTubeFamily C`, take `piece_derivative_signs` at the SAME dependent index, and pass its two components to the whole smooth/retained producer. The original family theorem still has its explicit finite endpoint/separation hypotheses; this inspection does not turn those into an R-alone endpoint-selection theorem.

Only this document was written. The listed original scopes and adjacent directly needed imports were read; no frozen mathematical source, Git, Engine, compiler or object was modified. Code below records existing signatures or proposed call-site wiring, not a newly compiled theorem or a new mathematical completion.

## Exact local wiring

Let `C : RetainedTubeFamily B S`, `F : BoundaryCompatibleFamily C R.function ι`, and

```lean
x : Σ i : Fin nPairs, Fin (C.pieces i).count
```

For bottom use `f = R.bottom_function`, `ι = bottom (U:Set P)` and stage `m = k n`. Then the SAME data are

```lean
Tₓ := (C.pieces x.1).piece x.2
Cₓ := F.charted.collars x
Hₓ := F.halfspaces x
hs := (C.pieces x.1).piece_derivative_signs R.data.bottom_smooth x.2
```

`Cₓ` is definitionally a `CollaredNeatTube Tₓ R.bottom_function (R.inputs.level (k n)) S`, and `Hₓ` is definitionally `RetainedHalfspaceChart Cₓ R.function (bottom (U:Set P))`. Its saved chart is exactly `F.charted.charts x` by `F.same_chart x`. `hs.1` and `hs.2` are exactly

```lean
deriv (fun t => R.bottom_function (Tₓ.center t)) 0 < 0
0 < deriv (fun t => R.bottom_function (Tₓ.center t)) 1
```

For top use the U-valued `Tₓ`, `R.top_function`, `top (U:Set P)` and `R.data.top_smooth`; the expressions and stage are otherwise identical. No sign transport through a different scalar, newly chosen chart or new tube is required.

Existing code already performs this exact extraction at [BoundaryCompatibleNeatFamily.lean:53](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/boundary_compatible_neat_family/BoundaryCompatibleNeatFamily.lean:53): it takes `hfeet`, takes `hsigns`, and passes `hsigns.1/hsigns.2` to `exists_source_safe_retained_halfspace_chart` on `(Q.collars x)`. The resulting `F.charted.collars x` retains the SAME piece type; refinement changes only permitted collar/correction/radius data, not the original center whose derivative is being signed.

The whole retained consumer call, before the root's native-smooth composition, is therefore the following proposed direct wiring:

```lean
have hs := (C.pieces x.1).piece_derivative_signs R.data.bottom_smooth x.2
exact exists_original_bottom_whole_retained_halfhandle R (k n)
  (F.charted.collars x) (F.halfspaces x) hs.1 hs.2
```

Use the top theorem and `R.data.top_smooth` on the top branch. The root's combined native-smooth producer takes the same Cₓ/Hₓ/hs inputs. The snippet was not separately compiled in this read-only diagnosis; the source type declarations and the already existing extraction above determine the connection.

## Fields and theorem locations

| Actual source | Relevant declaration and exact role |
|---|---|
| [RetainedTubePieces.lean:20](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tube_pieces/source/RetainedTubePieces.lean:20) | `RetainedTubePieces f a S V T`: `signs` at lines29–30 stores signs of the ORIGINAL `f (T.center t)` at `left/right`; `exact_outside` at32–33 covers the actual retained complement, including deleted positive raw islands. |
| [RetainedTubePieces.lean:38](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tube_pieces/source/RetainedTubePieces.lean:38) | `.piece i` is the deterministic `subTube` of the SAME original parent on `[left i,right i]`. |
| [RetainedTubePieces.lean:113](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tube_pieces/source/RetainedTubePieces.lean:113) | `.piece_derivative_signs hf i` converts the stored original signs to normalized times0/1 by the positive affine clock. No new sign input beyond the produced data. |
| [RetainedTubePieces.lean:156](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tube_pieces/source/RetainedTubePieces.lean:156) | `RetainedTubeFamily.pieces i` contains the complete actual pieces of `(B.push i).outgoing ...`; it is returned as `C` by the original family theorem. |
| [CollaredFiniteNeatTubeFamily.lean:32](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_collared_neat_tube_family/CollaredFiniteNeatTubeFamily.lean:32) | `.collars x : CollaredNeatTube ((C.pieces x.1).piece x.2) f a S` at37–38; `.same_neat`, `.charts`, `.whole_source`, `.global_formula` at39–46 retain exact tube/chart compatibility. |
| [BoundaryCompatibleNeatFamily.lean:22](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/boundary_compatible_neat_family/BoundaryCompatibleNeatFamily.lean:22) | `BoundaryCompatibleFamily` has `.charted`, `.halfspaces x`, `.same_chart x` at27–29, so the new C/H come from the same charted family. |
| [OriginalBoundaryCompatibleNeatFamily.lean:24](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/boundary_compatible_neat_family/OriginalBoundaryCompatibleNeatFamily.lean:24) | R-only outer supplier: selects one j/k for both physical ends and returns the actual B/C/Q/F under the stated finite endpoint hypotheses; full signature below. |
| [OriginalCollaredNeatTubeFamily.lean:26](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_collared_neat_tube_family/OriginalCollaredNeatTubeFamily.lean:26) | Earlier R-only outer supplier returning B/C/Q. Its actual finite constructor extracts `.piece_derivative_signs` at [CollaredFiniteNeatTubeFamily.lean:76](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_collared_neat_tube_family/CollaredFiniteNeatTubeFamily.lean:76). |
| [OriginalFiniteNeatTubeFamily.lean:24](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_finite_neat_tube_family/OriginalFiniteNeatTubeFamily.lean:24) | Earlier R-only outer supplier returning B/C/bare family. Its constructor consumes the same signs at [FiniteNeatTubeFamily.lean:103](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_finite_neat_tube_family/FiniteNeatTubeFamily.lean:103). |

The exact signed piece theorem is:

```lean
theorem RetainedTubePieces.piece_derivative_signs
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    {a : ℝ} {S V D : Set M} {p q : M} {T : RegularArcTube D p q}
    (B : RetainedTubePieces f a S V T) (i : Fin B.count) :
    deriv (fun t => f ((B.piece i).center t)) 0 < 0 ∧
    0 < deriv (fun t => f ((B.piece i).center t)) 1
```

Do not use `NeatTube.time_derivative_pos` as a substitute: [NeatTubeData.lean:41](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_original_neat_tube/NeatTubeData.lean:41) signs the TIME COMPONENT of the correction, not the derivative of `f ∘ T.center`. The true height signs are available because the original family also returns `C.pieces`; an arbitrary standalone neat tube does not acquire those signs merely from its record.

## Original transverse nonzero input and genuine sign production

1. The same-R interleaved transverse supplier [ActualOriginalTransverseEndTubes.lean:174](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_original_transverse_end_tubes/ActualOriginalTransverseEndTubes.lean:174) derives the original regular-level condition internally from `R.inputs.bottom_regular (k n)` at220–223 and `R.inputs.top_regular (k n)` at240–243. It invokes the actual supported transversality producer at232–234/252–254, with original end smoothness.
2. The actual perturbation is stored in `B.push i : SupportedTubePush ...`. Its [`.transverse` field at SameFamilyTransverseTubes.lean:25](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_original_transverse_end_tubes/SameFamilyTransverseTubes.lean:25) is

   ```lean
   ∀ t ∈ Icc (0:ℝ) 1, f (ambient (T.center t)) = a →
     deriv (fun s => f (ambient (T.center s))) t ≠ 0
   ```

   `.outgoing_transverse` at49–53 gives this on the exact outgoing tube. This is the genuine original scalar nonzero derivative supplied to the actual retained-complement interval theorem.
3. [ActualRetainedTubePieces.lean:81](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_tube_pieces/source/ActualRetainedTubePieces.lean:81) calls `exists_bottom_retained_complement_intervals` with that `.outgoing_transverse` at87. The top call is114–120. Those interval outputs already contain actual retained feet, original level equalities and ORIGINAL derivative signs, as shown in [ActualRetainedComplementIntervals.lean:21](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_complement_intervals/source/ActualRetainedComplementIntervals.lean:21) (bottom) and52 (top).
4. Positive raw deleted islands are handled honestly. [RetainedSignScalar.lean:15](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_complement_intervals/source/RetainedSignScalar.lean:15) internally constructs a smooth scalar ψ encoding the COMPLETE actual complement, but ψ is equal to original φ−a on a neighborhood of every actual retained foot. In `finite_retained_complement_intervals`, lines91–99 prove `deriv ψ t = deriv φ t` at retained points, and lines109–113 explicitly transfer the endpoint signs BACK to original φ. Thus the output is not merely a sign of ψ.
5. The closed retained parameter locus and compact deleted-island set used by that construction are derived from SAME-R topology by [OriginalRetainedParameterLoci.lean:52](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_complement_intervals/source/OriginalRetainedParameterLoci.lean:52); they are not new arbitrary-level premises in the R-only terminal.
6. `RetainedTubePieces.piece_derivative_signs` then applies the actual positive affine chain-rule signs (`r−l>0`) at lines119–122. [RegularArcSubtube.lean:64](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_arc_subtube/source/RegularArcSubtube.lean:64) and121–123 show the piece center is exactly `T.center (affineTime l r t)`, with the same original normal labels and radius.

The forced excursion result is used only to ensure a nonempty actual complement list: [ActualForcedTailExcursion.lean:52](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_forced_tail_excursion/source/ActualForcedTailExcursion.lean:52) and97 derive **one** genuine negative point from physical component separation by raw-component saturation. This does not identify every retained-complement point with a negative raw height. The separate `NegativeTubePieces` family covers only the raw negative set and is not a replacement for the complete `RetainedTubePieces` used by the boundary-compatible family.

## Complete original boundary-compatible family signature

The following is the exact existing signature, including both physical ends, with its relevant local context; the proof body is omitted. Source: `OriginalBoundaryCompatibleNeatFamily.lean` lines10–80. In particular, endpoint injectivity, late retained endpoints, late ambient-component connections and middle physical-component separation remain hypotheses on a requested finite family.

```lean
namespace Poincare4D.BoundaryCompatibleNeatFamily
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalCollaredNeatTubeFamily ProperCobordism OriginalCountableMorseDecomposition
  ActualClosedTailCompactRegion
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- SAME R and ONE j/k on BOTH original physical ends, with actual finite
source-safe retained halfspaces on exactly the family's stored ambient charts.
The original finite hypotheses are retained; no family/chart/germ/H is input. -/
theorem exists_original_boundary_compatible_neat_family (R : OriginalRealization U) :
    ∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      (∀ n : ℕ, j n < k n ∧ k n < j (n + 1)) ∧ ∀ n : ℕ,
      (∀ {nPairs : ℕ} (p q : Fin nPairs → P),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, bottom (U : Set P) (p i) ∈ retainedSet R (j (n + 1))) →
        (∀ i, bottom (U : Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n + 1))) (bottom (U : Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin nPairs → ℝ → P) (V : Fin nPairs → Set P)
          (T : ∀ i, RegularArcTube
            {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.bottom_function (R.inputs.level (k n))
            {z : P | bottom (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ V T)
          (C : RetainedTubeFamily B {z : P | bottom (U : Set P) z ∈ retainedSet R (k n)})
          (Q : CollaredFiniteNeatTubeFamily C)
          (F : BoundaryCompatibleFamily C R.function (bottom (U : Set P))),
          (∀ x, F.charted.family.regions x = Q.family.regions x) ∧
          (∀ x,
            (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
            (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
            range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
            range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0 : Fin 3 → ℝ) (F.charted.collars x).neat.radius),
            bottom (U : Set P) ((F.charted.collars x).neat.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n)) ∧
            bottom (U : Set P) ((F.charted.collars x).neat.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n))) ∧
      (∀ {nPairs : ℕ} (p q : Fin nPairs → U),
        Injective (FiniteDisjointRegularArcFamily.endpoint p q) →
        (∀ i, top (U : Set P) (p i) ∈ retainedSet R (j (n + 1))) →
        (∀ i, top (U : Set P) (q i) ∈
          connectedComponentIn (retainedSet R (j (n + 1))) (top (U : Set P) (p i))) →
        (∀ i, q i ∉ connectedComponentIn
          {z : U | top (U : Set P) z ∈ retainedSet R (k n)} (p i)) →
        ∃ (γ : Fin nPairs → ℝ → U) (V : Fin nPairs → Set U)
          (T : ∀ i, RegularArcTube
            {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} (p i) (q i))
          (B : TransverseTubeFamily R.top_function (R.inputs.level (k n))
            {z : U | top (U : Set P) z ∈ interior (retainedSet R (j n))} p q γ V T)
          (C : RetainedTubeFamily B {z : U | top (U : Set P) z ∈ retainedSet R (k n)})
          (Q : CollaredFiniteNeatTubeFamily C)
          (F : BoundaryCompatibleFamily C R.function (top (U : Set P))),
          (∀ x, F.charted.family.regions x = Q.family.regions x) ∧
          (∀ x,
            (F.charted.collars x).neat.correction = (Q.collars x).neat.correction ∧
            (F.charted.collars x).neat.radius ≤ (Q.collars x).neat.radius ∧
            range (F.charted.collars x).neat.map ⊆ range (Q.collars x).neat.map ∧
            range (F.charted.family.tubes x).map ⊆ range (Q.family.tubes x).map) ∧
          ∀ (x : Σ i : Fin nPairs, Fin (C.pieces i).count)
            (v : Metric.closedBall (0 : Fin 3 → ℝ) (F.charted.collars x).neat.radius),
            top (U : Set P) ((F.charted.collars x).neat.map (⟨0, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n)) ∧
            top (U : Set P) ((F.charted.collars x).neat.map (⟨1, by constructor <;> norm_num⟩, v)) ∈
              frontier (retainedSet R (k n)))
end Poincare4D.BoundaryCompatibleNeatFamily
```

## Smallest remaining consumer and scope limit

There is **no missing original signed-derivative producer** on this chain. The smallest next task is a family-level integration theorem, on the SAME j/k and dependent indices, retaining the existing B/C/Q/F outputs and producing, for every

```lean
x : Σ i : Fin nPairs, Fin (C.pieces i).count
```

a whole smooth retained half-handle for `(F.charted.collars x)` and `(F.halfspaces x)` at stage `k n`, with signs supplied internally by `(C.pieces x.1).piece_derivative_signs R.data.bottom_smooth x.2` or its top version. It should not add hd0/hd1, h0/h1, a desired retained law, a chosen new chart, or a whole-trace map as new final inputs. Finite simultaneous whole-image separation is its own actual consumer; individual producer existence alone does not prove it.

The R-only OUTER theorem currently returns controlled j/k and a conditional finite-family supplier. It does not internally select a finite spanning set of endpoint pairs or remove the four finite-family hypotheses displayed above. That remaining global endpoint-selection/exchange issue is distinct from derivative signs and is not closed by this document.
