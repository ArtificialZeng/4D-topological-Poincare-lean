# Next actual plumbing collision consumer — bounded specification

2026-10-22 UTC. **Specification only: no new Lean claim, compiler invocation, Git operation, foreign edit, or model call.** This note does not re-audit predecessor kernel gates.

## Decision

Dispatch **uniform collision classification for the SAME `CompatiblePlumbingData.H`**, followed by its literal prescribed-relation compact quotient embedding. The currently proved data are sufficient for this classification; no additional global injection hypothesis is mathematically needed. The existing embedded-normal-neighborhood producer cannot be applied to the immersed disk: its `InjOn d S` premise is genuinely absent and generally false.

Do not dispatch “recognize `FiniteKinkPlumbing.Space sign`” as if this followed immediately. That standardized marked-model comparison is a separate geometric bridge, described below.

## Exact existing input and actual completion evidence

`Poincare4D.ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds :
 Poincare4D.ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget`

- C1 `research/git_codex/actual_global_plumbing_pasting/source/PlumbingPastingUniform.lean`.
- Actual original A/D consumer: `expanded_original_AD_plumbing_consumer` in `source/PlumbingPastingOriginalConsumer.lean` retains the same original W/F/K, chosen protected generic disk `B.beta` and `B.points`.
- Author continuation `HANDOFF_CONTINUATION.json` reports **ALL193/21 proof modules**, 50 internal generated, zero private, std3/safety; `PlumbingPastingAuditFinal-001.json`, uniform002 and exact original consumer002 succeeded. No recompilation was performed for this note; source/evidence pins below. Historic earlier OPEN reports are superseded by CONTINUATION_REPORT.md, not erased.

Literal inputs are defined in C1 `actual_global_plumbing_compatibility/source/GlobalPlumbingTarget.lean`, namespace `Poincare4D.ActualGlobalPlumbingCompatibility`:

- `CompatiblePlumbingData d S P` has actual `H`, open `Omega ⊇ S`, `rho>0`, `delta>0`, smoothness and injective FULL native derivative throughout `Omega × ball 0 rho`; `H(z,0)=d z`.
- Exact same original-chart `left_matches`, `right_matches`; `actual_transition` uses `plumbingTransition`.
- `plumbingTransition l r = (l.Lambda.trans (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ)).trans r.Lambda.symm`: **right inverse after coordinate swap after left triangular change**. Bare swap is not the correct relation in H coordinates.
- Original centers' closed source disks of radius `delta` lie in `interior S`; original finite room radius bounds delta.

`P : Poincare4D.OriginalRawGenericWhitneyFilling.IsolatedDoublePointPacket d S` is at C4 `original_raw_generic_whitney_filling/source/IsolatedDoublePointTarget.lean`. Its actual `representative_orbits`, `mate_swap`, finite representatives and original normal charts identify EVERY original self-pair. Its `no_hidden_sheet` concerns `z∈S` and **d(z)** in original target rooms, not nonzero-normal values of H.

## One exact next target (proposed declaration, NOT compiled)

Use the native X type/classes and exact existing names above. The following new relation is independent of H's equality kernel: it uses only retained centers and retained transition matrices. Standard namespace opens supply the existing unqualified names.

```lean
-- X: Type, TopologicalSpace X, T2Space X,
-- ChartedSpace (EuclideanHalfSpace 4) X, IsManifold JFour ∞ X.
-- d : ℂ → X; S : Set ℂ; P : IsolatedDoublePointPacket d S.
def originalPlumbingStep (G : CompatiblePlumbingData d S P)
    (p q : ℂ × ℂ) : Prop :=
  ∃ i : P.representatives,
    (p.1 - i.val.val.1) ∈ ball (0 : ℂ) G.delta ∧
    (q.1 - i.val.val.2) ∈ ball (0 : ℂ) G.delta ∧
    (q.1 - i.val.val.2, q.2) =
      plumbingTransition (G.jets.left i).change (G.jets.right i).change
        (p.1 - i.val.val.1, p.2)

def actualPlumbingCollisionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P),
    ∃ O : Set ℂ, IsOpen O ∧ S ⊆ O ∧ O ⊆ G.Omega ∧
    ∃ r : ℝ, 0 < r ∧ r < G.rho ∧
      ∀ p ∈ O ×ˢ ball (0 : ℂ) r,
      ∀ q ∈ O ×ˢ ball (0 : ℂ) r,
        (G.H p = G.H q ↔
          p = q ∨ originalPlumbingStep G p q ∨
                     originalPlumbingStep G q p)
```

The input `G` is an **already proved supplier**, not a new success certificate. Compose this target with the exact old raw target to retain its original d/S/P/hypotheses; contractibility and original differential hypotheses are discharged by that supplier, not newly strengthened. This task never replaces G.H, its global frame, centers, or Lambda maps. Empty representatives and empty S must be handled rather than excluded.

## Actual proof decomposition, avoiding duplicate infrastructure

1. **Native near-diagonal local injection already available.** C4 `actual_embedded_normal_neighborhood/source/NativeLocalInverse.lean`, `Poincare4D.ActualEmbeddedNormalNeighborhood.native_local_inverse`, takes actual H smooth on an open T, actual interior H(p), and an actual invertible full differential; produces a genuine partial diffeomorphism agreeing with H on an open source. `LocalDiffeomorphRoom.lean` exports `local_diffeomorph_injection_room`. G supplies rank; dimension4 gives a CLE at `(z,0)`. Interiority there comes from G.zero and `G.jets.free.source_interior`, because S is in that free Omega. **Reuse these suppliers; do not reprove the IFT.**
2. **Original double-pair neighborhoods.** At an original represented pair `(xL,0),(xR,0)`, shrink within G.delta/G.rho and the SAME original normal chart target so both Lambda-transformed coordinate maps genuinely lie in the chart target. This is continuity of finite real CLEs at zero and openness of chart.target. Then inverse-chart injection + left/right_matches gives exact equality iff the stated transition relation. `actual_transition` alone is not sufficient to justify inverse-chart injectivity outside its target. This is the first small genuinely new local lemma.
3. **One compact bad-pair argument.** In total parameter E=ℂ×ℂ define B as actual equal-image pairs that satisfy neither equality nor either explicit step. For every pair on `K×K`, K=`S×{0}`, prove a neighborhood misses B: diagonal case by (1); original off-diagonal coincidence by original P orbit and (2); noncoincidence by continuity and T2 closed diagonal. Thus `K×K ⊆ (closure B)ᶜ`. Apply `generalized_tube_lemma` exactly as C4 `CompactInjectionRoom.compact_injection_room` does, then shrink both source/normal coordinates uniformly. **This adapts that compact proof; calling its InjOn-K theorem directly is invalid.**
4. Restrict the resulting open parameter neighborhood to one O×ball r via existing compact source/normal tube machinery (`Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius`, C4 `actual_immersed_normal_thickening/source/ConstructedNormalFamily.lean`). Restrict O to G.Omega, and r strictly below G.rho. The proof works around S, not merely on S, so a genuine neighborhood is obtained.

The converse transition ⇒ equality follows directly from both matches and `G.actual_transition`; no new mathematical success hypothesis is needed. All neighborhood/domain-membership and genuine chart-target premises must remain visible in the local proof.

## Exact first quotient consumer and markings

For the same r choose compact `D := S ×ˢ closedBall (0:ℂ) (r/2)`. On D generate a Setoid by the **explicit** oriented `originalPlumbingStep G` relation and its equivalence closure. Do not define it by `H p=H q` and then call classification proved.

- The collision target proves that the equivalence closure equals H's kernel on D.
- Descend the actual map `p ↦ G.H p.val`; continuity follows from G.smooth and D⊆G.Omega×ball rho. Kernel equality gives actual injection.
- Compact D gives compact quotient; X is T2. Continuous injection therefore gives an actual `IsClosedEmbedding` of this literal finite plumbing quotient into the SAME X, with value formula `[p] ↦ G.H p`.
- Preserve the zero section `[ (z,0) ] ↦ d z`. Preserve the original source-boundary normal marking `[ (z,w) ] ↦ G.H(z,w)` pointwise. G.source_interior excludes every step involving z∈frontier S; hence this boundary product has no additional identified points. For actual lens S, use the existing actual source comparison to interpret this as the literal original outer solid torus. Do not invent a new standard marking.

This quotient embedding is **not yet** a proof that its image is a rounded smooth kinky handle, or that an attaching framing is zero.

## Existing finite-model consumer and the remaining bridge

`CD/stable435/formal/Poincare4D/FiniteKinkQuotient.lean`, namespace `Poincare4D.FiniteKinkPlumbing`:

- `Space (sign : Fin n → Bool) := AdjunctionSpace (localPorts sign) (FiniteKinkPorts.outsidePort (n:=n))`.
- `instCompactSpace`, `instT2Space`, `isClosedEmbedding_localsInclusion`, `isClosedEmbedding_outsideInclusion`, `port_coherence`, `outerMark`, `isClosedEmbedding_outerMark` are real existing facts about this literal standardized adjunction.
- `FiniteKinkPorts` uses prescribed equally spaced source centers, fixed portRadius/normalRadius and one standard outside planar disk with holes. `GlobalSelfPlumbing.LocalPatch sign` supplies standardized signed local patches.
- `FiniteKinkMarkedAttachment.Children/Space/childMark` consume exactly these standard blocks/outerMark, not arbitrary G.H or arbitrary real triangular transitions.

No supplier was found in the bounded inspected scopes relating this model to the new original-chart H quotient. Needed **after** classification/embedding: enumerate P's actual representatives; identify actual punctured source disk with that standard outside while respecting all original boundary/port parametrizations; absorb real triangular coordinate changes with their actual sign/orientation; prove compatible face identifications and retained outer marking. A coordinate swap alone, an unmarked homeomorphism, or the abstract compact quotient embedding is not this bridge. Model-specific zero-framing and the existing `CandidateFiniteCancellation` remain separate obligations.

## Dispatch recommendation and limits

Give one author the **collision target plus explicit-relation compact quotient embedding** (steps 1–4, followed by quotient consumer). Existing native inverse/compact tube suppliers make it a bounded geometric task; normal-form target containment and original-orbit bookkeeping are the new leaves. Only then dispatch the standard finite marked-model comparison with its exact port map equations. No global H injection, no empty P assumption, no target-as-assumption, no new Boundaryless assumption, no framing/Whitney/DET/Poincare completion claim.

This note is a source-level next-consumer specification. It is not a compiler-certified new theorem or a full proof review of the cited suppliers. The source/evidence pin list is `SOURCE_PINS.json`.
