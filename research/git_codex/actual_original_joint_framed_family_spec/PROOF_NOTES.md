# At-layer proof recipe for the original selected repair

Read-only source supplement to `REPORT.md`. This follows the original source-integrated family at `I0fae821db` and the joint framed supplier `C05f72041c/I80fbe74e7`. These are Lean-shaped proof fragments for the new owner. No independent compilation was run.

Use the old At telescope with `[Fintype J]`, and add only the available `hR : 0 < R`, `hSmoothG`, `hRankG`, `hInteriorG`, `hDoubleG` and original unit signs `hMu` as **private adapter inputs**. The public original theorem derives them before descending into the selected family. Here `hOld` is already `repairedSphereAtWithThickenedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit`. It is the selected output at `hRepair hv hNonzero`. There is no need to replay the old signed-square or thickening theorem. The original `hg` is continuity on the closed source. The generic joint theorem consumes the separate `hSmoothG` for the whole original map.

## Prepare the old labeled signs in the selected adapter

Keep the original `hFeet`, `hSigns`, `finiteJ`, and `vi := ⟨v.val,ball_subset_ball hSign.le v.property⟩`. `OriginalWhitneyThickenedFamilyAdapter.lean:21–31` supplies the exact small private congruence proof used at lines 59–72. It can be reproduced locally if its private visibility prevents reuse:

```lean
private theorem coefficient_congr_source_points {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X)
    {p p' : CellBoundary 3} {y y' : ℂ}
    (hp : p = p') (hy : y = y') (h : S p = g y) (h' : S p' = g y')
    (u wFrame : EuclideanSpace ℝ (Fin 2)) :
    orientedSpherePlaneCoefficient oX S g p y h u wFrame =
      orientedSpherePlaneCoefficient oX S g p' y' h' u wFrame := by
  cases hp
  cases hy
  rfl
```

In `selectedThickenedCornerSphereProperty`, apply this to the **pre-repair** ledger `E vi` to construct `hLower` and `hUpper` on its labeled feet. These two subproofs are the old adapter's existing code with the congruence name changed:

```lean
  · intro k u wFrame i hFrame
    dsimp only [i] at hFrame ⊢
    obtain ⟨_,_,hp,hy,_,_,_⟩ := hFeet vi k
    obtain ⟨hL,_,hLowerRaw,_⟩ := hSigns v k
    exact (coefficient_congr_source_points oX _ g hp hy _ hL u wFrame).trans
      (hLowerRaw u wFrame (hp ▸ hFrame))
  · intro k u wFrame i hFrame
    dsimp only [i] at hFrame ⊢
    obtain ⟨_,_,_,_,hp,hy,_⟩ := hFeet vi k
    obtain ⟨_,hU,_,hUpperRaw⟩ := hSigns v k
    exact (coefficient_congr_source_points oX _ g hp hy _ hU u wFrame).trans
      (hUpperRaw u wFrame (hp ▸ hFrame))
```

The above code assumes the old `let i := some …` in each sign hypothesis as in `OriginalWhitneyThickenedAtTarget.lean:95–104`. If the new private adapter writes the labels directly, omit `i` and `dsimp only [i]`. Use the old lower and upper sign fields for the same `v,k`, with opposite sign on the lower label. `hMu` is the original `hUnits` from the protected selected family, not a normalized replacement sign chosen later.

## Exact At destruct, frame transport and supplier call

The original thickened forget theorem `OriginalWhitneyThickenedAtCore.lean:65–75` gives the exact `obtain`/`refine` order. Keep the old witness data byte-for-byte in the reassembly. The names `hLower k` and `hUpper k` here are the two pre-repair ledger signs just described:

```lean
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,hCorners⟩ := hOld
  letI : Fintype (expandedSphereHits S' g R) :=
    Fintype.ofEquiv (Option (Sum J J)) E'
  have hFinite' : (Set.univ : Set (expandedSphereHits S' g R)).Finite := Set.finite_univ
  have hSignRepaired (a : Option (Sum J J)) (m : ℤ)
      (hOldSign : ∀ u wFrame, positiveFrame (E a).val.1 u wFrame →
        orientedSpherePlaneCoefficient oX S g (E a).val.1 (E a).val.2
          (E a).property u wFrame = m) :
      ∀ u wFrame, positiveFrame (E' a).val.1 u wFrame →
        orientedSpherePlaneCoefficient oX S' g (E' a).val.1 (E' a).val.2
          (E' a).property u wFrame = m := by
    intro u wFrame hFrame
    have hp : (E' a).val.1 = (E a).val.1 := congrArg Prod.fst (hValues a)
    exact (hCoefficients a u wFrame).trans (hOldSign u wFrame (hp ▸ hFrame))
  refine ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,?_⟩
  intro L hRealizes k hMatch
  let i : Option (Sum J J) := some (Sum.inl k)
  let j : Option (Sum J J) := some (Sum.inr k)
  have hPair : matchedCircleWithBothThickeningsForPairProperty S' g R E' i j :=
    hCorners L hRealizes k hMatch
  refine ⟨hPair,?_⟩
  exact nativeWhitneyJointFramedReplacementFromPairTarget_holds
    X (Option (Sum J J)) oX S' g R E' i j (mu k)
    hR hSmooth hSmoothG hRank hInterior hRankG hInteriorG
    hSpherePairs hDoubleG hFinite' hPair (hMu k)
    (hSignRepaired i (-mu k) (hLower k))
    (hSignRepaired j (mu k) (hUpper k))
```

The original `hCoefficients` already compares the exact coefficient at **both** dependent source parameters and both incidence proof terms. At this layer only the first projection of `hValues a` is needed, to transport `positiveFrame`. There is no additional cap-coordinate cast between `hCoefficients` and `hOldSign`. The old `hSpherePairs` uses precisely `{pq | pq.1 ≠ pq.2 ∧ S' pq.1 = S' pq.2}`, definitionally `ActualNativeWhitneyMiddleEdgeRooms.spherePairs S'`. The `Fintype` transfer uses the same repaired `E'`. `Set.finite_univ` is already used in `OriginalExpandedLedgerFamily.lean:117–119`, so it is a known local spelling. Keep the same original `H,V,E',hu'` and existing labels, and pass the sole returned generic `D/C/…/β/…/Pₜ` witness without further selection.

## Original rank, interiority and radius arguments

The outer original theorem has `hWitness : OriginalImmersionWitness T hT w F g` and its separate `hDoubleG` on `OriginalExpandedDisk T w`. Preserve `hWitness` for the output and unpack its fields with `obtain`:

```lean
  obtain ⟨_hContF,_hReadF,_hRangeF,hSmoothG,hRankG,hIntG,_hContG,
    r₀,hr₀,hRoom,_hRest⟩ := hWitness
  have hCenter : z₀ ∈ ball (0 : ℂ) R := hRoom (mem_closedBall_self hr₀.le)
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp hCenter)
  have hInteriorG : ∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z) :=
    fun z _ => hIntG z
```

Here `R` is the literal `OriginalExpandedDisk` radius `(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)` and `z₀` the exact original disk gluing of `originalHit T w`, both definitionally as in `OriginalImmersionCapPairTarget.lean:28–29`. `hRankG` and `hDoubleG` can be supplied at the literal `closedBall 0 R` by this abbreviation. Keep these values as proof data through all intermediate adapters. The old cut radius `r` and the cap perturbation radius have different roles. The completed generic theorem does not require a new `S'` self-transversality input, although that old field is retained in the result.
