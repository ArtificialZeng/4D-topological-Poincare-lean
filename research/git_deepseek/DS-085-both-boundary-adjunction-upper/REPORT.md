# DS085 report: same-A both-boundary adjunction onto original upper sublevels

## Scope and inputs

Writable scope: `research/git_deepseek/DS-085-both-boundary-adjunction-upper/`.
Main module: `BothBoundaryAdjunctionUpper.lean`.

Accepted dependencies used exactly as inherited (no rebuild):

- DS084 `b29d2409ccbcf312ddab8ea5d7a43b18d711f358`: `TopBoundaryQuotient.lean`.
- DS083 `94c9ea1ecedfd3005b3c1df1c6712c359a537861`: `BottomCompositeValues.lean`.
- DS081 `d30747b0a6ddd843ef820221bf7f6e24a464273e`: `OriginalAdjunctionEndRestrictions.lean`.
- Bottom quotient source inherited from DS082
  `05b0fb413585d9102198c10d4ff8f87915770708` (`OriginalBoundaryAdjunction`).

The final producer has exactly the original inputs `F`, `hends`, `c`, `hc`,
`η`, `hη`, `hg`, `hsub`, `hbottom`, `htop`.  No `A`, `E`, `Φ`, `eB`, `eT`,
field, flow, desired homeomorphism or trace certificate is supplied by the
caller.

## Result

`exists_originalAdjunction_end_restrictions` is invoked exactly once in the
saved source, inside
`exists_bothBoundaryAdjunctionUpper_core`.  On the single returned
`A`, `E`, `Φ`, define

```lean
QB := bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous
QT := topBoundaryAdjunctionHomeomorph A htop hg.continuous
EB := QB.trans eB
ET := QT.trans eT
```

The checkpoint theorem `exists_bothBoundaryAdjunctionUpper_core` returns on
that same `A` the actual homeomorphisms

```lean
EB : bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
  {x : P // f₀ x≤c+A.b/4}
ET : topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
  {x : U // f₁ x≤c+A.b/4}
```

together with the retained DS081 ambient formula `he`, both arbitrary-point
values, and both inverse values.  The arbitrary-point values are the DS081
`hBforward`/`hTforward` formulas applied to `QB z`/`QT z`; the inverse values
use `QB (EB.symm x) = eB.symm x` and `QT (ET.symm x) = eT.symm x` by
`Homeomorph` inverse laws, then the DS081 `hBinverse`/`hTinverse` formulas.

The final theorem `exists_bothBoundaryAdjunctionUpper` returns that same
single `A`, `E`, `Φ`, `EB`, `ET` and all nine explicit conjunctions:

1. the DS081 ambient value `(Φ z).val = E (allStrataPastingHomeomorph A ...)`;
2. every bottom quotient point value through `EB` and `QB`;
3. every top quotient point value through `ET` and `QT`;
4. every actual `f₀` upper point inverse value;
5. every actual `f₁` upper point inverse value;
6. every original bottom lower-copy `x`:
   `bottom U ((EB (adjunctionLower ... x)).val)` equals
   `(Φ (A.cut.lowerCopy ⟨bottom U x.val, ...⟩)).val`;
7. every original bottom whole-cell copy `q`:
   `bottom U ((EB (adjunctionCell ... q)).val)` equals
   `(Φ (A.cut.cellCopy (bottomBoundaryCellInclusion q))).val`;
8. the top mirror of 6 using `ET`, `topBoundaryFaceInclusion`,
   `topBoundaryAttaching`, `htop`;
9. the top mirror of 7 using `ET`, `ET`'s cell copy and
   `topBoundaryCellInclusion`.

Values 6–9 are obtained by specialising the value identities 2–3 and
rewriting with the complete composite formulas already proved in DS083
(`bottomBoundaryAdjunctionHomeomorph_lower`, `_cell`) and DS084
(`topBoundaryAdjunctionHomeomorph_lower`, `_cell`).  The lower/whole-cell
argument subtypes are the inherited original ones (including the original
`A.cut.δ` proof terms); no new quotient, cell model, embedding, set equality,
continuity or Sigma construction is introduced.

## Verification evidence

- `python3 compile.py BothBoundaryAdjunctionUpper` — exit 0, no output:
  `build/BothBoundaryAdjunctionUpper-002.txt` is empty; the checkpoint
  compilation is `-001`.
- `python3 make_audit.py BothBoundaryAdjunctionUpper` regenerated the
  all-owned audit only from the local module.
- `python3 compile.py Audit` — exit 0:
  `build/Audit-002.txt` reports `COUNT 4`, no nonstandard axioms, no
  unsafe/partial/implementedBy declarations, and the four owned declarations
  `exists_bothBoundaryAdjunctionUpper`,
  `exists_bothBoundaryAdjunctionUpper_core`, and the two inherited
  `congr_simp` helper declarations all depend only on
  `[propext, Classical.choice, Quot.sound]`.
- `READY_FOR_COMMIT.json` binds the latest matching saved-source receipts for
  both `.lean` files and the final `Audit`; `next_step` records the completed
  status.  The manifest was regenerated after the report so the report file is
  included; the bound source hashes are unchanged.

## Honest boundary

This is a same-`A` finite two-boundary original-cell crossing consumer: it
composes the actual inherited bottom/top quotient homeomorphisms with the one
DS081 end-restriction output and exposes the requested point, inverse and four
original lower/whole-cell values.  It does not claim or complete deep-fixing,
all critical values, proper∞, Whitney, cancellation, HC product, DET,
smoothing, smooth Poincaré, or the original topological Poincaré theorem.  No
Engine/index/GUI/model-call/runtime-reset or other-scope write was made.  Root
owns registration and commits; the existing cumulative call budget/history and
daily cap were not reset.
