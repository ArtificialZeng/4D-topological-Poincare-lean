# DS-028 progress

## Proved and compiling (receipt `DS-028-TIMEMAPS`, 23 declarations, standard three axioms)

`TimeMaps.lean`: the time maps for the concatenation —

```lean
def atTime (t : unitInterval) : C(P, P × unitInterval)          -- p ↦ (p,t)
def timeReverse : C(P × unitInterval, P × unitInterval)          -- (p,t) ↦ (p,1-t)
def leftHalf  : Set (P × unitInterval) := {z | (z.2 : ℝ) ≤ 1/2}
def rightHalf : Set (P × unitInterval) := {z | (1/2 : ℝ) ≤ z.2}
theorem isClosed_leftHalf / isClosed_rightHalf
theorem leftHalf_union_rightHalf : leftHalf ∪ rightHalf = univ
def doubleLeft  : C(↥leftHalf,  P × unitInterval)                -- (p,t) ↦ (p,2t)
def doubleRight : C(↥rightHalf, P × unitInterval)                -- (p,t) ↦ (p,2t-1)
```

## Remaining

* ~~the reparam compositions~~ **DONE** (receipt `DS-028-PIECES`, 20 declarations): the pieces
  `leftPiece`/`rightPiece` and the four endpoint compositions
  `doubleLeft ∘ atZeroLeft = atTime 0`, `doubleLeft ∘ atHalfLeft = atTime 1`,
  `doubleRight ∘ atHalfRight = atTime 0`, `doubleRight ∘ atOneRight = atTime 1`;
* ~~the actual **finite closed-cover BMR pasting** over `leftHalf`/`rightHalf`~~ **IN PROGRESS**: the lifted
  cover `liftLeft`/`liftRight` on the bundle base is compiled with its closedness and cover
  (receipt `DS-028-LIFTEDCOVER`, 10 declarations); the pasting application itself remains (**was**: with the endpoint
  equality `reparam H0 (atTime 1) = reparam H1 (atTime 0)` (the two germs' common open neighbourhood
  supplies the overlap source), producing the joined representative, its whole-section source and
  the literal endpoint values;
* the **time-reversal** endpoint laws and the final `exists_formal_path_concat` at the germ level
  (via `Quotient.inductionOn` and `Quotient.sound`).
