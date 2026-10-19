# DS-033 handoff — square transport of actual homotopy equivalences (partial, bounded)

**Source**: `research/git_deepseek/DS-033-square-equivalence/SquareHomotopyEquivalence.lean`
**Environment**: `/tmp/ds33` + the DS032 objects + the Codex `kan_homotopy_join` objects + the
recorded `manifold_equivalence` environment (official 4.35).
**Compile attempts used**: ~13 of the permitted 24 within the time window.

## Proved (compiles)

```lean
def reflEqH (f g : X ⟶ Y) (h : f = g) (H : SSet.Homotopy g g) : SSet.Homotopy f g

theorem left_triangle [SSet.KanComplex A]
    (a) (b) (d) (d') (ra) (q) (hSq : d ≫ b = a ≫ d')
    (Har : SSet.Homotopy (a ≫ ra) (𝟙 A)) (Hdq : SSet.Homotopy (d' ≫ q) (𝟙 A')) :
    Nonempty (SSet.Homotopy (d ≫ (b ≫ q ≫ ra)) (𝟙 A))
```

— the left triangle of the square transport, assembled exactly per the packet's route
(`d ≫ b ↦ a ≫ d'` by the square, `whiskerLeft a (whiskerRight Hdq ra)`, then `comp … Har`), using
the actual DS032 `comp`/whisker helpers and the `KanHomotopyJoin.whiskerLeft`.

## Remaining: the right triangle (literal residual)

`right_triangle` is written in the snapshot `SquareHomotopyEquivalence-RIGHT-SNAPSHOT.lean` with the
whole chain (`hIns` via `reverse Hbr` whiskered, `hSm` the square equality, `hHra` the `Hra` whisker,
`hMid`, `hHq`, and `comp`/`comp`/`comp`).  The literal residual is the **associativity spelling**
between the chain links: e.g.

```
error: Application type mismatch: the argument hchain
has type  SSet.Homotopy (((b ≫ q ≫ ra) ≫ d) ≫ b ≫ rb) (b ≫ rb)
but is expected to have type  …
```

i.e. the `comp`'s intermediate endpoint must be written in exactly the same left-associated
spelling as the previous link's endpoint.  The fix is mechanical: state every link's endpoints in
one fixed spelling (all left-associated, e.g. `(((b ≫ q ≫ ra) ≫ d) ≫ (b ≫ rb))`), or transport each
link with `Eq`-rewrites (`▸`) before `comp`.  No mathematical obstruction.

## Assumptions / limits

Only `[SSet.KanComplex A]` and `[SSet.KanComplex B]`; `rb ≫ b` is not used and is omitted with this
note; no inverse/homotopy-equivalence/fibration premise about `d`, no changed square, no full
`ModelCategory`, no extra Kan instance.  The original `d` remains the terminal map.  No
all-owned/library census was run.  This is not S2 and not Freedman.

No terminal axiom query is claimed for the right triangle (it does not yet compile); the left
triangle compiled in the recorded environment.

## Build evidence for the committed source

The committed `SquareHomotopyEquivalence.lean` (left triangle only) compiles with **0 errors** in the
recorded environment, and the terminal axiom query is:

```
'DS033.left_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## FINISH round — the full contract compiles

The missing end links were exactly as the coordinator diagnosed: the snapshot's `exact ⟨hchain⟩`
omitted `hIns` and `Hbr`.  Replacing it by `exact ⟨DS032.comp hIns (DS032.comp hchain Hbr)⟩` made
the whole right triangle compile after one further explicit transport inside `hSm` (the square
equality, transported with `rw [show … from by simp only [Category.assoc]]` then `rw [hSq]`, not by
rewriting the chain).

Final source compiles with **exit 0** (olean 87872 bytes) and all four terminals were axiom-checked
in the same environment:

```
'DS033.left_triangle'             [propext, Classical.choice, Quot.sound]
'DS033.right_triangle'            [propext, Classical.choice, Quot.sound]
'DS033.exists_square_transport'   [propext, Classical.choice, Quot.sound]
'DS033.nonempty_square_transport' [propext, Classical.choice, Quot.sound]
```

The combined terminal is

```lean
theorem exists_square_transport [SSet.KanComplex A] [SSet.KanComplex B] … :
    ∃ r : B ⟶ A, Nonempty (SSet.Homotopy (d ≫ r) (𝟙 A)) ∧
      Nonempty (SSet.Homotopy (r ≫ d) (𝟙 B))
```

with `r := b ≫ q ≫ ra`, plus the `Nonempty`-input wrapper `nonempty_square_transport`.  Only
`[KanComplex A]` and `[KanComplex B]` are used; `rb ≫ b` is assumed by the wrapper's interface only
as one of the transferred homotopies and is not needed by the right-triangle proof (noted); no
inverse/he/fibration premise about `d`, no changed square, no full `ModelCategory`, no extra Kan
instances.

Evidence file: `coord/handoffs/DS-033-EVIDENCE.md` (exit 0, olean size, the four axiom lines and
the source SHA256).  Compiles used this continuation: 5 of the permitted 6.
