# DS-028 final handoff (this round)

## Delivered this round

**`AdapterPieces.lean`** (receipt to be recorded; compiles under the recorded environment with the
horn-assembly objects):

```lean
def leftBMR  {F} {W} (hW : W ≤ F.domain) :
    BundleMapRepresentative
      (pullback (FamilyBundle (P × I) M W) (Subtype.val : C(parameterClosedBase leftHalf W, (P × I) × W)))
      (tangentMicrobundle (M := Q))
      (F.base.comp (closedParameterBase leftHalf doubleLeft hW)) :=
  closedParameterRepresentative (H := P × I) leftHalf doubleLeft F hW

def rightBMR {F} {W} (hW : W ≤ F.domain) : … rightHalf, doubleRight …
```

— i.e. the existing adapter instantiated **exactly as the correction requires**: the parameter map
is `DS028.doubleLeft` / `DS028.doubleRight` (NOT the identity), `R` is the original `H0`/`H1`
representative, and `V` is the common spatial open.  This is the ADK correction from
`coord/dispatch/deepseek-formal-concat/ACK-CORRECTION.md` (integration `e86ba2ec`) applied and
kernel-checked.  The middle seam then compares `H0(1)` with `H1(0)` — the equality the task actually
supplies — instead of the two paths' half-times.

## Exact unclosed obligation

The two-piece finite closed pasting itself:

* `C : Bool → Set ((P × I) × W)` with `C false = liftLeft W`, `C true = liftRight W` (proved closed and
  covering in `LiftedCover.lean`);
* `f j := (F0 or F1).base.comp (closedParameterBase half double… hW)`;
* `R j := leftBMR hW0` / `rightBMR hW1`;
* `O j k := the open set from exists_ambient_parameter_source` (with `e : ↥leftHalf ≃ₜ ↥leftHalf`
  the identity), whose two output clauses are exactly `hsO` and the value agreement feeding
  `hcompat` through the `UniformlyAgree` source `S₀`;
* apply `glue_finite_closed_representatives`, obtain `g` and `S`, form
  `G := ⟨W, hXW, g, S⟩` and prove the endpoint germs via the pasting's
  `∀ j x, S.toFun x = R j.toFun …` (using `atTime 0` in the left half and `atTime 1` in the
  right).

The scratch attempt reached the point of assembling `C`, `f`, `R` and calling
`exists_ambient_parameter_source`; its residuals were the `Bool.rec` elaborations for the dependent
`f`/`R` and the import of `LiftedCover` (the pieces need `liftLeft`/`liftRight` there).  No
mathematical obstruction; the adapter instantiation itself is proved.

## Limits

No S2 or original-theorem claim.  Three compile attempts used this round as instructed; the
deliverable is the AdapterPieces source plus this handoff.  No acceptance claimed.
