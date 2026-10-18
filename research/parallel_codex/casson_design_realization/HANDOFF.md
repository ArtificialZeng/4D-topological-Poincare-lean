# Checkpoint: concrete actual block instance

Both new sources and the final gate inputs are frozen. `evidence/verification.json` is FINAL AUTHOR PASS; independent review is pending. No live compile.

Source order:
1. `ActualCapReplacement` — actual sign-only filling maps, whole trace, full shell homeomorphism.
2. `ActualLinearDefiningSequence` — actual arbitrary-sign unramified `LevelTree` defining sequence and native nonshrinking quotient.

Normal loader prefix for a consumer: this directory's `evidence/objects` (the complete accepted-dependency overlay), not the development `objects` directory. `environment.json` also records the original source indexes; final executed environment is `evidence/environment.json`.

Most useful precise APIs, namespace `Poincare4D.CassonDesignRealization`:

```lean
shellHomeomorph (b : Bool) :
  ((range (parentTrace b))ᶜ : Set (Parent b)) ≃ₜ
    ((range (cap b))ᶜ : Set Handle)

actualRegions (sign : ℕ → Bool) :
  CassonDecompositionEnds.Regions
    (CassonGeometricControl.parent (linearTree sign)) Handle

actual_quotient_fibers (sign) (x y : Handle) :
  (actualRegions sign).quotientMap x = (actualRegions sign).quotientMap y ↔
  x = y ∨ (x ∈ residual sign ∧ y ∈ residual sign)
```

`block_outer` keeps the exact original corrected outer marking, `cap_trace` the entire original zero-child attaching trace. `finite_layer_cover/trace/overlap` retain those maps at every depth. `outerPoint_not_mem_residual` and `quotient_outerPoint_injective` keep the complete original root solid torus unaffected by the quotient.

Read `CONSUMER_CONTRACT.md` before any standardness consumer. In particular this does not close a general Casson/design input. A next actual geometric task is arbitrary-finite marked cancellation plus multi-level corrected/raw compatibility, or constructing the actual Whitehead/unknotted-slice identification of these finite layers. Adding shrinking of their original branch fibers as an assumed field would be invalid. Neither the dyadic design nor the two final holes⁺/gaps⁺ decompositions are constructed here.
