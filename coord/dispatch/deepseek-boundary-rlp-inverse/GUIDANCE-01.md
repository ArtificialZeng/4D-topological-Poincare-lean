# DS031 bounded continuation: actual morphism, not its type

Candidate 72e3abe8 supplies only rlp_mono. Continue the same exact contract; no duplicate writer.
The reported section obstruction is not implicit-binder order: `(⊥_ SSet ⟶ Y)` is a TYPE of arrows, not an arrow. Pass an actual morphism term. Simplest: `i := (⊥ : Y.Subcomplex).ι`; its Mono instance already exists. The top arrow is `SSet.Subcomplex.isInitialBot.to X`, and commutativity follows from that IsInitial.hom_ext. Then use `hf' i (MorphismProperty.monomorphisms.infer_property i)` for HasLiftingProperty and a real CommSq lift. Alternatively use `CategoryTheory.Limits.initial.to Y` with the actual initial-mono instance.

The exact same endpoint-union cylinder target remains. Search only existing SSet.RelativeMorphism, Monoidal and the endpoint subcomplex APIs. A subcomplex union lets you avoid proving a generic coproduct concrete representation if its sup/pushout API already exists. Do not mistake the type of the boundary arrow for its value.

Perform a further ordinary bounded turn, at most eight new compiles, no configured Goal-round change. Record only new terminal #print axioms and its source/command/exit; do NOT rerun all-owned/actual-loader receipt generators. The last receipt repeated 18k lines despite the packet explicitly excluding that work. Existing upstream transitive axiom checks are already recorded. A completed new terminal needs its own real transitive check, not a repeated declaration census.

On failure preserve drafts and give the literal Lean goal/error, not a paraphrased diagnosis. Do not report the entire contract done until the section and actual cylinder homotopy compile.
