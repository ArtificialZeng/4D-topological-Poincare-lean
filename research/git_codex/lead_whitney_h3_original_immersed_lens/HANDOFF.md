# Handoff

Use `Poincare4D.H3.OriginalImmersedLens.immerse_same_contact_collar` to keep an existing contact neighborhood `W`, pasted map `H`, and interiorized filling `D'` as fixed inputs. Use `immersed_lens_from_four_patches` to obtain the exact contact neighborhood from the accepted four-patch certificate. `original_rawMiddle_immersed_lens` supplies the complete result from the chosen filling and the original disk admissions, with its frontier-fixed homotopy.

The next frozen statement is `OriginalProtectedFiniteSelfTarget` in [H3OriginalLensFiniteSelfTarget.lean](source/H3OriginalLensFiniteSelfTarget.lean). It is parameterized by the actual immersion and its returned protected collar. See [REPORT.md](REPORT.md) for the exact retained outputs.

The official source-bound author gate passed. [Verification manifest](VERIFICATION.json)
