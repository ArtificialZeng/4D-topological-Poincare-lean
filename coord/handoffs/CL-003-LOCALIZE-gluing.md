# CL-003-LOCALIZE handoff — gluing and localization of near-homeomorphism

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈10:02Z).

| item | value |
|---|---|
| commit (candidate) | `01395dbb162b0142dffb8386475db9bf2dcd68f5` |
| base | `a669bbe12aa1c2872463ed0d9d0005d7d2245636` |
| contract | `coord/tasks/CL-003-LOCALIZE.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-LOCALIZE.json` (`proof_submission`, deps `CL-003`, `CL-003-RELATIVE`, both MERGED) |
| gate | `coord/milestones/CL-003-LOCALIZE/20261018T095758Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 45 owned declarations (15 in `Localization`), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Sources (sha256 at the candidate)

| path | sha256 |
|---|---|
| `research/git_claude/shrinking/BingShrinking.lean` | `25b5ed5670e1890b96b8d11a9a539602d007e3bece3fefa51b52fa5a08b98a7b` |
| `research/git_claude/shrinking/RelativeBing.lean` | `21622f6ba74e4f97d4209925fdd79d91a9fb55aa84b3191c0772222700348451` |
| `research/git_claude/shrinking/Localization.lean` | `32cd5f4693e95075b27ff94d7f2040594ed21eb2612998f88920532457784287` |
| `coord/milestones/CL-003-LOCALIZE/20261018T095758Z/AllOwned.lean` | `8a8a0608da78ee5876d953efa06c22ace9a527ee43f17431899a274d1b3cf71e` |

## Content

`SupportedIn π K` (compact saturated `K`, singleton fibres off `K`); `glue_homeomorph` (a continuous injection on `K` onto `π '' K` agreeing with `π` on `frontier K`, extended by `π`, is a homeomorphism `X ≃ₜ Y`; `π` a closed map); `nearHomeomorphism_of_supportedIn`; `nearHomeomorphism_of_nearHomeomorphismRel_subtype` (compact relative shrinking of the piece `K → π '' K` relative to its frontier ⇒ the canonical uniform `NearHomeomorphism π` on all of `X`). This is the "compact-to-global extension" named in Codex's review of CL-003-RELNULL-2, in the form needed for Lemma 8.1 (compact sub-slab containing `S`) and for Theorem 7.4 Addenda on `Y = D² × S¹ × (0,1)`.

## Notes for the reviewer

- `NearHomeomorphism` is the canonical uniform notion; because the approximations equal `π` off `K`, no majorant version is needed here. The full majorant criterion (`CL-003-MAJORANT`) is not claimed.
- The only global hypothesis is `IsClosedMap π` (e.g. from `IsProperMap.isClosedMap`); no local compactness or separability of `X` is assumed beyond metrizability.
- Open: the geometric inputs (`ShrinksInside` for solid tori, defining-sequence properties of `{S_n}`), and the assembly of Lemma 8.1 itself.
