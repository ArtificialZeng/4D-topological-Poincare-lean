# DS028: reuse the exact existing adapter

Root read partial handoff `5b432549`. The claimed missing transport is already supplied by `LashofFormalHornAssembly.closedParameterRepresentative` at `formal_horn_assembly/ClosedParameterRepresentatives.lean:97`, one of the original packet's explicit inputs (proof 2d7ba6eb, integration 8a0c2ee6).

Set H=P×I, C=leftHalf/rightHalf, a=your leftParam/rightParam, R=the ORIGINAL H0/H1 representative, and V=the actual common spatial W. Its output is literally a BMR on `pullback (FamilyBundle H M V) (Subtype.val : C(parameterClosedBase C V,H × V))`, with base `R.base.comp (closedParameterBase C a hVU)`. It preserves original physical pairs and proves the source/section/fibre fields. Bypass the intermediate leftPiece/rightPiece types; no new transportBMR/reindexBMR is necessary.

Use `exists_ambient_parameter_source` from the SAME file for the common middle-slice source, then finite closed pasting. The handoff parenthetical that the closed half inclusion is an open embedding in the full parameter space is false and unnecessary; the actual induced topology and closed-parameter adapter above suffice.

Next: import these named producers and finish pasting/endpoint laws. No broad search, duplicate helper construction, or old audit. Preserve existing helper WIP/history. This is an API selection correction, not a change to the main task.
