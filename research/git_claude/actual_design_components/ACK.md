# ACK — CL-ACTUAL-DESIGN-COMPONENTS (infinite Casson standardness lane, leaf S4)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope `research/git_claude/actual_design_components/`.

**Authority.** The user, in this Desktop session on 2026-11-06 (继续做 S4), with a standing goal: follow GPT/Codex
progress and avoid duplicate work. A check at the start found no Codex task on the design, Whitehead or
standardness lane; Codex's live work is Whitney piping, caps and tubes.

**Leaf.** Make the S3 decomposition literally Freedman 1982 p. 394:
- the tubes are closed solid tori;
- each child lies in the interior of its parent;
- the end classes are the connected components of `⋂ X_n` (the definition of `Wh_Q`).

There are three frozen targets in `source/DesignComponentsTarget.lean`: a generic one, the coattaching solid torus,
and the root boundary sphere.

**Correction to the S3 report.** It said the standard patterns are "built through `WhiteheadModel`, which bears on S4".
`WhiteheadModel` appears in the supplier frontier only as model infrastructure: the `Real.Angle` compactness and
connectedness instances and the solid-torus model. By its own docstring it defines nothing about Whitehead curves.
The knot type of the standard patterns (ramified Whitehead links) is therefore NOT formalized and is not claimed here.
The S3 REPORT and SPEC are corrected in the same commit.

**Runtime.** This scope's objects come first, then the `actual_design_decomposition` objects and its exact runtime,
read-only. Builds, gates and prohibitions are as in S3.
