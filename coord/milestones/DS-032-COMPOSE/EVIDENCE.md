# DS-032 build evidence (actual exit 0)

Command (official Lean 4.35; LEAN_PATH = /tmp/ds32 + the Codex kan_homotopy_join objects + the
recorded manifold_equivalence environment):

```
lean --root=. -DautoImplicit=false HomotopyEquivalenceCompose.lean -o HomotopyEquivalenceCompose.olean
```

Result: **exit 0**, olean 128872 bytes.

Terminal axiom queries (`Axioms32.lean`, exit 0):

```
'DS032.exists_composite'    depends on axioms: [propext, Classical.choice, Quot.sound]
'DS032.nonempty_composite'  depends on axioms: [propext, Classical.choice, Quot.sound]
```

Source SHA256:
0e51d36f6e4cd94807cb241a24b4f19a1dd515d0a5846403ebd91a3180a5c8a5  research/git_deepseek/DS-032-homotopy-equivalence-compose/HomotopyEquivalenceCompose.lean
