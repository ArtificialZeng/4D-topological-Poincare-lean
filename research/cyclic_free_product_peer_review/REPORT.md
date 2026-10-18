# Independent review of cyclic free products

Result: **PASS; no defect found.** `supported_avoidance` independently read the complete `CyclicFreeProduct.lean` proof source and did not edit it. Frozen SHA256: `9bee787ab9b8b307ead51c925b74013f82abd1b5bcbe1963370de743d0a7b5c0`.

The forward map is the actual coproduct universal lift of the homomorphisms `n ↦ (FreeGroup.of i)^n`. The reverse map is the actual free-group universal lift sending each letter to integer one in its corresponding cyclic factor. The first inverse uses coproduct extensionality and the fact that every multiplicative integer is a power of one; the second uses free-group extensionality. Both inverse laws are proved, rather than entered as presentation or freeness data. The generator formula checks the actual element `ofAdd 1`, not an unspecified generator or its inverse. All index universes remain arbitrary.

The fresh official Lean 4.35.0 check builds the entire source to a new peer object with empty diagnostics. All 10 public declarations pass axiom checks with only `propext`, `Classical.choice`, and `Quot.sound`. The 2,432 independently resolved source/configuration hashes are unchanged, all imports are resolved, and no forbidden proof tokens occur. Evidence and exact commands are in `verification.json` and `verify.py` in this directory.

This is an explicit algebraic isomorphism. Applying it to a topological fundamental group still requires a separately proved van Kampen decomposition and actual generator-map compatibility; neither is an assumption or consequence of this algebra source alone.
