# Erratum to review `3bebe8621`: MISSING-2

The correction is from integration `df20b1e1b` (CL-ACTUAL-C3-PAIRED-CAP-LEDGER).

REPORT MISSING-2 said that `SignedPair S q` "says nothing about `S(caps) ∩ truncC3Map(Y)`". That is WRONG as stated.

`SignedPair S q` includes:
- `S (capReflect q) = S q`;
- opposite local signs for EVERY opposing derivative matrix `B`.

So, via the existing `capIncidenceHomeomorph`, it already gives a reflected pairing of the lower-cap and upper-cap incidences with ANY map `f`, including the literal `truncC3Map`.

What remains true: this pairing gives no finiteness, no native transversality and no genericity of the cap incidences. MISSING-1 (truncation wording) and MISSING-3 (footprint not exported) are unchanged.
