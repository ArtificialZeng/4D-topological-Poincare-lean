# LEAD-CX-ROW8-COLLAR — local target

Status: target design, 2026-11-13. Claude leads; all writes stay in this scope.

The supplied configuration is a topological root chart after geometric rounding.
For a space X, a specified closed root parametrization mark, and a specified
positive frontier P, `RoundedRootChart Q X P mark` supplies an open partial
homeomorphism from the standard compact product handle to X. Its source contains
the entire closed outer torus, its values there equal mark, and on its source
the preimage of P is exactly the normal-disk boundary. These are explicit chart
and face-coordinate data. There is no collar, cut, lift, admissibility witness,
or assertion of the target in the input. No smooth rounding theorem is claimed.

For the SAME supplied revision-3 `SourcePlacement S`, `SourceRootChart S`
supplies that chart in S.defining.K and a continuous closed root parametrization
whose composite with S.intoTower is rootMark Q 5. The finite tree Q and the
source's infinite tree S.tree need not agree.

Prove: for every such configuration there exist cut and an R3 AdmissibleCollar
C at cut, together with an R3 CollarLift C S. First use compactness of the
standard handle and openness of the chart source to find a uniform closed
radial shell inside the chart. Choose positive closedCut < cut < outerRadius.
Restrict the chart to that closed shell and compose with S.intoTower. Its
boundary-contact condition follows from S.boundary_meet. The normal-boundary
coordinate equation puts the open-normal restriction in S.defining.Retained.
Prove both embedding statements and pointwise closed/restriction/root equations,
and expose closed/open same-source containment as separately named consequences.
The existing R3 projection supplies its frame equation after the independent
raw comparison and prescribed-frame agreement are supplied.

An honest input instance is the identity chart on FullHandle Q, with positive
frontier equal to the normal face and mark = standardMark. It has no supplied
collar witness and is independent of SourcePlacement existence. This verifies
the local chart structure is inhabited; it does NOT instantiate the full
geometric source configuration.

Order: freeze LocalCollarTarget; compile StandardRootChart; compile uniform-shell
lemma; compile local producer/consumer equations; run throwing exact-type,
all-owned safety/std3 and explicit unknown-constant closure audit. Probe before
each official compile. Keep all failures and update HANDOFF after each item.

Full rows 5–7, existence of SourcePlacement, existence of these root charts in
the controlled source, raw comparison, prescribed-frame agreement, row-10
normalization and poincare_4d_topological remain open.
