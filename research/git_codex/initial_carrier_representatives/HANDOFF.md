# CX-INITIAL-CARRIER-REPRESENTATIVES

Author Codex /root/actual_boundary_rlp. Status AUTHOR_VERIFIED.
Proof commit: 6a209cde3a62ab6e051e617008a8117585a324b8.

Import InitialCarrierRepresentatives from this scope's objects.
Namespace LashofInitialCarrierRepresentatives.
Terminal: exists_initial_carrier_neighborhood hDK fOld φ hOld h₀ h₁.

## Original data, produced neighborhood, exact output

Inputs are the actual original regular representative fOld with parameter
Parameter ⦋0⦌ at D; original formal representative φ at K with D⊆K; original
formal representative hOld with the whole unitInterval parameter at D; and
the original two endpoint germ equalities (at 0 the actual differential of
fOld, at 1 the restriction of φ).

The theorem produces V:Opens M with D⊆V and V≤fOld.domain, V≤φ.domain,
V≤hOld.domain. For EVERY A0 with D⊆A0⊆V, it supplies endpoint equations for
the SAME three physical representatives relabelled to A0. It also proves
exact restrictions back to the old regular germ, old φ restriction and the
entire old interval germ. The definitions regularOnCarrier/formalOnCarrier
change only the carrier/contains proof. Domains, regular family, base map,
bundle map, source and section_mem_source remain literally unchanged.

Proof: use the original quotient germ_eq_iff on h₀ and h₁ to obtain actual
W0/W1 and their original open agreement sources S0/S1. Take V=W0∩W1. Their
whole-section membership and value/source agreement are reused, with A0⊆Wj
as the only changed containment field. Thus a common zero-section source is
proved, not an extra input. Three restriction equalities are kernel-checked
rfl after proof irrelevance. No realization or compatibility premise is added.

If A0⊆K, formalOnCarrier φ is definitionally the existing
restrictRepresentative of φ (only containment proofs differ). This is the
form needed by finite comparison with the original φ on the final carrier.

## Selection consumer

First produce this V_M. Then choose canonical initial L cells with
c''(⋃t∈L.faces,cell R t)⊆V_M. Since D⊆V_M, the actual
A0=D∪c''(⋃t∈L.faces,cell R t) lies in V_M, so instantiate the universal output.
The theorem does NOT assume the initial L-cell image lies in D.

This is the source-level step used in Lashof Aarhus1970 printed pp.304–306:
initial cells are chosen in the neighborhood on which the existing actual
family and its comparison are defined. The actual selected-cell geometry and
finite comparison iteration are owned elsewhere and are not duplicated here.

Separate boundaries remain: construct legitimate global Euclidean closed/open
selection inputs from the original chart; handle remaining top-index cells;
and extract representatives for higher finite parameter complexes as needed.
This point/interval theorem does not assert one uniform neighborhood for all
simplices of an arbitrary infinite SSet. It does not prove S2, smoothing, DET,
or the original Poincare theorem.

## Verification

Official Lean 4.35.0 Darwin aarch64, first build exit0, zero errors/warnings.
All five queries use only propext/Classical.choice/Quot.sound. Exact source
hash and command/log/snapshot are in verification.json and build/-001 files.
Only new source compiled; inherited producers were not rebuilt. All prior
scopes remain unmodified. No public push. This is author acceptance.
