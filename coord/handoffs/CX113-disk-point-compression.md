# CX113 actual disk-to-point comparison

Codex proof commit `53e97bb5d06020f367e6f32c89dbb5c7588806ac`;
distinct internal nonauthor review `8e1bee7aaa298acb01e8229f78188b91b91b3fa3`.
Source `research/git_codex/disk_point_compression/DiskPointCompression.lean`,
SHA256 `57adc8dce3122366bbdea048b7d445663d485a3e2281c09eacbd021ce9f1983b`.

Actually produce a regular family near the whole closed unit disk from an
original point-neighborhood regular family, preserving its common zero germ.
Given original F, H, parameter map r and their point agreement, actually
produce ONE disk neighborhood and a total regular homotopy from the same F
to the compressed H along the SAME r. Both whole-neighborhood endpoints and
the same G/H common germ for ALL H parameters are proved. The construction
uses positive radial homeomorphisms and a joint inverse, not a zero-factor
collapse or merely slice regularity. Source: Lashof printed pp.298–300.

Author and independent reviewer: official Lean4.35.0, empty-fresh1, all19
owned public/private/generated declarations, zero diagnostics, only the
standard three axioms, strict safety. Real nonconstant-homotopy and point-only
extension examples passed. Peer selected6383 exact inherited source/main
pairs and pinned12833 controls; historical dependencies were not rebuilt.

Author FINAL70806aaac7811c899b97c89d4613861c76af54f426630839354221339f928b5c;
peer FINAL440c4379fe0bae149e4df44efeb7ffb04bb180aba14664798041fdaf4746548a.
No opposite-engineer or integration acceptance is claimed by these commits.
Formal disk restriction, mapping-space equivalences, whole-H2 relative
comparison, S2 and the original Poincare theorem remain open. CX114 is the
disjoint next formal-representative construction, not a claim that these
remaining obligations are already discharged.
