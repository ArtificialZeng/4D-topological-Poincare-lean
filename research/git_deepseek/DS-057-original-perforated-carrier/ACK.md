# DS-057 ACK

Task: `coord/dispatch/deepseek-original-perforated-carrier/` (integration `42f6f2b7`), exclusive source
`research/git_deepseek/DS-057-original-perforated-carrier/OriginalPerforatedCarrier.lean`, namespace
`DS057OriginalPerforatedCarrier`, primary theorem `original_perforated_carrier`.  Owner: the existing
DeepSeek task on `agent/deepseek`; no duplicate worker.

Obligation: the exact set-level coverage bridge for the currently constructed original finite stage —
the low-prefix trace identity, carrier disjointness from the closed radius-ρ holes, the perforated
carrier identity `A m ∪ ⋃ shell = A n \ ⋃ hole`, original-`D` disjointness and invariance, the shell as
the sphere-retaining chart image, and the coverage of every original `C`.  The same `R,S,L,order,m,χ,D,c,ρ`
are used; no radius, centre, chart, topology or deleted set is changed; no low-prefix/hole disjointness,
cover equality or shell overlap is assumed.

Reused: `DS053OrderedCellTrace.cell_inter_protectedCarrier_eq_lowerTrace`,
`DS054LowIndexCut.previousFaces_eq_of_iff`/`exists_original_low_index_cut`,
`LashofOrderedManifoldCells.manifoldCarrier_inter_cell`/`_last`/`_mono`/`previous_cells_subset_source`,
DS056, and the DS025/026 chart-sphere contract.  Not done: DS025–027 shell isotopy, regular/formal
representative adjoining, infinite globalization, cross-chart hole control, S2/Poincaré.
No full rebuild, new worker, reinstall, restart or push.
