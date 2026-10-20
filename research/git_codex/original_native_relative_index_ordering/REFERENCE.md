# Exact unchanged reference reuse

Canonical stable435 differential-geometry Morse/Rearrangement/{DistinctValues,Swap}.lean compiled unchanged under official4.35 to the existing native_relative_critical_swap/dependency_objects DG subtree. Exact source paths/hashes/commands/logs in build/ReferenceDistinctValues-001.json and build/ReferenceSwap-001.json, both EXIT0/zero warning. No reference source edited or credited as new proof.

Only reference pure `Swap.invSet`, `invSet_ssubset_of_swap` and `isSelfIndexing_of_invSet_eq_empty` are consumed. Their exact declarations omit Boundaryless/IsManifold; old Boundaryless-only finite_critical/exists_adjacent_inversion/exists_selfIndexing_of_injOn are not called. Native finiteness uses actual original D.proper+finite. Actual adjacent inversion is proved from that native finite set. Actual complete native large swaps come exclusively from frozen CP6 844c25e7b10f6dae05752274013d02ad0ad21b30.
