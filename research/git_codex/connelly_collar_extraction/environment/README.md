# Official build environment

Official Lean 4.35.0 is recorded in environment.json and all receipts. Only the two owned mathematical sources and Audit were compiled, using existing DG MappingCylinder and Mathlib objects. build.py binds each source before/after, command, environment, log and object by SHA256. No dependency or full-library build was run. Objects and caches are excluded from host-files.txt.
