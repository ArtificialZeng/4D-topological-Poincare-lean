# Build environment

The transferred official Lean 4.35.0 environment and build.py were used unchanged. Only the two owned modules and one Audit were compiled. Existing dependency objects were imported, without rebuilding them. Receipts bind source-before/source-after, command, log and object hashes. This historical driver does not hash the environment at build start; successful-receipts.json explicitly records its separate current frozen environment hash instead. Objects and caches are excluded from the host manifest.
