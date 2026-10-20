# Build environment

The frozen environment prepends only this scope’s objects to the existing compiled dependency path. The official Lean 4.35.0 binary is recorded in environment.json and every receipt. Run build.py with one module name; it compiles only that owned source and records source, command, environment, log and object hashes. No dependency was rebuilt. Objects and caches are excluded from the commit host list.
