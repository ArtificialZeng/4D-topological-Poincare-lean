# Official build environment

The source imports only existing Mathlib topology modules. The official Lean 4.35.0 binary and compiled dependency search path are inherited from the named actual full physical frontier atlas environment, with this scope objects prepended. build.py compiles one owned module and records source-before/source-after, command, environment, log and object SHA256 bindings. No dependency or full library was rebuilt. Object files and caches are excluded from the exact host manifest.
