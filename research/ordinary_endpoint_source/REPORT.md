# Actual ordinary endpoint source

`OrdinaryEndpointSource.lean` constructs actual centered source coordinates inside any prescribed open neighborhood, and a genuinely globally smooth compactly supported Euclidean parametrization agreeing with the original immersion on the entire restricted chart. Its derivative is proved injective. The prescribed-chart variant retains the forward and inverse maps exactly, allowing a previously constructed curve marking to survive the restriction.

Official Lean 4.35 fresh whole-source compilation: exit 0, empty diagnostics. Five public declarations, three selected terminal axiom queries, only `propext`, `Classical.choice`, and `Quot.sound`. Source SHA256 `d121401e41aea6c03d88c10063c82f99715896b4016deb28462cedcd6276e497`. Evidence: `evidence/verification.json` and `source-freeze.json`.

No desired endpoint chart or global parametrization is assumed. The local coordinate map is extended using a genuine smooth bump; differentiability of the inverse coordinate chart is used only on its actual target. Boundary real-axis normalization and transversality transfer are separate consumers under development.
