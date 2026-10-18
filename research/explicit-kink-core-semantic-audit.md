# Independent semantic review of the explicit kink core

Verdict: pass for the precise stated sphere and topological-disk scopes.

Frozen files reviewed:

- `ExplicitKinkCore.lean`: SHA256
  `58693236c3a4cf4dd0daf290e70865dd8b7b299e37bfd9bd32c80e53cc2add0e`.
- `ExplicitKinkDifferential.lean`: SHA256
  `afb2815014fdf1b6cf0246830a5a0fb884a619d405824951b5d17e43cab4f2ee`.

The actual polynomial is `(x,y,z) -> (x,y,xz,s yz)`. On the actual unit
two-sphere, equality of its values forces equality of the first two source
coordinates. If the remaining source coordinates differ, nonzero `s` forces
both first coordinates to vanish. The sphere equation then gives exactly the
two poles. Thus the unique nontrivial fiber and absence of extra collisions
are proved for the actual map, rather than assumed as immersion data.

The selected source disk is an actual embedded closed disk containing both
poles in its interior. Composing its actual closed embedding with the sphere
map yields a continuous actual disk map. Injectivity of the source embedding
transports the exact double-fiber formula. Both double-point preimages are
strictly interior, so its actual boundary is injective.

The selected disk embedding is only continuous. Neither module claims that
this chosen disk parametrization is smooth, or that its parameterized disk
map is a smooth immersion. Smoothness and `IsImmersionAt` are asserted for
the separately specified global map from the standard smooth two-sphere.

The ambient derivative formula is computed from the polynomial's actual
Fréchet derivative. Its kernel on the actual sphere tangent plane is zero:
the first two output coordinates force the first two vector coordinates to
vanish; the remaining derivative coordinates and the tangent equation then
force the third coordinate to vanish because the sphere basepoint is nonzero.
The actual inclusion derivative has the proved orthogonal-plane range and
is injective. The chain rule therefore gives injectivity of the actual
manifold tangent derivative, and the reference immersion criterion applies
with the smooth sphere's two-dimensional model and four-dimensional target.

At the poles, tangent vectors with prescribed first two coordinates are
lifted through the actual sphere inclusion derivatives. The explicit solved
four-coordinate equations prove surjectivity of the difference of the two
actual manifold tangent maps. This is the stated transversality at the unique
double point. It does not assign an oriented intersection sign or establish
a framed four-dimensional kinky-handle neighborhood.

Both frozen source files passed an independent direct Lean 4.35.0-rc3 check
with exit code zero and empty diagnostic logs. No source was modified during
this review. Evidence and recorded hashes are in
`research/explicit_kink_core_semantic/`.
