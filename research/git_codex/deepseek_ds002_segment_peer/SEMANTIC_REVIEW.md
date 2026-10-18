# Independent source review

PASS, no source repair requested. The reviewer authored neither the 362-line
DeepSeek draft nor its Codex repair. This is internal Codex nonauthor evidence,
not a reciprocal Claude review or root/integration acceptance.

The complete actual source and original draft were read. Independently extracting
every declaration header through `:=` gives the SAME eleven headers and SAME
four imports. Recomputing the unified diff exactly reproduces the frozen patch:
three finite-vector range simplifications become native Matrix.range_cons /
range_empty / singleton-union identities; one ring after field_simp is removed;
one unused membership simp argument is removed. Every mathematical quantifier,
premise, and output is byte-identical. The exact original snapshot and its
current read-only source both retain SHA74828db2…eaa26; repaired source is
2177a892…afde2a. Attribution remains DeepSeek proof draft plus root/Codex proof
plan and native Lean repair, not an independently discovered DeepSeek solution.

## Actual production

* Lines35–60 prove finite-point affine-span direction bounds: three points give
  at most2, two give at most1, four give at most3. The current producer uses the
  stronger combined FOUR-point exclusion. Although the root plan also allowed
  two separate planes, this combined span is still proper in actual E4 and
  excludes both required three-point spans. It is a valid strategy difference.
* Lines67–102 prove empty interior from finrank<4 by taking a small positive
  multiple of any vector inside a hypothetical interior ball, then scaling back
  inside the direction submodule. The denominator uses a genuinely nonzero
  vector and positive norm; the resulting top-direction contradiction uses
  the actual finrank4 EuclideanSpace ℝ(Fin4), not an assumed properness field.
* Lines108–145 actually remove finitely many closed interior-empty sets from
  nonempty open U by induction. The remaining open set is nonempty from the
  prior witness; it cannot lie in the next closed set's empty interior. This
  is finite avoidance, not a hidden countable/Baire or vertex-selection input.
* Lines152–178 add an extra Unit-indexed affine line to the finite forbidden
  four-point spans. Finite-dimensional spans are closed, and their verified
  direction bounds give empty interior. The actual a∈U makes U nonempty. Thus
  even Empty obstacle index still produces z outside line(a,b).
* Lines192–261 prove whole-segment collision impossibility. A collision q is
  outside the corresponding endpoint by the ORIGINAL whole-segment avoidance
  premise. Since q lies on the new leg and in the old segment's endpoint span,
  collinearity and q≠endpoint force z into an excluded three-point affine span.
  The right leg is proved separately with b. The old segment can be degenerate,
  and its endpoints need not lie in U; no extra premise is introduced.
* Lines280–360 use original open convex U, distinct original a,b∈U, and a finite
  family u/v whose WHOLE segments avoid those endpoints. An actual z∈U is
  chosen as above. Convexity proves BOTH WHOLE new legs lie in original U.
  Both legs avoid EVERY point of EVERY old closed segment. If q≠z lay on both
  new legs, line(q,z) would contain a and b, contradicting z off line(a,b).
  Conversely z belongs to both legs, giving EXACT intersection {z}. The
  noncollinearity field also forces z distinct from both endpoints. None of
  these desired outputs is an input certificate.

## Nonvacuous consumers and limits

The independently rerun calibration really invokes the new theorem with one
nondegenerate old segment from2e0+e1 to2e0−e1, a=0,b=e0,U=ball0 4. Its whole
old segment has first coordinate2, so both original endpoints avoid it; the
native proof checks nondegeneracy and the returned whole-leg/whole-obstacle /
exact-intersection/noncollinearity conclusions. A second invocation uses Empty
index and still returns noncollinearity. All six named calibration constants
also receive strict standard-three-axiom and safety queries.

This closes the bounded finite WHOLE-segment vertex producer, an actual
strengthening over finite-point obstacle avoidance. It does NOT yet construct
a parameterized injective Path, locally-flat corner charts, a proper/locally
finite/disjoint global ray family, chart changes keeping previous pieces
affine, normal/product tubes, or S2/Poincare. The source comment referring to
NEXT_TARGET.md is inherited draft prose, not a theorem or imported premise.
