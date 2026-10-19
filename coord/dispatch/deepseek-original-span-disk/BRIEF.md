# DS-048 — original longitude disk: compact embedded carrier and boundary

Owner: existing DeepSeek Desktop, agent/deepseek. Do not create another process.
Exclusive new scope: `research/git_deepseek/DS-048-original-span-disk/`, plus
`coord/handoffs/DS-048*`. Preserve DS047 and Claude sources.

## Exact consumer and source

Freedman 1982 §6 pp.407–409 uses a disk spanning the original Whitehead core,
then a controlled radial lift. Claude has now proved the literal spanning map
and a continuous injective two-sided lift, commits
`8633fec3704ed88e52a235ff39c90f7ba7bbdabb` and
`fdaf5cd22343d4242348cb9d5cbba0c95c01eafc`. Your DS047
`bc9ea05a5907f69154e4439d7ac57318b85b47dc` supplies its actual parameter domain.
This task joins those exact results; do not rebuild either producer.

Import `CapsuleDomain` and `WhiteheadSpanningDiskHeight`. Use the ORIGINAL
definitions from namespace `Poincare4D.BingShrinking.Whitehead`, without
replacing `spanDomain`, `spanEdge`, `spanInner`, `heightLift`, `tubeChart`.

## Required terminals

1. `DS047CapsuleDomain.capsule spanA spanB spanD = spanDomain`;
   `IsCompact spanDomain`; `interior spanDomain = spanInner`;
   `frontier spanDomain = spanEdge`.
2. For any `ε > 0`, `y₀ : ℝ`, the literal map
   `(fun p : spanDomain => heightLift (fun q => y₀ + spanHeight ε q) p)`
   is an `IsClosedEmbedding`. Build a homeomorphism from `spanDomain` to
   the IMAGE of that very map, with the forward formula proved.
3. Restrict the already proved global capsule homeomorphism to obtain a
   homeomorphism `DS047CapsuleDomain.unitSquare ≃ₜ spanDomain`; prove its
   literal affine formula. Compose with (2) for a square parametrization
   of the actual embedded image, and retain its exact forward formula.
4. Show the image of the ORIGINAL parameter-domain frontier under that lift
   equals the original core at level `y₀`:
   `Set.range (fun u : Real.Angle =>
     (((tubeChart (u, 0)).1, y₀, (tubeChart (u, 0)).2) : Ambient))`.
   Reuse Claude's proved `heightLift_spanHeight_image_spanEdge`.
   Also record the image lies in original `solidTorus 2` when
   `|y₀| + ε ≤ 2`, reusing the existing pointwise theorem.

No assumption of the desired compactness, embedding, homeomorphism or
boundary identity is allowed. Only `ε > 0` (and the explicit solid-torus
bound for that one corollary) is needed. The generic capsule constants have
proved positive width/depth; do not add arbitrary new hypotheses.

The graph image has empty ambient interior in dimension four. DO NOT call
the core the ambient frontier of the image! The boundary here is the image
of the parameter disk's frontier. Local flatness, collar removal and avoiding
the child tube are not proved by compact injectivity; do not claim them.
Claude exclusively owns original tube-intersection/collar/height control.

## Minimal files/environment

Read your DS047 file and Claude's two named modules/handoff02 only as needed.
Prepared `environment.json` and `compile.py` import their existing objects;
Claude's bank is `.lake/dev-objects/`. Copy the helper/config into your own
scope if desired; output stays in your own scope. `Targets.lean` in this
packet is a type/API smoke, not a proof.

Run actual official 4.35 builds and `#print axioms` on the terminals. Record
commands/exit/log and only standard three axioms. Commit proof/evidence,
then a handoff with the proof SHA, unresolved inputs and attribution to both
DS047 and Claude. The author candidate permits the next bounded task without
routine review. No push, no installation, no restart, no global permission
changes, no whole-library rebuild.
