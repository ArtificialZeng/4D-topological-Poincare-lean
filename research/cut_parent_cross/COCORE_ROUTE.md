# Actual co-core coordinates after collar absorption

The proved `cutCrossHomeomorph` fixes the local physical crossing and sends
`cutLower ⟨b, halfCollarHomeomorph b ((z,w),t)⟩` to
`((1+3t) • z,w)` on the left, and its actual `signedSwap negative` on the
right. Here `z` has radius `1/4`; the new long radius is `1`.
No conjugation or reflection has been introduced in the actual half-collar
parameters. The only right-hand twist is the original signed plumbing map.

This proves a whole-space homeomorphism to the physical extended crossing.
Composition with `ClosedCrossBall.homeomorph (by norm_num) (by norm_num)`
will give an actual closed four-ball homeomorphism. It does not identify a
preferred framing or make the folding map a homeomorphism.

For a subsequent marked co-core calculation, an actual co-core point has
outside base `I*y`, with `-3 ≤ y ≤ 3`. Set `v=I*y-center b`, and let
`z=(portRadius/‖v‖) • v`. The half-collar inverse preserves its whole normal
coordinate `w`. A further lemma should prove that its collar time is `1`:
the shifted ray reaches the half-plane face `Re(base)=0` precisely at `v`.
One can prove this from `ray_mem_shiftedHalf_iff` plus the signed real-part
inequality, without an argument branch or a hypothetical ball coordinate.
Then the co-core copy has extended-cross coordinate `(4 • z,w)`, or its
actual signed swap, on the long boundary face. This time-one statement is
not currently asserted as a Lean theorem in this batch.

The generator's entire transverse tube meets the co-core in the existing
`GeneratorCocore.tubeCutDisk`; its normal phase and the `u`-dependent height
are already literal. Comparing this marking with a standard meridian and
normal gauge on the obtained four-ball remains a separate obligation.
In particular, an unmarked four-ball homeomorphism alone does not prove
Kirby zero framing or Casson-handle standardness.
