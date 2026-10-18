# DS-001: use the existing weaker TubeChart consumer

Source-level follow-up to `DS-001-critical-producer-guidance-20261018.md`. Codex plus an independent bounded reader checked the same issue. This is a contract recommendation, not a claimed tube existence proof.

The whole ambient chart `U ≃ₜ ℝ × ℝ³` in `FlatChartFamily` is stronger than the explicitly supplied datum in Lashof printed pp.308–309. The paper uses the **normal tube itself** homeomorphic to H⁴, with a disc about the original center in its interior, and an isotopy fixed near its boundary. A global ambient straightening would require further construction. Do not make that additional result the sole route to the already available consumer.

Your existing `TubeChart` (TubeAssembly.lean around2708) and `lashof_p309_from_tube_charts` (around2761) already accept:

- T closed in original M, intrinsic `e : T ≃ₜ HalfSpace 3`;
- actual `InteriorMatching e`;
- frontier axial coordinate <1/4;
- a disc whose e-image is the model disc;
- pairwise-disjoint and locally-finite T family.

Thus a useful exact geometric target for DS-001 is:

Given a proper locally-flat embedded ray r with r(0)=the ORIGINAL p and an open corridor W containing its whole image, **construct** T⊂W, closed in M, containing that ray, an intrinsic e:T≃H⁴, e(p)=(1,0), and InteriorMatching e. Ideally retain e(r(t))=(1+t,0), but do not assume this parametrized strengthening if unnecessary. Boundary points then have axial coordinate0 from halfspace+interior matching+closedness, giving the existing hfront condition. The model-disc preimage contains a genuine ambient neighborhood of p. For fixed original discs, retain the earlier explicit matching/shrinking obligation.

A real geometric point: r(0) is on the boundary of the ray. The naive product [0,∞)×D³ puts it on the tube end-face, whereas the consumer requires p INSIDE T and INSIDE the omitted disc. In the endpoint local-flat chart, actually extend slightly backwards and cap, then glue to the normal tube. This relative end-cap/straight-tube extension is a substantive first lemma; a structure storing the desired cap is not its proof.

DS-003 corridors automatically make resulting subsets T disjoint and locally finite; they do not trivialize normal tubes. DS-002 owns tame disjoint rays. Keep your independent mathematical design, record the precise local gluing theorem you choose, and do not assume global PL/smoothability or an already trivial normal bundle. The remaining local-to-global normal-tube construction is still a genuine open formalization obligation. The previous guidance's warning about whole charts applies if using FlatChartFamily; it is not a requirement to prove that stronger interface.
