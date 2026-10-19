# Source-faithful construction

`splitFour` is the actual first-coordinate splitting of the same canonical Euclidean4. `escape(t,z)=splitFour.symm(2+exp(t),z)` is an open embedding: real exponential is a homeomorphism to the positive half-line, translation is a homeomorphism, and products preserve open embeddings. Its first coordinate is greater than two, so its Euclidean norm is greater than one.

The restriction to the exact closed half-space `0≤t` has **range exactly** `{x | 3≤x 0}`. The reverse inclusion uses the actual exponential image of `[0,∞)`. This is a closed embedding, including all transverse directions, hence proper. Its codomain restriction to the closed Euclidean exterior remains a closed embedding. Properness is a conclusion, not a seed input.

For any actual canonical chart disk, `TailInversion.tailEquiv` identifies the punctured chart disk with the closed Euclidean exterior. Its inverse followed by the closed tail inclusion into the puncture composes with the previous proper map. This proves closed-half properness in the **original puncture topology**. The original manifold itself need not be compact.

The full chart is an embedding by this composition. Its image lies in the original disk interior because the inverted norm is strictly less than one. Relative openness inside the closed tail is lifted to an ambient open set W; intersecting W with the actual open disk-interior image gives exactly the chart range. Thus the proof does not incorrectly regard the closed tail inclusion as open.

Finally `exists_chartDisk_centered p` constructs the disk from the original manifold atlas at the specified point. Substitution of its true center identifies the result with the original subtype `{p}ᶜ`, rather than a replacement puncture. `exists_puncture_ray_seed` defines `ray(t)=F(1+t,0)` and proves its continuity, full axis equation, center equation, and a nonempty image calibration.

No fixed arbitrary proper ray, local flatness of such a ray, simultaneous family of tubes, or DS005 engulfing is proved here. No global Euclidean puncture chart, homotopy-sphere premise, compactness of M, or desired chart/properness is an input. The direct DS structure adapter is intentionally deferred until its exact frozen dependency environment is independently available.
