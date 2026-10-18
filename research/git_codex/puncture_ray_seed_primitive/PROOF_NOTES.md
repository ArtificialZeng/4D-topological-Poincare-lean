# Concrete geometry and its exact input boundary

The final input is only the original point `p:M`, `[TopologicalSpace M]`, `[T2Space M]`, and `[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]`. The final output lives in the literal original subtype `({p}ᶜ : Set M)`.

`exists_point_chart` constructs ψ from `chartAt`, an actual target ball, and `OpenPartialHomeomorph.univBall`. The whole Euclidean domain is a conclusion of the chart composition calculation; it is not a supplied global chart. ψ is an open embedding into M with ψ0=p, not a homeomorphism onto all M. The familiar chartAt proof is attributed in REUSE_ATTRIBUTION.json.

`escape(t,z)=splitFour.symm(2+exp t,z)`. It is a true open embedding. Restricted to the actual closed half-space `0≤t`, its range is exactly `x₀≥3`; this controls transverse escape as well as the ray direction. Thus that restriction is a closed embedding, hence proper. Its full image lies in the actual exterior `‖x‖≥1`.

Native sphere inversion is used only away from zero. The new elementary homeomorphisms are constructed from its real formula, continuity away from zero, norm equality, and involution. In particular `exteriorDiskHomeomorph` is an actual homeomorphism from the closed exterior to the nonzero closed unit ball. It is not a claimed global puncture homeomorphism.

The restriction of ψ to the genuine closed unit ball is a closed embedding because that DOMAIN is compact and M is T2. M itself is never assumed compact. `IsClosedEmbedding.restrictPreimage` restricts this embedding over the original puncture `{p}ᶜ`; injectivity and ψ0=p identify its domain exactly with the nonzero closed unit ball. This supplies the closed target map needed for properness. The closed-half proper map is its composition with the inversion homeomorphism and the concrete exponential escape restriction.

Openness is proved separately: punctured inversion is a genuine homeomorphism, the punctured Euclidean subtype is open, and ψ is open. The map is then codomain-restricted to the original puncture. There is no incorrect claim that a global open chart is proper or that the closed unit ball is open.

`exists_puncture_seed` discharges the helper ψ input by its actual chart construction. `exists_puncture_ray_seed` defines `ray(t)=F(1+t,0)` and proves continuity, the complete axis formula, center calibration, and nonempty chart image. The old DS HalfSpace is definitionally this same `0≤fst` subset of `ℝ×EuclideanSpace ℝ(Fin3)`. No duplicate DS structure was defined, and its moving source was not imported.

The result is one actual initial chart for the puncture end. Prescribed-ray straightening, simultaneous disjoint/locally finite tubes, a new convergence-to-p theorem, DS005 engulfing, full Lashof B/S2 and Poincare are not additional outputs.
