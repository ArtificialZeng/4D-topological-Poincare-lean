# Actual p2 model-window self-compression — AUTHOR FINAL

Two new complete sources pass official Lean4.35.0, fresh from empty joint objects with zero diagnostics. All44 compiled declarations (7 public,30 private including generated names,7 other internal/generated) are audited for the standard3 axioms and strict safety. This is author-level verification; nonauthor/opposite-engine acceptance of these2 new sources is not claimed.

## Exact physical result

`LashofTwoHandleModelWindow.W₀` is the open physical set 9/16<‖side‖<15/8 and ‖free‖<7/4 in the SAME `Space=EuclideanSpace ℝ (Fin2) × EuclideanSpace ℝ (Fin2)`. The source proves closureD₂⊆W₀≤collar, compact closureW₀, and closureW₀⊆collar. The task's original phrase that closureW₀ “contains collar” was corrected with root before implementation; the numerical bounds and actual consumer require the subset direction. All p2 source/collar/attaching/M₁/D₂ definitions retain the original root-reviewed module identity.

`LashofTwoHandleModelSelfCompression.exists_model_window_self_compression` takes ONLY arbitrary opens D,B with core⊆D and attaching⊆B. It constructs one GLOBAL Space homeomorphism d and proves ALL of:

- d''core=core;
- each original attaching vector is fixed pointwise;
- d''expanded=expanded;
- d''collar=collar;
- d sends the WHOLE closureM₁ into D;
- d sends the WHOLE closureW₀ into B.

Thus the induced full collar automorphism can be used to conjugate a preselected factorization chart. Expanded/collar are not merely mapped into themselves. No desired d, onto condition, factorization, family extension or deformation certificate is supplied as input.

## Construction and mathematical checks

Compactness of the physical closed box (side≤2,free≤2) supplies uniform positive margins for D around core and B around attaching. For D use φ=max(side−1,free−1). For B use φ=max(|side−1|,free−1). On the respective bad compact sets φ has a positive minimum; their finite minimum gives one ε>0, ε<1/16, producing actual radial boxes lying in the original arbitrary opens. Neither open is assumed radial or invariant.

For the side radius, the genuine real homeomorphism `axisCoordinate` sends [1/2,2] to [−1,1] and1 to0. Conjugate the existing actual SUPPORTED radial compression on ℝ (fixed outside radius1) by this coordinate. The resulting a:ℝ≃ℝ fixes every r≤1/2, r≥2, and r=1, sends every r≤15/8 below1+ε, and sends [9/16,15/8] above1−ε. Its increasing orientation is proved from its actual continuity/injectivity and two fixed ordered points0,2, not assumed.

The new genuine Plane lift is

`A(u) = [a(max(1/2,‖u‖))/max(1/2,‖u‖)] • u`.

The denominator is strictly positive at every vector, including0; on norm≤1/2 this map is literally identity. Joint algebra is not replaced by a polar chart omitting0. Its norm is proved to be a(‖u‖). Its inverse is the identical formula with a.symm: strict monotonicity places the outer image above1/2, the scalar inverse cancels exactly, and the inner ball remains pointwise fixed. Both directions are continuous by the explicit max formula. This handles all physical directions and the zero vector, with no square/circle substitution or fake external side parameter.

For the free Plane use the actual reference supported radial compression, fixed on closed unit disk and outside radius2, sending the entire closed radius7/4 disk into radius1+ε. Set d=A.prodCongr b. The side norm thresholds1/2,1,2 and the free thresholds1,2 give genuine iff statements. Global inverse/surjectivity then proves each complete image equality. At normside=1 the scalar is exactly1, and the free unit disk is fixed, so attaching is pointwise fixed in all four coordinates. The two closure-bound lemmas and the actual box margins give the two required compact-window inclusions.

Nonvacuity is actual: choose D=expanded and B=collar, with the already proved `core_subset_expanded` and `attaching_subset_collar`. The original attaching set is nonempty. W₀ also contains the original attaching set because attaching⊆D₂⊆closureD₂⊆W₀. No output homeomorphism is presupposed by these input witnesses.

The published source is Lashof Aarhus1970 pp313–317 (attaching-neighborhood/model reduction). The accepted p1 implementation provided the scalar asymmetric coordinate, compact-margin proof pattern and supported compression formula; the explicit real/Plane lifting and full inverse are proved in this new source. No old PRIVATE declaration is referenced and no p1 model module is imported. The exact numeric windows are this implementation's concrete protected model.

## Actual gate and dependencies

Window source61lines SHA `755b2a2b6f4823bde18bfeb904cbb99f9993c32a1ab9cda48ece78628e892132`.

Self-compression source338lines SHA `69d908b1cbb400f452886b83999e913605a00283844c437129188d36c273936f`.

Joint fresh2/all44: Window17 + Self27 declarations. Both outputs live in this directory's evidence/objects; Window is also freshly compiled from its actual own source directory, not loaded from its development object. The actual loader has6386 modules:2 fresh and6384 old. All old selected main-object hashes match precise readonly frozen banks (6383 from stages-peer prior bank and1 reference RadialCompression from compression-peer prior bank), and are fixed before/after. Geometry2 and actual p2 regions are selected from root's independent peer prefixes. Root prerequisite freezes, direct source/object identities and control hashes are checked. Single flat Contract is enforced; old p1 sample/model/normalized extension modules are absent. The old library is reused, not rebuilt, re-accepted, or newly given a full companion-tree audit by this gate.

A development import preflight encountered the historical partial DifferentialGeometry namespace; its cause is preserved, and moving the already accepted readonly full namespace union earlier fixed it. The initial full-main attempt had3 threshold rewrite elaboration errors (rewriting both sides of an iff); its exact source/log are preserved under development/attempt-02. Typed simp corrected these without changing the mathematics. Both final sources are frozen and the official joint gate had no failure.

## Scope

This is the actual spatial producer for p2 fixed-factorization finite parameter assembly, including the previously necessary full collar invariance. It does not itself construct the fixed-chart family extension or arbitrary-germ p2 assembly, and does not claim full B/S2/Poincare, a smooth diffeomorphism, or a compactly supported total product isotopy. No Git, old/canonical/reference/cache, shared mathematical source or prior frozen artifact was modified.
