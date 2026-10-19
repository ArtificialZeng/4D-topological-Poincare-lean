# Independent semantic review — actual p2 model self-compression

Reviewer is NOT author of either target source. Full targets read: Window61 lines
and SelfCompression338 lines, including all private definitions and proofs. Also
read the literal TwoHandleGeometry, TwoHandleCollarRegions definitions and entire
reference RadialCompression proof/contract. Internal Codex nonauthor review does
not claim Claude/opposite-engineer acceptance or full p2 completion.

No semantic blocker found.

1. Physical identities are literal. Space is Plane×Plane, each Plane the actual
   EuclideanSpace ℝ (Fin2). Core is both norms≤1; expanded both norms<2; collar
   adds side norm>1/2; attaching is side norm=1 and entire free closed unit disk.
   M₁ is the original side<3/2/free<5/4, D₂ the original 5/8<side<7/4,
   free<3/2. No square-circle replacement, side-as-external-parameter, or target
   defined by an intended homeomorphism occurs.

2. W₀ is 9/16<side<15/8 and free<7/4. Closure bounds follow by closure_minimal
   against actual closed coordinate inequalities. They prove compact closureW₀,
   closureD₂⊆W₀ and closureW₀⊆collar, with strict numerical margins. They do NOT
   assert W₀ contains the entire collar. All closure endpoints are included in
   the later compression estimates, rather than silently working on open windows.

3. positive_margin uses the compact physical box side≤2, free≤2 minus the given
   original open O. If the bad set is nonempty, the continuous φ has a minimum
   there; hzero implies that minimum is strictly positive. ε=min(minimum/2,1/32)
   excludes every bad point with φ≤ε. Empty bad set is separately proved with
   ε=1/32. Thus arbitrary D and B are not assumed radial or invariant, and no
   desired compression/output is encoded in their hypotheses.

4. For D the function is max(side−1,free−1); φ≤0 is exactly the original core.
   For B it is max(|side−1|,free−1); φ≤0 is exactly the original attaching pair.
   Minimum of the two positive margins gives common ε<1/16. The resulting closed
   thick core box and closed thin attaching shell are actually contained in D/B.
   The proof also checks these points remain in the compact norm≤2 box.

5. axisCoordinate is the genuine increasing real PL homeomorphism, lower slope2,
   upper slope1, centered at radius1. Its explicit inverse and continuity match
   at their seams. It sends [1/2,2] to [−1,1], radius1 to0, and the complete
   protected window [9/16,15/8] to [−7/8,7/8]. The actual reference compression
   with δ=ε/2, targetε, R=7/8, S=1 has all required strict inequalities. Its
   conjugate p fixes all radii≤1/2 and≥2, and radius1. Continuity+injectivity
   yields monotone OR antitone; the two ordered fixed points0,2 genuinely rule
   out antitone. Upper estimate for every s≤15/8 follows from strict monotonicity
   and the bound at15/8, including s outside the compact window.

6. The Plane lift is a(max(1/2,‖u‖))/max(1/2,‖u‖) • u. The denominator is positive
   everywhere. On the whole closed half-unit disk the scalar is exactly1, so
   zero is included, not deleted by a polar-coordinate chart. Direct continuity
   and the norm identity ‖A(u)‖=a(‖u‖) hold globally. For an outer radius>1/2,
   strict monotonicity gives its image radius>1/2, allowing the explicit inverse
   formula with a.symm. Both compositions are proved, including the inner case;
   positivity/nonzero denominators used by field_simp are supplied. This is an
   actual Plane≃ₜPlane, not an injective map with inverse as an assumption.

7. The free-plane reference compression fixes the whole unit disk and all
   radius≥2 points and sends the complete radius7/4 disk into radius1+ε. Its
   thresholds satisfy1<1+ε<7/4<2. Free radius≤1 iff and radius<2 iff both use
   actual injectivity plus pointwise fixation, including reverse directions.
   They do not assume this compression is radial for the image equalities.

8. d=A.prodCongr b is a whole Space homeomorphism. The side threshold iffs at
   1/2,1,2 and free iffs at1,2 prove membership equivalence for core, expanded
   and collar. Global surjectivity then gives all THREE complete image equalities,
   not merely forward MapsTo. On attaching, a1=1 makes the side scalar exactly1
   and free b is fixed, so the WHOLE physical vector is unchanged pointwise.

9. closureM₁ side≤3/2/free≤5/4 feeds the D thick-core box using side upper bound
   and free closed-radius7/4 compression. closureW₀ feeds the B thin shell using
   BOTH side bounds and its whole free≤7/4 disk. D/B are exactly the two original
   arbitrary opens; no later shrink/reselection substitutes a different target.

10. Genuine nonempty input is D=expanded, B=collar via the old actual core and
    attaching containments; attaching itself is nonempty. W₀ contains attaching
    via attaching⊆D₂⊆closureD₂⊆W₀. This does not supply a family extension,
    isotopy, smooth diffeomorphism, full B, S2, or the original Poincare theorem.

Dependency boundary: direct original geometry/regions objects come from their
frozen independent peer prefixes. The single original FLAT LashofHandleContract
identity is retained. Old p1 private compression declarations are not imported;
the two old p1 sources are adaptation references only. Reference/native caches
are exact read-only reuse and will be hash-locked, not rebuilt or re-accepted.
Any already provisional status in the old prerequisite chain remains provisional.
The fresh kernel audit must independently reconstruct both targets and census all
actual owner declarations, including private/generated declarations.
