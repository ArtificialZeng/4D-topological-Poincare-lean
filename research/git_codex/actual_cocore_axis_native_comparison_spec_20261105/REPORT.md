# Actual cocore axis and chosen endpoint comparison — source report, 2026-11-05

Status: source analysis and raw DESIGN only. No Lean/compiler, network, other model, proof, environment, or foreign file mutation was performed. After the root refinement, only read-only Git rev-parse/log/show was used for requested source provenance. The full theorem remains unproved. S8, S13, S14 and S15 are consumed as completed context, not reassigned. CURRENT.md was read; its lagging status was not used to override current source.

The exact first successor is the complete initial cocore axis vector law below. The special radial suspension needed after it already exists in a source-bound October supplier. The remaining issue for the **actual retained S/a** can be resolved by an explicit zero-fibre finish-flow Homotopy using its existing dynamics; it needs neither a new special field nor new parameterized dynamics.

## Actual initial map and its radius

Put d=interiorCut A p, q=A.qI p and let b be any ClosedCell 3. Take the selected original index-two cell parameter (0,b), using selectedCellParameters/handleIndexHomeomorph for the canonical index equality cast. Write b' for the resulting positive vector in E(5-k).

1. CommonCut.parameters at artificial time zero has negative coordinate zero, positive d.s*b', and artificial time zero. modelHandleMap therefore gives negative zero and positive (d.R*d.s)*b'. Thus the source positive radius on the unit sphere is **C.r₀=d.R*d.s**, not the old native handle radius or the rounding radius.
2. ActualCutModelPair.actualConfig has C.r₀=d.R*d.s, C.h=d.e*d.s/2 and C.r₁=q.r. BoundedModelAdjunction.boundedModelEndPair_cell uses the actualRectangularCapHomeomorph on the cap. The compact lower extension changes the lower piece; it does not replace this actual cap formula.
3. ActualConeCapComparison chooses j=gaugeHomeomorph C.r₀ C.h q.r ... 1. The defining forward map is dilate(alpha,w). At time zero in the positive cone and for b≠0, energy(w)=C.r₀²*‖b'‖² and gauge(w)=‖b'‖, so alpha=q.r/C.r₀. Its exact vector is q.r*b'. At b=0, forward_zero gives zero. This explicit j proves direction preservation; the S8 energy identity alone would not.
4. FilledCapCoordinates normalizes the negative coordinate by the positive cap radius. Zero stays zero through both normalization and reconstruction. No assertion that general raw negative vectors are fixed is needed or valid.
5. boundedModelInitial_apply applies coneRound. At negative zero, **smoothCap q.ε q.r q.δ 0=q.r²**, by smoothCap_lower, q.ε_pos, q.δ_pos and q.δ_lt. modelSharpUnionBound at zero is q.r². The square-root quotient is exactly one, so coneRound is identity on this axis, including its artificial zero coordinate.
6. controlledInteriorFaceHomeomorph is the real physical and zero-face restriction of that same actualCutHomeomorph. The controlled literal-pair value law and controlledAllStrataPastingHomeomorph_on_region place it in the original chart; nativeInteriorSource_original_cell and whole_original_interior_cell_subset_nativeRegion justify the region case. A.sameI identifies that chart with the SAME original F.interior.D p.val.

Consequently, for the actual initial global point w,

    w = χ_original(recombine hk 0 (q.r • b')),
    χ_original.symm w = recombine hk 0 (q.r • b'),
    g w = c + (A.b/8)*‖b‖².

In particular the unit cocore sphere has radius q.r=√(A.b)/2 and original energy **c+A.b/8**. This is a positive ray and full same-vector angular law, with no source reflection. The whole closed disk statement includes its centre.

The quantitative comparisons follow from actual data: Ratios gives ε=b/4, r²=b/4, δ=b/20; q.big gives R₀²≥2(r²+2ε+δ)=8b/5. Hence

    0 < r < √(2ε) < R₀ < R₁ < R₂ < handleRadius(originalD).

The last inequality is A.boundI; chart availability follows from q.R₂_le and the closed-ball source law. Thus no guessed native radius is needed.

## Raw 1: exact physical initial axis law

The following is an uncompiled Lean-typed target DESIGN. It is not a theorem or an axiom. The names/opens are those of UpperLevelNormalProductTarget; source-bound imports should be frozen by the root before an author starts.

```lean
-- DESIGN ONLY: uncompiled Prop, not a proof or an axiom.
-- Suggested imports: UpperLevelNormalProductTarget, ActualControlledCellInitialTrace.
-- Use the namespace opens and local capped instances of UpperLevelNormalProductTarget.
def actualInitialCocoreAxisTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ)
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2) (b : ClosedCell 3),
    let x := selectedCellParameters F p h₂ ((⟨0,by simp⟩:ClosedCell 2),b)
    let y := recombine (F.interior.hk p.val) 0
      ((A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val))))
    let w := (controlledAllStrataPastingHomeomorph A
      (A.cut.unionHomeomorph hg
        (selectedPoint A.cut p h₂ ((⟨0,by simp⟩:ClosedCell 2),b)))).val
    w=(F.interior.D p.val).χ y ∧
      (F.interior.D p.val).χ.symm w=y ∧
      negPart (F.interior.hk p.val) ((F.interior.D p.val).χ.symm w)=0 ∧
      posPart (F.interior.hk p.val) ((F.interior.D p.val).χ.symm w)=
        (A.qI p).r • (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) ∧
      morseNorm 5 y=(A.qI p).r*‖b.val‖ ∧
      g w=c+(A.b/8)*‖b.val‖^2

```

Leaf DAG: original parameters → modelHandleMap at negative zero → exact chosen gauge endpoint vector (zero/nonzero split) → filled-cap reconstruction → bounded cap/initial formula → coneRound axis identity → controlled physical face/literal pair/global region formula → original chart inverse and normal form. This is a coordinate computation, not a repeat of S8's face-detection result.

## The actual endpoint obstruction and an existing supplier

GeneralComparisonSuspension retains normalized.V, χ, ρ and a compact smooth Z. point_formula and level_rate_zero constrain the rate of H and the physical ends. They impose no cocore tangency, no negative-zero or angular invariance, and no positive-belt stationarity. S8 proves the final actual cocore image is at g=c+b/4. It therefore cannot fix the above initial sphere at g=c+b/8 when b>0.

Nor does H(trajectory)=0 imply that the trajectory stays in an above-critical regular band for the original g. The normalized H contains the moving correction. No RegularBand covering the original critical c can be inferred, and a mere topological a cannot be differentiated.

However, integration/research/git_claude/actual_free_face_level_isotopy/source/RadialSuspension.lean already contains:

- radial_suspension_endpoint at line 778: for the SAME fixed D/q/b/H and a supplied prior normalized field V₀, constructs a special S, preserving cutoff support in an arbitrary suitable open O, with a full radial free-face endpoint formula.
- normalizedFamily_chart_formula at line 890: identifies actual normalizedFamily A with the literal model family on the original formula ball, for every time.
- radial_trajectory at line 520, the relative field patch and retained-field construction used by the supplier.

At its negative parameter x=0, the initial cap radius is q.r and the endpoint radius is √(2q.ε)=√(b/2). It gives exactly χ_original(recombine hk 0 (√(2ε) • z)). The special axis trajectory has squared radius (1-s)r²+2sε=b(1+s)/4; hence its original g ranges in [c+b/8,c+b/4]. This bound is for that constructed special S, not an invariant of arbitrary S.

The source SHA exactly matches the old successful RadialSuspension-002 receipt (exit 0). HANDOFF.md records proof commit 1f5fa0037 and GateFLI-001; no fresh compilation or independent audit was run here. The old fullTubeCorrectionTarget chooses S and B existentially. It does **not** identify its S with the already retained S/a, nor its B with today's chosen SAME B.

The same fixed-A leaf accepts D=A.DI p, q=A.qI p, H=normalizedFamily A and V₀=S.normalized. Its support can be chosen in O={g>c-b}, whose strip containment is already normalized_strip_above_deep. Current S14/S15 existential tuples retain S and a built from that S, but impose no radial field property. Thus the supplier can construct Srad on the same A but cannot identify it with S or substitute its endpoint law for a. Current S14/S15 environment JSON files contain no actual_free_face_level_isotopy/RadialSuspension entry. The donor RadialSuspension.olean exists and exactly matches its successful receipt's object hash; the integration source tree has no own object copy. These are dependency facts, not a fresh closure/build claim.

A smaller comparison avoids changing any witness: at each explicit model H-zero point (axis(s,z),s), finish the CURRENT S flow for time 1-s. This gives K below and keeps all existing S/a/read data. The old special supplier and its chart formula are reused as source-grounded ingredients; the special field itself need not be reconstructed or invoked to create new dynamics.

## Raw 2: retained actual a compared to the small native axis sphere

```lean
-- DESIGN ONLY: uncompiled Prop, not a proof or an axiom.
-- Reuse normalizedFamily_chart_formula from existing RadialSuspension source.
-- Use the namespace opens and local capped instances of UpperLevelNormalProductTarget.
def actualChosenCocoreFinishFlowTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ)
    (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (ha : ∀z,(a z).val=S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg.continuous z)).val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2),
    let axis : unitInterval→CoreSphere→CappedCylinder (U:Set P) := fun s z =>
      let x := selectedCellParameters F p h₂
        ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)
      (F.interior.D p.val).χ (recombine (F.interior.hk p.val) 0
        (Real.sqrt ((1-(s:ℝ))*(A.qI p).r^2+2*(s:ℝ)*(A.qI p).ε) •
          (x.2:EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))
    ∃K : C(unitInterval×CoreSphere,FullLevel U g (c+A.b/4)),
      (∀sz,(K sz).val=
        (S.dynamics.flow (axis sz.1 sz.2,(sz.1:ℝ)) (1-(sz.1:ℝ))).1) ∧
      (∀z : CoreSphere,(K (0,z)).val=
        (upperSelectedPoint A.cut a p h₂
          ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)).val) ∧
      (∀z : CoreSphere,(K (1,z)).val=axis 1 z)

```

This target specifies the complete physical formula for the Homotopy into literal FullLevel α, α=c+b/4. It assumes no target homotopy, tangency, native frame, normal product, zero, unit, or count. ha is the existing construction identity. It retains the actual S/a. No hsub is required at this stage because S.dynamics is already complete and jointly continuous.

The relevant source search found no arbitrary-start zero-fibre finish theorem. GeneralTimeTracking has time_forward_bounds/time_forward only from parameter 0 and backward versions only from parameter 1. GeneralScalarTraces.active_iff already handles arbitrary z and time. GeneralSuspensionDynamics provides the genuine jointly continuous complete flow, its initial law and solves. ActualEndpointZero proves the 0-to-1 endpoint zero equivalence with the scalar zero-band lemma. These are the precise leaves to extend, not replace.

Suggested bounded DAG:

1. Raw 1 identifies axis(0,z) with the actual initial selected cocore sphere. Use existing normalizedFamily_chart_formula plus the inner-ball model formula, smoothCap_lower, Ratios and q.big to verify **H(axis(s,z),s)=0** for every s,z. The entire explicit path lies below R₀; r(s)²=(1-s)r²+2sε≤b/2<8b/5≤R₀².
2. New small generic leaf for the existing chosen S: if s∈[0,1] and H(x,s)=0, then for 0≤t≤1-s,

       (S.dynamics.flow (x,s) t).2=s+t,
       H(S.dynamics.flow (x,s) t)=0.

   Derive arbitrary-start confinement s≤time≤s+t≤1 from the actual time_derivative and S.time_bounds, using the same monotonicity argument as GeneralTimeTracking. H(x,s)=0 implies χ(x,s)=1 and hence x∈S.active. active_iff and time_unit_active give unit speed. The existing scalar_zero_of_band_derivative then gives H-zero preservation on [0,1-s], including s=1. No off-active case or global unit-time premise is needed for a zero starting point.
3. Define exactly K(s,z)=fst(flow_S(axis(s,z),s)(1-s)). Joint continuity follows immediately by composing the existing S.dynamics.continuous with the continuous radius, chart and time maps. There is no new field, no new compact-support completion, and no parameter-dependent ODE construction.
4. At the finish point the time coordinate is 1 and H=0, so normalizedFamily_one puts all K in FullLevel α. At s=0, raw 1 and ha give the exact chosen a sphere. At s=1, dynamics.initial gives the same-vector small native sphere of radius √(2ε).

This is the narrow current-witness comparison recommended for freezing. It is a zero-section Homotopy, not equality of complete TOP/smooth normal products or a normal framing.

## Exact downstream consumer and remaining role/orientation issue

The currently tasked working-level product is the TOP product of the **same extended read**, with

    Eβ(x,z) = B.maps α→β(upperSelectedPoint a (closedCore x,closedPositiveSphere z)),
    readβ(Eβ(x,z)) = x.

Its zero fibre is the actual selected-two-handle cocore sphere. Raw 2, composed with that SAME B.maps α→β, provides a genuine homotopy of this zero fibre to the small same-chart native sphere transported from α. When α and the old native belt energy s_old=c+handleRadius(D₂)²/2 lie in the given genuine RegularBand, a separate radial comparison uses radii between √(2ε) and handleRadius(D₂), evaluates g=c+r²/2, and transports **each intermediate level by the same B.maps** to β. Every such level is ≥α>c; band membership follows from the actual band endpoint hypotheses, never from crossing c. This yields the old bandBeltSphere homotopy with unchanged source angle, even for an arbitrary fixed SAME B. The older radialBandTarget chooses B, so its stronger radial law cannot be attributed to the current arbitrary B.

The smooth native tube is precisely bandBeltTube D₂ hOld B β hβ. Its apply, zero-section and inverse lemmas retain the old beltTubeMap normal E2 coordinate and old radius. The TOP Eβ product is built from a/read; their equality or normal-germ agreement is still absent. Sphere homotopy compares homology classes, not the codimension-two local pair generator or normal coorientation of the selected read.

The old actual_original_band_native_count_literal has **belt2 as source sphere** and the **attaching3 tube as collapse/read tube**. The selected-two-cell read instead collapses the complement of a codimension-two product and is intended to read the attaching-three class. A role swap/local pairing identity and its normal E2 orientation dictionary remain genuine work. Neither raw produces that identity, a Whitney frame, a prescribed zero/unit, the cellular coefficient, cancellation, or Freedman4D.

## Provenance and scope

SPEC.json contains exact absolute primary paths, declarations, freshly computed content SHA256 and per-file lastsourceGit for every source used above. Read-only Git log/show was prospectively authorized by root refinement I924ffab2889f1d8450865d97ab07a4e701a2d1eb. Every recorded current source hash was checked against its last committed blob. Existing recorded proof/integration commits remain distinguished from verified per-file lastsourceGit. No historical WIP/checkpoint was modified and no current target completion beyond its sources/receipts was inferred.

Primary content/provenance checks: 40 files, all current bytes equal their lastsourceGit committed blobs. RadialSuspension donor object matches the recorded olean SHA256. No fresh compiler or environment closure validation was performed.
