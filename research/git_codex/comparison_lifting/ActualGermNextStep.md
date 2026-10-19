# First actual germ-comparison input

Read-only source diagnosis, 2026-10-19. GeneralComparison is already proved; it must not be reassigned as an open producer. The first directly executable remaining type-level producer is a **genuine Kan fibration on the existing regular-germ quotient**, for the original local index-one pair. It uses the already proved standard-face extension, not a new assumption of full B/S2.

Proposed public statement after defining the literal carrier and restriction map (names below are suggestions, not existing compiled names):

```lean
-- R(M,Q,X)_n := LashofRegularGerms.Germ
--   (Convexity.StdSimplex.coordinateSet ℝ (Fin (n+1))) M Q X.
-- Every simplex operator is reparam along coordinateMap of its vertex map.
-- restriction.app n is the EXISTING LashofLocalGermRestriction.restrict hXK.
theorem index_one_regular_restriction_fibration
    (Q : Type u) [TopologicalSpace Q] [T2Space Q] :
    HomotopicalAlgebra.Fibration
      (regularGermRestriction
        (M := Poincare4D.Euclidean4) (Q := Q)
        (K := LashofHandleContract.handleCore)
        (X := LashofHandleContract.attaching)
        (fun _ hx => ⟨hx.1.le, hx.2⟩))
```

No `Fibration`, filler, extension, desired RegularFamily, global B, or S2 premise is added. For Q=E4, the actual inclusion families on any open neighborhood give nonempty germs in every dimension (`LashofRegularGerms.inclusion`); this is not only an empty target/parameter example. Root is now implementing the carrier/naturality, and another worker the categorical horn matching; do not duplicate them. The present worker's next assigned small proof is empty-parameter germ uniqueness, required by the lowest double-face case.

Exact reusable sources in `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/`:

- `regular_family_germs/RegularFamilyGerms.lean:14,28,34,59,65,71,80`: genuine open-domain representatives, `Germ`, exact `germ_eq_iff`, continuous-parameter `reparam`, its identity/composition laws, and one uniform actual neighborhood from germ equality.
- `handle_neighborhood_lifting/LocalGermRestrictionLifting.lean:30`: existing `restrict hXK` on that quotient. `LocalStandardFaceLifting.lean:15` supplies `restrict_reparam`.
- `LocalStandardFaceLifting.lean:49–61,85`: `LashofLocalStandardFaces.index_one Q` already gives every compatible ordinary standard horn lift on the exact handleCore/attaching pair, with final restriction equal to the original simplex germ. Its only target assumptions are TopologicalSpace/T2Space. Indices0,2,3 also exist; they need no new mirror contract.
- `regular_horn_face_pasting/HornFaceCoordinates.lean:15–21`: Face m has m+1 vertices, DoubleFace m has m vertices, coface is `coordinateMap j.succAbove`. `horn_germ_representatives/HornGermRepresentatives.lean:19,35` gives the continuous coface and the already proved common representative from compatible double-face germs. Empty DoubleFace0 is deliberately retained.

The native coordinate source is `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Simplex/Coordinates.lean:143,158,164,177`: `coordinateMap`, `coordinateMap_comp_apply`, `coordinateMap_id_apply`, `continuous_coordinateMap`. Use these on the literal coordinateSet, including degeneracies. Do not assume definitional equality with Mathlib's separate `Convexity.StdSimplex` representation or replace the quotient by a singular set of an invented germ topology.

The exact Mathlib bridge is small and nongeometric. In the pinned Mathlib source:

1. `AlgebraicTopology/SimplexCategory/Basic.lean:234` defines δj using `Fin.succAboveOrderEmb j`. Thus the carrier map along `(δj).op` must equal existing `reparam _ (cofaceMap j)`.
2. `SimplicialSet/StdSimplex.lean:337`, `stdSimplex.yonedaEquiv_δ_comp`, turns categorical face restriction into that literal germ restriction.
3. `SimplicialSet/HornColimits.lean:169,194,242,160` provides `horn.IsCompatible`, `of_hom`, `desc`, `hom_ext'`. Its ordered j<k compatibility translates to the existing all-a,b condition by splitting the distinct indices a and a.succAbove b and using the equality or its symmetry. At n=0 the categorical condition is True; the empty-parameter germ must separately be shown Subsingleton, with X still arbitrary.
4. `SimplicialSet/CategoryWithFibrations.lean:101` gives `modelCategoryQuillen.fibration_iff`, i.e. the actual RLP for J=all positive-dimensional horn inclusions. Apply the existing index-one producer to the face germs decoded by Yoneda, then encode its resulting simplex germ by Yoneda. Face equality plus `horn.hom_ext'` proves the original square's lift. No topological geometric-realization/horn identification is necessary.

This supplies **only the regular vertical map** in GeneralComparison. The formal side is not yet the same typed object: canonical `BundleMapRepresentatives.lean:24` defines a chosen representative over a specified base map, expressly not a quotient. `HornRepresentativeExtension.lean:441` constructs an actual formal horn extension from original horn/spatial representatives and an open overlap agreement set, but is not a `[Fibration q]` instance on formal germ simplicial sets. A faithful formal germ carrier/restriction and its actual common-source equivalence remain necessary.

Likewise `ActualRegularDifferential.differential` (relative_formal_front,103), differential agreement (143), and `LashofDifferentialNaturality.reparamFormal/differential_reparam_apply` (actual_differential_naturality,32/65) provide the genuine formula and parameter compatibility, not by themselves a simplicial horizontal homotopy equivalence. `ActualPointGermInverse.exists_fixed_point_derivative_inverse:24` compares the fixed-p fibre on ONE common neighborhood; it does not give moving-base equality. `FormalDiskContraction` and `DiskPointCompression.exists_disk_point_comparison` are real disk/point comparisons, but are not already whole-complex inverse homotopies. Do not supply them to GeneralComparison by relabeling a theorem or a structure field.

Primary source: Lashof Aarhus1970, printed292 defines the uniform spatial germ relation;293–294 define differential and face/degeneracy operations and prove Kan by actual horn retraction;295–296 state formal/regular restriction fibrations;298–300 treat disk/point comparisons;305–306 use comparison in the handle stage. Local source is `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`; printed306 was already visually checked in SourceContract. GeneralComparison preserves H2 exactly as a simplicial homotopy, but a map from an arbitrary infinite parameter complex into germ classes need not have one common spatial representative domain. Extracting finite-dimensional/finite-parameter representatives must use genuine finite common-neighborhood and face-pasting results; it cannot be silently generalized to infinite intersections.

Only this note was written for the diagnosis. No new mathematical theorem is claimed by the note, and no full B/S2, top-cell shell, Claude TubeCharts or DeepSeek DS025 work is modified or assumed complete.
