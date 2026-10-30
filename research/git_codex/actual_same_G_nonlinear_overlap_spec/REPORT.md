# Read-only diagnosis: SAME normalized G-prime nonlinear marked overlap

This is a source diagnosis/specification, not a new Lean proof or frozen target. No Lean compilation, library hash sweep, environment change, other-scope edit or agent was performed. Current full placement is `f560e257090fc8192da8b0f04fd3b5cc60d662d8`; supplied-H tubes are `4f18647fbb4586b0d0a15f493d27fc7a9cf7d2f7`, handoff `e5d842e6546779c17e681d73bfb9814c87dc22b1`.

## Exact existing suppliers

1. `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_residual_normal_tubes/source/SameFamilySubcoreTubeCore.lean:14`:

`Poincare4D.ActualOriginalResidualNormalTubes.sameFamilySubcoreTubeTarget_holds : sameFamilySubcoreTubeTarget`.

Its exact target is defined in `ResidualNormalTubeTarget.lean:85` in that same directory:

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S) (R : Set ℂ),
  IsCompact R → R⊆S → InjOn d R → ∀ U : Set X,
  IsOpen U → d '' R⊆U → Nonempty (SubcoreTube F R U)
```

This theorem keeps the supplied `F.H` and frame exactly. `SubcoreTube` is defined at `ResidualNormalTubeTarget.lean:46`; its fields include open `base` containing R, positive radius, old-product containment, native smoothness, zero/jet/rank, `local_diffeomorph`, `open_embedding`, and `image_in U`. Its map is literally `F.H`, not a newly selected H. R may be the unit circle: it needs neither contractibility nor injection of cap on the entire disk.

2. `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_plumbing_compatibility/source/GlobalPlumbingTarget.lean:36`:

`Poincare4D.ActualGlobalPlumbingCompatibility.FreeImmersion (d : ℂ → X) (S : Set ℂ)`.

`G'.jets.free : FreeImmersion cap disk` contains all fields needed for a literal `FullDiskNormalFamily cap disk` adapter:

| FullDiskNormalFamily field | SAME supplied FreeImmersion field |
|---|---|
| base/base_open/source_contains | Omega/open_Omega/source_sub |
| base_rank/base_interior | source_rank/source_interior |
| frame/frame_smooth | v/frame_smooth |
| radius/radius_pos | rho/rho_pos |
| H/smooth_on/zero | H/smooth/zero |
| jet/full_rank | jets/rank |

`NormalJet` (ResidualNormalTubeTarget.lean:15) unfolds to the exact `FreeImmersion.jets` formula. Thus the adapter retains `F.H=G'.jets.free.H` and `F.frame=G'.jets.free.v` literally. The retained normalization equalities `G'.H=finalMap Z` and `G'.jets.free.H=finalMap Z` identify this map with the SAME G'.H. No fresh normalization or thickening factory is needed. No named FreeImmersion-to-FullDiskNormalFamily adapter was found in the inspected current supplier scopes; this is a field-copy node, not new geometry.

Do not substitute `full_disk_free_family` in `FullDiskFreeFamilyCore.lean:13`: it invokes `actualImmersedNormalThickeningFinal` and chooses H. Likewise `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_embedded_normal_neighborhood/source/EmbeddedNormalNeighborhoodCore.lean:15`, `actualEmbeddedNormalNeighborhoodTarget_holds`, invokes that factory and additionally asks contractibility/injection on its whole source. Neither is the required supplied-H consumer. Do not identify an older residual ledger tube's unrelated `capFamily.H` with the retained normalized G'.H.

3. `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/InjectiveLocalDiffeomorph.lean:14`:

`DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn` has the exact source signature:

```lean
theorem exists_partialDiffeomorph_of_injOn [Nonempty X]
    {f : X → Y} {S : Set X} {n : ℕ∞ω} (hS : IsOpen S)
    (hf : IsLocalDiffeomorphOn I J n f S) (hinj : InjOn f S) :
    ∃ d : PartialDiffeomorph I J X Y n,
      d.source = S ∧ d.target = f '' S ∧ (d : X → Y) = f
```

This already proves smoothness of the entire inverse on the image, using local charts and injection. The earlier tentative diagnosis that a new generic inverse-smoothness theorem might be needed is withdrawn. Apply it to `f=F.H`, `D=T.base ×ˢ ball 0 T.radius`, using T.local_diffeomorph and the InjOn consequence of T.open_embedding. The domain ℂ×ℂ is nonempty. Its result e has literal entire forward function F.H, source D and open target `F.H '' D`; it is stronger than the mere homeomorphism in `CanonicalSubtubeMain.lean`.

Use `chartedSpaceSelf_prod` and `modelWithCornersSelf_prod` on the source model only to recast the local-diffeomorphism hypothesis (or the resulting e) from `IPlane.prod IPlane` to `ICoord`. The native target JFour/actual incoming atlas stays unchanged. Existing examples of these exact source-model rewrites are in `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_marked_comparison_physical_room/source/MarkedBoundarySolidTorusCore.lean:28` and `:36`; their named lemmas go self-to-product, so the reverse transport uses the same proved equalities explicitly.

4. `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_marked_comparison_physical_room/source/MarkedBoundarySolidTorusCore.lean:12`:

`Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryShift (β : ℂ) : Diffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞`.

`markedBoundaryShift_eq β p` identifies it with the literal `(p.1,β+p.2)`. Thus `Q=(markedBoundaryShift β).toPartialDiffeomorph.trans c` has exactly Gamma as its forward function, and `Xi=Q.trans e.symm` is the full two-coordinate nonlinear transition on its true partial-map source. `PartialDiffeomorph.trans`, `.symm`, `.toOpenPartialHomeomorph`, `.contMDiffOn` are in the primary mathlib `Mathlib/Geometry/Manifold/LocalDiffeomorph.lean:96–143`.

5. `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_marked_boundary_placement/source/MarkedOpenCarrierRoomCore.lean:16`:

`Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedOpenCarrierRoom` has the exact substantive inputs/output:

```lean
(cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
(β : ℂ) (a : ℝ) (M : MarkedBoundarySolidTorus cap c β a)
(O : Set X) (hO : IsOpen O) (hcircle : cap '' sphere (0:ℂ) 1 ⊆ O) :
∃ δ r : ℝ, 0<δ ∧ δ<M.delta/2 ∧ 0<r ∧ r<M.radius ∧
  markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r ⊆
    (markedBoundaryAnnulus M.delta ×ˢ ball (0:ℂ) M.radius) ∩
      (markedBoundaryPhysical c β) ⁻¹' O
```

Apply to the current already-placed child M and `O=e.target`, or `U∩e.target`. The resulting full product stays inside the SAME current marker and old U because the tube image is contained in U. Existing restriction utilities are `ActualMarkedBoundaryRefinement.restrictMarkedBoundarySolidTorus` and `closed_parameters_mem_room` in `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_marked_boundary_refinement/source/BoundaryRefinementCore.lean`. Existing full placement/isolation restrictions retain whole-cap recognition and whole-obstacle clearance; there is no need to redo finite-point avoidance or a global cap construction.

## Minimal valid DAG and the remaining assembly

1. Retain the already selected original cap/G'/normalization/D/U/current placed mark. Obtain circle injection from the actual chart marking (M.zero, true translated c.source memberships, c.toPartialEquiv.injOn); obtain compactness of sphere, sphere⊆disk, U openness and cap-circle⊆U from the retained placement/SDR witnesses.
2. Field-copy the SAME G'.jets.free into F; apply sameFamilySubcoreTubeTarget_holds with R=sphere 0 1 and caller U. This produces a new derived local tube T of the SAME H inside old U, without replacing U, any old ledger tube or G'.
3. Apply exists_partialDiffeomorph_of_injOn to T's whole product D. Keep exact e.source=D, e.target=F.H''D, coe e=F.H. Circle zero points are in D, hence cap-circle lies in e.target; e.target is open. No new inverse-smoothness theorem is required.
4. Use markedOpenCarrierRoom for the current placed marker into e.target. Separately use compact-circle containment in open T.base to choose η>0 with `thickening η (sphere 0 1)⊆T.base`; further shrink δ below η. This extra base containment is essential: Gamma-product containment in the tube image alone does not imply that the SAME source point `(z,0)` belongs to D. Both width/radius stay positive and below the current marker's cuts.
5. Form the actual composite partial diffeomorphism Xi=(shift.trans c).trans e.symm and prove the entire new marked product V lies in Xi.source. Its actual map is e.symm(Gamma(p)); its image is in D. Partial-map inverse identities give `F.H(Xi p)=Gamma p` for every p∈V. Native smoothness/ordinary real ContDiffOn and whole-V open embedding come from Xi's existing partial-diffeomorphism API and restriction to open V.
6. For all z in the new whole annulus, `(z,0)∈D`, `F.H(z,0)=cap z=Gamma(z,0)`, and e.left_inv give `Xi(z,0)=(z,0)`. This is a whole-annulus identity, not merely circle equality. Both coordinates of Xi may drift away from the zero axis.

The real unfrozen consumer node is this SAME-G adapter/circle tube plus uniform overlap assembly, with explicit annulus-in-T.base, exact physical equality and whole-zero identity. Existing general tube and partial-diffeomorphism theorems supply the analytic geometry. No additional successful embedding, inverse-smoothness, compatibility, fibre-preservation or normal-jet premise is needed for that assembly. The already proved native C/old-map vertical jet is a separate retained first-order statement, not a replacement for the full nonlinear overlap.

This diagnosis does not claim Xi preserves the base projection away from zero, is onto the entire old tube, has zero winding, matches prescribed Whitney framing, identifies a cut frontier or gives a standard finite block. Those conclusions do not follow from this DAG. The actual original U and ledger remain unchanged.
