# Actual closed cofinal slab with marked corners

Exclusive scope, root owns Git; frozen native scopes unchanged. W=CappedCylinder(U:Set P), g=R.function for an actual OriginalRealization (including any produced Rprime on SAME W); cuts a=R.inputs.level n<b=R.inputs.level m. Entire stage Slab={w:W // g w∈Icc a b}. Endpoint regularity of ambient/bottom/top is already supplied by R.inputs at n,m; no whole-window boundary regularity input. Stage compactness derives from actual compact g-sublevels and closed Icc.

Uniform explicit corner model:

```lean
abbrev Corner5 := EuclideanHalfSpace 1 × (EuclideanSpace ℝ (Fin 3) × EuclideanHalfSpace 1)
def cornerModel5 := (𝓡∂ 1).prod ((𝓡 3).prod (𝓡∂ 1))
```

The first nonnegative coordinate records an active cut inward distance (g-a or b-g), the last records actual physical inward depth (nativeTime or1-nativeTime); inactive normals are strictly positive. No open interior replaces the closed stage.

Final exact intended contract (full ambient P/U parameters understood):

```lean
theorem exists_actual_compact_slab_corner_atlas (R:OriginalRealization U) (n m:ℕ)
    (hab:R.inputs.level n<R.inputs.level m) :
  Nonempty (FiniteMarkedSlabCornerAtlas R n m)
```

The OUTPUT datum has a finite list of actual open partial homeomorphisms Slab→Corner5 whose sources cover ALL Slab, actual chart/inverse formulas, original ambient C-infinity forward coordinate formulas and inverse smoothness, and derived smooth transitions. Each chart records its active cut/physical side, proving on the WHOLE source the lower/upper cut and physical bottom/top equalities against the two zero coordinates. Opposite/inactive faces are absent. Codimension-two corners are exactly the four cut×physical intersections, with no bottom/top or lower/upper self-overlap. A full IsManifold cornerModel5 and smooth original inclusion may be derived after actual chart construction; do not claim them in advance.

CP0 explicit model/carrier/type and fixed dependencies. CP1 actual double-boundary coordinates: reuse existing actual lower/top open foot charts, NOT recreate their topological readout. They already read original g-cut and actual inward depth, with genuine source/target and inverse. Missing real local producer is their quarter restriction on the closed band with smooth forward/inverse compatibility, then the interior/single-face companions. CP2 assemble all slab charts, prove finite coverage by compactness and all markings. No desired atlas is an input. No side product, admissible triad Morse function, SC, bridge/cancellation, relative handle presentation or Thm10.3 completion is claimed.

Direct scopes read: actual_regular_middle_level_boundary/smooth/smooth_factor (actual full-level chart and ambient compatibility); actual_regular_foot_open_corner_chart and original_top_open_corner_repair (actual cofinal-foot charts). BoundaryRLPInverse is simplicial and is not a geometric producer here. Existing unrelated quarter-floor TOP charts do not already assert this closed smooth slab atlas. Reuse official435 accepted objects; no library rebuild or global source census.

## Final compiled CP2

Whole-S local existence, compact finite subcover, same finite-atlas charted-space witness, genuine IsManifold cornerModel5, original W inclusion C∞, four compact original faces and four two-normal edge iff-laws are now proved. Actual entry names/types: TERMINAL_CONTRACT.md and exact original audit output TerminalTypes.txt. The initial intended atlas name above is superseded by `exists_actual_finite_slab_corner_atlas`; the stronger final terminal is `exists_actual_compact_slab_smooth_structure`. CP1 checkpoint files remain historical and unchanged.
