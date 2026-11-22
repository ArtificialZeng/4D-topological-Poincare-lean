# Corrected B2 collar-band interface

The corrected [B2CStatementsR3.lean](collar_band/source/B2CStatementsR3.lean) and
[freeze digest](collar_band/STATEMENT_FREEZE_R3.sha256) are in the isolated
`collar_band` scope. The earlier R3 source and receipts are retained.

## Interface and H2 provenance

- R2 regularity stays in `toAdmissibleInput`. The new `frontier_in` follows
  from H2 frame `A3Target` and `BoundaryData.faces_in`, as checked by
  `b2c_frontier_in_fixed_of_A3`. The earlier buffered construction supplies
  this incidence and compact closure inside a prescribed descending collar.
- R3 chooses `0 < δ < 1/2` and partitions the closed fixed set on the
  carrier into low, high and side. The endpoint fibers stay in their fixed
  pieces to the marked faces. Side fibers stay fixed in both directions
  across the full height coordinate and have unit descent.
- `H2R5TargetR21.CarvedSlab` supplies product levels and whole side lines
  on each A2 slab through `side_lines`. A3 `RoundedInput` retains the three
  face collars, a nonempty marked side, and R2 admissibility. No checked adapter identifies the closed fixed set of a
  rounded enlarged carrier with these normalized fibers. The buffer theorem
  alone chooses an open neighborhood and gives no fiber saturation.
- `AdmissibleState` puts all critical values in `(δ,1−δ)`. Every ambient
  output returns that subtype. Local birth and disk leaves retain their
  accepted types. The ambient trade must keep its new critical heights in
  the band. A banded seed producer on the actual A3 carrier is open.
- Native crossing and cutoff signatures carry the strict closed-window
  margins, field equality on the fixed open set, and localization of the
  unswept rate defect. `b2R3_of_leaves` keeps the literal ordered 2/3 output.

## Verified geometry and obstruction

`connecting_orbits_avoid_collarR3` uses closed-interval uniqueness for the
actual state field. The transport theorem also handles regular nonconnecting
orbits. It prevents crossing the fixed frontier or entering the side during
the working band. This gives `hclear_bandR3`, `hOld_bandR3` and
`hmark_bandR3`. The cutoff's zero germ on one side slice transports to all
excluded active points. Cancellation preserves each surviving center's height.

The old protected middle band has empty corrected admissibility. The product
collar has an admissible seed and saddle inversions, with empty marked side.
The three reviewed heights and a genuine low critical value fail the band.
The review's particular below-lip sweep cannot stay below the lip while
crossing it, by `product_below_lip_path_obstructionR3`. The earlier need
to control regular trajectories remains.

Whole-collar equality is impossible for a complete native strip at a
relatively open horizontal physical mark. The strip preserves the physical
boundary, where the marked height is constant. The state field descends
there. The literal cutoff supplier is refuted on an admissible product
inversion. The original global end-Morse data are independently impossible
on that product. `B2CActiveStripBand` restricts equality to the closed
working window, and its cancellation and sweep theorems compile.

`product_b2s2R3_holds` orders the compact product with actual births.
`b2s2R3_of_reference_regular_ends_band` needs ambient sigma compactness and
`B2CReferenceRegularEndsBand A` requires a compact reference middle band,
exterior regularity, marked carrier points at physical ends, regular end restrictions,
and reference-field tangency near the active collar at those ends. The product
satisfies it. The actual A3 adapter and a worked H2 crossing are open.
A strip intrinsic to the chunk is an alternative.
