# Row 11 R3 declarations for the master frame
Import `R11FActualR3` and `R11FCanonicalR3`. New belt API lives in `Poincare4D.R11F.R3`.
Use `actualBeltWorld Pk BA XA bmove xmove offB` for master actor wrappers, or `selectedR3World Pk Ho` for the H456 wrapper.
Rebase `H345.R2.BeltData`, `FinalPairing` and `H5Read` on `BeltDataR3`, `FinalPairingR3` and `H5OutputR3`. The selected alias is `ActualH5OutputR3 Pk Ho`.
Read plus through `TransportSegment.toAlongFlow` on `plusSource`, the inverse full B endpoint at `i`. Minus uses the forward endpoint at `i+1`.
Replace the R2 belt bridge and `FinalBeltsLeaf` using `BeltWindowsR3`, embedding of `windows.belts.belt`, `FinalPairingR3 … windows.belts` and `h5TargetAt_of_leaves_R3`.
On the canonical H4 port use `canonicalR3World`, `CanonicalH5OutputR3` and `canonical_active_h5_of_relative_products_R3`.
Use `CanonicalH5OutputR3.toH5Output` for the assembled belt and `CanonicalH5OutputR3.final_delta` for the exact X incidence and transverse germ at the common level.
Import `R11FH4FramingLeaf` for `H4BoundaryPhaseReads`, `H4WhitneyFramingLeaf`, `canonicalB_fit_of_h4_framing` and `canonicalX_fit_of_h4_framing`. `R11FFramedCanonicalR3` also exports `canonical_active_h5_of_h4_framing_R3`.
Keep `actualActiveReturns`, the actual signed-flow window and final pairing explicit. `R11FActualBracket` supplies `SignedRegularBracket.band`. The H4 winding proof and calibrated atlas geometry remain open.
