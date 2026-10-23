# Original full boundary-piece differential rank

The target frozen atfce6ca0b8 is PROVED by `Poincare4D.ActualBoundaryPieceImmersion.boundaryPieceImmersionTarget_holds`. For BOTH original kink signs, EVERY one of the18 original closed convex pieces fromc76c08247, and EVERY point on that piece, the derivative `fderiv R (extension negative k) p` is injective. This includes the piece boundaries/corner points; no strict-interior restriction, supplied nondegeneracy or successful inverse input was added. The domain is the full original real3-parameter family, not only the central attaching circle.

## Construction

Each original affine base-coordinate branch has an explicit global affine inverse. Each polynomial angle branch has a smooth polynomial inverse: the normal angle is recovered as epsilon*firstAngle+secondAngle-phaseConstant; the longitudinal angle follows by subtracting epsilon*weight*normalAngle. These actual left inverses prove coordinate derivative injectivity by the chain rule.

For a real radius a and angle b, the derivative of a*R exp(i*b) equals exp(i*b)*(da+i*a*db). Since the phase is nonzero, vanishing derivative implies da=0 and, when a is nonzero, db=0. On the corresponding ORIGINAL closed piece both actual radii are at least the positive normalRadius. Applying this to both complex coordinates recovers sigma,firstAngle,secondAngle derivatives. Their already-proved invertibility forces the original tangent vector to vanish.

This proves regularity of the exact same smooth branch extensions whose actual original-patch/closedBoundaryPoint realization was established inc76c08247. It advances the parent-side piecewise-smooth attaching geometry required by Freedman1982 pp379,389. It does not assert global differentiability across corners or a derivative of the nonsmooth original map there.

## Explicit remaining gaps

The outside branch's regularity, full parent/child Stage piecewise-smooth atlas and general-position operation are not proved here. Claude separately proves the original CorrectedNext seam's finite full-parameter smooth realization cover, taskCL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES. Prescribed Kirby/Whitney framing, relative Euler identification, actual Casson moves and geometric duals,4.3–5.1,infinite Casson/design/shrinking, embedded framedWhitney/DET, unconditional handle cancellation/SAME-W properproduct, and the original topological Poincare theorem remain OPEN.

## Verification

Official pinned Lean4.35.0. Six final receipts Target001/Raw001/Coordinates001/Radial002/Main003/Audit001, all exit0 and zero warnings. Failed development attempts preserved. ALL45 owned (private0/generated14); union28223; only propext/Classical.choice/Quot.sound. Owned axioms/unsafe/partial/implementedBy forbidden, transitive unsafe/nonstandard axioms forbidden. Frozen exactRaw succeeds. Final source/object/log hashes match; frozen Target/Raw unchanged. Existing dependencies reused, no full library rebuild. AUTHOR_VERIFIED candidate, not independent whole-chain or human expert semantic acceptance.
