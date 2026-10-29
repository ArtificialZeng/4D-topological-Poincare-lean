# Frozen exact crossing parent scalar target

The literal `crossParentCoordinateOrientationTarget` in `source/CrossParentPositiveTarget.lean` is frozen before producer bodies. It uses the actual `ThreeStageSmoothAtlas.crossParent`, the exact two depth guards, and the native real four-dimensional determinant. No arc, twist, invertibility, or orientation success premise is included.

Official source-bound receipt: `build/CrossParentPositiveTarget-001.json`, exit 0, standard three axioms, zero warnings.

Source SHA256: `75b4ef71e0d8bb2875faac479917a4eaeaaabefabdc7b1d9a1e013d411cc689a`.
