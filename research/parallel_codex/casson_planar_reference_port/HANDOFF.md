# Minimal reference compatibility handoff

The complete RegularLevel/Coordinates.lean source now compiles with official Lean 4.35.0, exit 0 and empty diagnostics (session 64671). The only change is an explicit ContDiff type annotation for the inverse height-split coordinate's scalar component. The theorem statements, hypotheses and inverse map are unchanged. See Coordinates.diff and build.json for exact paths/hashes/command. The original reference file is untouched.

This is a direct complete-source compatibility build, not an independent all-public acceptance gate. The planar-germ consumer must select this precise source and object, include it among its fresh target reference ports and query the resulting compiled public declarations. No finished planar-germ theorem or original Poincare result is claimed here.
