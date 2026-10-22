# Preserved implementation attempts

The entire full mathematical target was written before proving any part. Target001 failed only because the existing namespace containing `tangentTransport` was not opened. Target002 adds that namespace and is the immutable accepted target. Its source hash is frozen before PlumbingGeometry001.

PlumbingGeometry001 corrected explicit arguments to the existing compact closed-ball theorem. PlumbingGeometry002 corrected the product closed-ball proof by directly using the max product metric; no mathematical output changed. PlumbingGeometry003 passes.

PlumbingNormalQuotients001 was scheduled before the failed geometry dependency had produced an object; its log records missing PlumbingGeometry. It is a dependency-availability failure, not a mathematical failure or dependency rebuild. The same proof source passes as PlumbingNormalQuotients002 after Geometry003 succeeds.

DoublePointPlumbing001 used ordinary function composition for set inclusions. DoublePointPlumbing002 spells out the implicit point argument and passes. The frozen target and quotient-basis fields were not weakened.

All compiler attempts retain immutable source snapshots, logs, environment snapshots and receipts. Final mathematical module builds, expanded raw consumer and the all-owned gate are run in dependency order. No dependency library is rebuilt.
