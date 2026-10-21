# DS199 faithful qRegion geometry specification — proof OPEN

Start with `source/NativeQRegionGeometryTarget.lean`. It imports only the already compiled `NativeGoodCancelConstsTarget`; no truth theorem, stub or axiom is supplied for this new target.

The fixed data are the actual original capped W/fiveModel, D/F, smooth g, original ε/chart/radii/gap, the SAME canonical buffer cone C, full numerical K and actual full `GoodCancelConsts.NativeGood C K ...` value G. `GoodCancelConsts.parameters C K ...` is literally `canonicalFieldParameters ... ⟨C,K⟩`. This is geometry for that same field package, not an existential replacement choice.

`qCoordinateRegion` is exactly

- −2*K.δ ≤ C.σ*uq y;
- (uq y)^2 ≤ k.uB^2 + ‖posPart y‖^2;
- ‖posPart y‖ ≤ `GoodCancelConsts.νMax C K ...`.

`qRegion` is its image under the actual `(D.chart q hq).χ`.

The OPEN target must produce all six fields of `NativeQRegionGeometry`: the literal νMax-square formula; strict k.uB²+2νMax²<3ε; N²<3ε for every coordinate member; coordinate compactness; actual W image compactness; and the actual hi₁ height lower bound on axis members. None of those conclusions is an input.

Primary source-port: stable435 `Cancellation/Flow/CancelFlowQ.lean` 870–949; the height consumer at 990–992. The reference Boundaryless setting is provenance only and must not be instantiated on W. The literal Good definitions and numerical hδq are in C/research/git_codex/native_good_cancel_consts/source/NativeGoodCancelConstsTarget.lean lines 41–53 and 80. Consume `G.hδq` after proving the square formula to obtain the strict width bound. Only that Good numerical field is needed here.

For compactness, reuse existing `isCompact_morseNorm_le` with the closed defining inequalities. For the actual image use the existing one-line `hB.image_of_continuousOn (d.χ.continuousOn.mono hsrc)` after deriving source membership from N²<3ε; do not build a generic compactness layer or assume χ globally continuous. For axis height use the actual normal form g(χq y)=g q−(uq y)^2/2 and actual k.uB²=2*C.data.ν+bufferEta/2, which makes the region inequality exactly imply middle.hi₁≤g(χq y). The already compiled native_qaxis_nonzero source, around its hUBsq at lines107–119, gives the same canonical square normalization; it is a reference, not a new desired height-band premise.

Only this owned Target was typechecked once by official435. `environment/build.py NativeQRegionGeometryTarget` preserves its full command/cwd/timing/source snapshot/log/olean receipt. No old module was rebuilt. No qRegion finite exit, flow Lyapunov, Good existence, whole-q-ball exit, cancellation, product, DET or original theorem is proved here.
