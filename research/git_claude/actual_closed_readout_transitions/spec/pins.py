"""Write SUPPLIER_PINS.json: the environment hash; every NON-owned module imported by an owned module plus the
transitive supplier objects whose declarations the producer closure USES (gate USES lines), resolved through the
scope's LEAN_PATH (first match wins) with olean sha256. For a supplier scope that keeps build receipts, the pin names
the receipt whose recorded olean sha256 equals the resolved object (sealed-object check). Owned modules: source/olean
sha256."""
import glob, hashlib, json, os, re
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
env_bytes = open(os.path.join(root, 'environment/environment.json'), 'rb').read()
env = json.loads(env_bytes)
path = env['LEAN_PATH'].split(':')
OWNED = ['ClosedReadoutTransitionsTarget', 'ClosedReadoutTransitionsRaw', 'ClosedReadoutTransitions',
         'GateClosedReadoutTransitions']
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
def resolve(m):
    rel = m.replace('.', '/') + '.olean'
    return next(os.path.join(d, rel) for d in path if os.path.exists(os.path.join(d, rel)))
def receipt(hit, digest):
    scope = os.path.dirname(os.path.dirname(hit))
    stem = os.path.splitext(os.path.basename(hit))[0]
    for r in sorted(glob.glob(os.path.join(scope, 'build', stem + '-*.json'))):
        try:
            d = json.load(open(r))
        except Exception:
            continue
        if d.get('olean_sha256') == digest:
            return os.path.relpath(r, scope)
    return None
def pin(m, transitive=False):
    hit = resolve(m)
    d = {'path': hit, 'sha256': sha(hit)}
    if '/research/' in hit:
        d['matching_receipt'] = receipt(hit, d['sha256'])
    if transitive:
        d['transitive'] = True
    return d
objects, own = {}, {}
for m in OWNED:
    s = os.path.join(root, 'source', m + '.lean')
    own[m] = {'source_sha256': sha(s), 'olean_sha256': sha(os.path.join(root, 'objects', m + '.olean'))}
    for imp in re.findall(r'^import (\S+)', open(s).read(), re.M):
        if imp in OWNED or imp == 'Lean' or imp in objects:
            continue
        objects[imp] = pin(imp)
TRANS = ['BoundaryInverse', 'BoundaryInverseRaw', 'BoundaryInverseTarget', 'BoundaryPieceCoordinates', 'BoundaryPieceImmersionMain', 'BoundaryPieceImmersionTarget', 'BoundaryPieceRadial', 'BoundarySmoothPiecesCells', 'BoundarySmoothPiecesMain', 'BoundarySmoothPiecesMaps', 'BoundarySmoothPiecesTarget', 'ClosedNormalSeamTarget', 'ClosedPortTransitions', 'ClosedPortTransitionsTarget', 'ClosedSeamHalfspaceTarget', 'ConcaveCoordinateRank', 'ConcaveCoverage', 'ConcaveCoverageTarget', 'ConcaveExtensionRank', 'ConcaveGeometry', 'ConcaveParameters', 'CornerExtensionRank', 'CornerPLCoordinates', 'CornerPolarRank', 'CorrectedMarkSmoothLift', 'CorrectedMarkSmoothLiftTarget', 'CorrectedSeamImmersionMain', 'CorrectedSeamImmersionTarget', 'CorrectedSeamSmoothPieces', 'CorrectedSeamSmoothPiecesTarget', 'FiniteBoundaryRegularCover', 'FiniteConcaveCollarMain', 'FiniteConcaveCollarTarget', 'FiniteOuterCornerGeometry', 'FiniteOuterCornerMain', 'FiniteOuterCornerTarget', 'OutsideDifferential', 'OutsideJacobian', 'OutsideSheetGeometry', 'OutsideSheetMain', 'OutsideSheetParameters', 'OutsideSheetRank', 'OutsideSheetTarget', 'OutsideStripMain', 'OutsideStripTarget', 'RegularBoundaryTarget', 'SeamChildImmersion', 'SeamCornerLocus', 'SeamCornerLocusTarget', 'SeamParameters', 'SeamParentImmersion'] + ['Poincare4D.PlumbingOrientationTransitions', 'Poincare4D.FiniteKinkQuotient']
for m in TRANS:
    objects[m] = pin(m, True)
out = {'environment_sha256': hashlib.sha256(env_bytes).hexdigest(), 'objects': objects, 'own': own}
open(os.path.join(root, 'SUPPLIER_PINS.json'), 'w').write(json.dumps(out, indent=2, ensure_ascii=False) + '\n')
print('ok', len(objects), 'supplier modules,', len(own), 'own')
for m, d in objects.items():
    print(m, d['sha256'][:8], d.get('matching_receipt', 'canonical'))
