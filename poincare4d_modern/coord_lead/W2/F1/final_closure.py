#!/usr/bin/env python3
"""Final closure: resolve the 47 previously-unresolved flat modules via explicit
source-path map, then recurse. Output: complete module -> source path + SHA + lines."""
import json, os, re, hashlib, csv

G = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182"
STABLE = G + "/stable435"
FORMAL = STABLE + "/formal"
DG = STABLE + "/differential-geometry"

env = json.load(open("/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/universe_actual_puncture_smoothing/environment.json"))
lp = env['LEAN_PATH'].split(':')

def flat_src_dirs():
    out = []
    for p in lp:
        p = p.rstrip('/')
        if p.endswith('/objects'):
            out.append(p[:-len('/objects')])
        elif p.endswith('/build'):
            out.append(p[:-len('/build')])
    return out

FLAT_DIRS = flat_src_dirs()

# Explicit source paths for the 47 previously-unresolved flat modules.
EXPLICIT = {
    'AmbientCellSelection': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/edwards_kirby_finite_cell_selection/ambient-supply/AmbientCellSelection.lean',
    'AmbientFormalContraction': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_point_comparison/contraction/AmbientFormalContraction.lean',
    'BoundaryRLPInverse': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/boundary_rlp_inverse/BoundaryRLPInverse.lean',
    'CanonicalPointInverse': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_point_comparison/canonical_inverse/CanonicalPointInverse.lean',
    'CompatibleFaceOverlap': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/germ_simplicial/CompatibleFaceOverlap.lean',
    'DS035PointRestrictionLift': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/strict_disk_point_rlp/inputs/DS035PointRestrictionLift.lean',
    'DerivedChartNormBridge': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lashof_norm_chart_bridge/DerivedChartNormBridge.lean',
    'DerivedHandlePair': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/edwards_kirby_derived_handle_pair/DerivedHandlePair.lean',
    'DiskPointCompression': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/disk_point_compression/DiskPointCompression.lean',
    'EmptyParameterGerm': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/germ_simplicial/EmptyParameterGerm.lean',
    'FinalAssembly': '/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-027-formal-source-isotopy/FinalAssembly.lean',
    'FiniteParameterFamilyPasting': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/finite_parameter_family_pasting/FiniteParameterFamilyPasting.lean',
    'FormalCompactConvexEquivalence': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_disk_contraction/FormalCompactConvexEquivalence.lean',
    'FormalGermKan': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_kan/FormalGermKan.lean',
    'FormalGermSSet': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_spatial_germs/FormalGermSSet.lean',
    'FormalReparam': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_spatial_germs/FormalReparam.lean',
    'FormalRestrictionFibration': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_kan/FormalRestrictionFibration.lean',
    'FormalSpatialGerms': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_spatial_germs/FormalSpatialGerms.lean',
    'GeneralComparison': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/comparison_lifting/GeneralComparison.lean',
    'HornFaceCoordinates': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/regular_horn_face_pasting/HornFaceCoordinates.lean',
    'KanHomotopyJoin': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_point_comparison/kan_homotopy_join/KanHomotopyJoin.lean',
    'KanPathLifting': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/comparison_lifting/KanPathLifting.lean',
    'LashofHandleContract': '/Users/zeng/Lean4D-worktrees/claude-q/research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
    'LocalPointInverse': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_point_comparison/local_inverse/LocalPointInverse.lean',
    'LocalStandardFaceLifting': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/handle_neighborhood_lifting/LocalStandardFaceLifting.lean',
    'OriginalChartCompression': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/ds018_original_chart_compression_peer/sources/OriginalChartCompression.lean',
    'OriginalEndNormalization': '/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_compile_support/sources/OriginalEndNormalization.lean',
    'OriginalPointEndData': '/Users/zeng/Lean4D-worktrees/deepseek-5/research/git_deepseek/DS-020-point-end-countability/sources/OriginalPointEndData.lean',
    'ParameterBaseChange': '/Users/zeng/Lean4D-worktrees/integration/research/git_codex/dependency_acceptance/pre-cx001-bundle/ParameterBaseChange.lean',
    'PhysicalCoreCompression': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/handle_neighborhood_lifting/PhysicalCoreCompression.lean',
    'PushOffConjugation': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/ds016_pushoff_conjugation_peer/sources/PushOffConjugation.lean',
    'RegularDifferential': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_spatial_germs/RegularDifferential.lean',
    'RegularFamilyOperations': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/lashof_good_position_gluing/RegularFamilyOperations.lean',
    'RegularFamilySpatialGluing': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/regular_family_spatial_limit/RegularFamilySpatialGluing.lean',
    'RegularFamilyUnion': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/regular_family_spatial_limit/RegularFamilyUnion.lean',
    'RegularGermKan': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/germ_simplicial/RegularGermKan.lean',
    'RegularGermSSet': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/germ_simplicial/RegularGermSSet.lean',
    'RelativeFaceOrder': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/edwards_kirby_finite_cell_selection/RelativeFaceOrder.lean',
    'RestrictionFibration': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/germ_simplicial/RestrictionFibration.lean',
    'SSetIsoHomotopyTransport': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/regular_source_chart/inputs/SSetIsoHomotopyTransport.lean',
    'SimplicialPointInverse': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_point_comparison/simplicial_inverse/SimplicialPointInverse.lean',
    'SourceChartDifferential': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_source_chart/SourceChartDifferential.lean',
    'ThreeHandleGeometry': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/three_handle_geometry/ThreeHandleGeometry.lean',
    'TubeAssembly': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/radial_family_joint_bank/source-snapshots/TubeAssembly.lean',
    'TwoHandleGeometry': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/two_handle_geometry/TwoHandleGeometry.lean',
    'WholeOriginalHolesPushOff': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/whole_original_holes_pushoff/WholeOriginalHolesPushOff.lean',
    'ZeroHandleExtension': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/zero_handle_extension/ZeroHandleExtension.lean',
    'ActualPointGermInverse': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_point_germ_inverse/ActualPointGermInverse.lean',
    'ActualRegularDifferential': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/relative_formal_front/ActualRegularDifferential.lean',
    'AllLocalHornLifting': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/all_local_horn_lifting/AllLocalHornLifting.lean',
    'ClosedCoverLocalHomeomorph': '/Users/zeng/Lean4D-worktrees/integration/research/git_codex/dependency_acceptance/pre-cx001-bundle/ClosedCoverLocalHomeomorph.lean',
    'CompactLocalHomeomorph': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/nearby_immersion_factorization/CompactLocalHomeomorph.lean',
    'CompatibleFaceFibration': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/germ_simplicial/CompatibleFaceFibration.lean',
    'CompressedProtectedChart': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/edwards_kirby_expanded_derived_chart/CompressedProtectedChart.lean',
    'CoordinateHornRetraction': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/germ_simplicial/CoordinateHornRetraction.lean',
    'CoreNeighborhoodCompression': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/handle_neighborhood_lifting/CoreNeighborhoodCompression.lean',
    'CubeExtension': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/lashof_cube_extension/CubeExtension.lean',
    'CubeSimplex': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/simplex_horn_pair/CubeSimplex.lean',
    'DS031Section': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/boundary_rlp_inverse/inputs/DS031Section.lean',
    'EndCenterControl': '/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-013-end-center-control/EndCenterControl.lean',
    'FiniteCellSelection': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/edwards_kirby_finite_cell_selection/FiniteCellSelection.lean',
    'FlatSourceOpenTransport': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/cubical_index_one_handle/FlatSourceOpenTransport.lean',
    'FormalDiskContraction': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_disk_comparison/FormalDiskContraction.lean',
    'FormalHornExt': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_kan/FormalHornExt.lean',
    'FormalHornGermRepresentatives': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_horn_assembly/FormalHornGermRepresentatives.lean',
    'FormalHornRestriction': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_horn_restriction/FormalHornRestriction.lean',
    'FormalSourceChart': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_source_chart/FormalSourceChart.lean',
    'FormalWholeHorn': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_kan/FormalWholeHorn.lean',
    'HornGermRepresentatives': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/horn_germ_representatives/HornGermRepresentatives.lean',
    'InternalHomHomotopy': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/comparison_lifting/InternalHomHomotopy.lean',
    'KanPointComparison': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/comparison_lifting/KanPointComparison.lean',
    'KanSingleEdge': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/comparison_lifting/KanSingleEdge.lean',
    'LocalGermRestrictionLifting': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/handle_neighborhood_lifting/LocalGermRestrictionLifting.lean',
    'MappingParameters': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/comparison_lifting/MappingParameters.lean',
    'NeighborhoodLiftTransport': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/neighborhood_lift_transport/NeighborhoodLiftTransport.lean',
    'NormalizedExtensionPoint': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_disk_equivalence/NormalizedExtensionPoint.lean',
    'OriginalCenterCompression': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/original_center_compression/OriginalCenterCompression.lean',
    'OriginalHoleFamilyFitting': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/whole_original_holes_pushoff/OriginalHoleFamilyFitting.lean',
    'ParameterFibers': '/Users/zeng/Lean4D-worktrees/claude-q/research/parallel_codex/lashof_time_cover/ParameterFibers.lean',
    'PhysicalNormCharts': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lashof_norm_chart_bridge/PhysicalNormCharts.lean',
    'PointInverseUniqueness': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_point_comparison/inverse_uniqueness/PointInverseUniqueness.lean',
    'PunctureRaySeedPrimitive': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/puncture_ray_seed_primitive/PunctureRaySeedPrimitive.lean',
    'RebaseRepresentative': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_spatial_germs/RebaseRepresentative.lean',
    'RegularFamilyGerms': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/regular_family_germs/RegularFamilyGerms.lean',
    'RelativeAgree': '/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-027-formal-source-isotopy/RelativeAgree.lean',
    'WholeDomainNaturality': '/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/formal_disk_contraction/WholeDomainNaturality.lean',
}

IMPORT_RE = re.compile(r'^\s*import\s+([A-Za-z0-9_\.]+)')

def resolve_module(mod):
    if mod in EXPLICIT:
        return EXPLICIT[mod]
    parts = mod.split('.')
    if parts[0] == 'Mathlib':
        return None
    if parts[0] == 'Poincare4D':
        p = os.path.join(FORMAL, 'Poincare4D', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] == 'PoincareLib':
        p = os.path.join(FORMAL, 'PoincareLib', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] == 'DifferentialGeometry':
        p = os.path.join(DG, 'DifferentialGeometry', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] == 'third_party':
        p = os.path.join(FORMAL, 'third_party', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    for d in FLAT_DIRS:
        p = os.path.join(d, mod + '.lean')
        if os.path.exists(p):
            return p
    return None

def parse_imports(path):
    out = []
    with open(path, 'r', encoding='utf-8') as f:
        for line in f:
            m = IMPORT_RE.match(line)
            if m:
                out.append(m.group(1))
    return out

def compute_closure(roots):
    closure = {}
    unresolved = set()
    seen = set()
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        src = resolve_module(mod)
        if src is None:
            unresolved.add(mod)
            continue
        closure[mod] = src
        for imp in parse_imports(src):
            if imp not in seen:
                stack.append(imp)
    return closure, unresolved

if __name__ == '__main__':
    roots = ['UniverseActualPunctureSmoothing', 'Poincare4D.Freedman.Proper.ActualBareProductConsumer']
    closure, unresolved = compute_closure(roots)
    nonmath = sorted(u for u in unresolved if not u.startswith('Mathlib.') and u not in ('Mathlib', 'each', 'Lean.Elab.Tactic.Omega'))
    print(f"CLOSURE_MODULES={len(closure)}")
    total = sum(sum(1 for _ in open(s, encoding='utf-8')) for s in closure.values())
    print(f"CLOSURE_TOTAL_LINES={total}")
    print(f"NON_MATHLIB_UNRESOLVED={len(nonmath)}")
    for u in nonmath:
        print('  UNRESOLVED:', u)
    from collections import Counter
    c = Counter(m.split('.')[0] for m in closure)
    for k, v in sorted(c.items()):
        print(f"  {k}: {v}")
    with open('coord_lead/W2/F1/closure_full.tsv', 'w') as f:
        for mod in sorted(closure):
            src = closure[mod]
            n = sum(1 for _ in open(src, encoding='utf-8'))
            h = hashlib.sha256(open(src, 'rb').read()).hexdigest()
            f.write(f"{mod}\t{src}\t{h}\t{n}\n")
    print("wrote closure_full.tsv")
