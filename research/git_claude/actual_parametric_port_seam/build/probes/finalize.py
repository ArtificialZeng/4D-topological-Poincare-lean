import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/P1.lean').read()
old = '''theorem exactRaw_consumed := ActualParametricPortSeamNext.exactRaw parametricPortSeamTarget_holds

#print axioms parametricPortSeamTarget_holds
end Poincare4D.ActualParametricPortSeamProof
'''
assert s.count(old) == 1
s = s.replace(old, '''end Poincare4D.ActualParametricPortSeamProof

#print axioms Poincare4D.ActualParametricPortSeamProof.parametricPortSeamTarget_holds
''')
s = s.replace('theorem parametricPortSeamTarget_holds', '/-- **The frozen target.** -/\ntheorem parametricPortSeamTarget_holds', 1)
doc = '''
/-!
# CL-ACTUAL-PARAMETRIC-PORT-SEAM: proof

Pointwise radial seam formulas on the WHOLE attaching rim, with every angular parameter and every time kept. Here
`radialMark t a = (a.1, normalContraction (symm t) a.2)`, i.e. the original normal vector scaled by `t`.

- **Parent** (`parent_seam`). `explicitAttachMap = tube ∘ torusCoordinates`, whose normal part is
  `(r_k / normalRadius) • a.2`; on `torusBoundary` it has norm `r_k`. Let `q` be its unit direction (`seamDirection`).
  - The base point is root's `annularBase k (z,(q,0))` on the inner edge `u = 0`. Its block value is the SAME explicit
    tube point (`annularBase_val`: my `annulusHomeomorph_apply` and root's `widePositiveChart_restrict`).
  - The ray: root's `globalRay_param`, then `portRay_inner` (`tube k (z, (r_k t) • q)`), which equals
    `tube k (torusCoordinates (radialMark t a))`.
- **Child, block ray** (`child_block_seam`).
  - Membership in the positive boundary comes from the original block corner `actualKinkyCornerTarget_holds`.
  - `blockRay (b,t) = homotopyFun (symm t, b)`, then the canonical `homotopyFun_outerMark` and root's
    `markingTwist_contraction` (`50123c16d`, all parameters).
- **Child, global ray** (`child_global_seam`). The rim point is negative, hence exterior (my `negative_mem_exterior`)
  and in `cut` (`cut_eq`); root's `globalRay_exterior` then gives the block ray.

No seam-compatibility, marking-equality, MC or embedding input; every subtype membership is produced. NOT claimed: the
Stage global pasting (root's), the all-height MC, infinite Casson, DET, the original theorem.
-/
'''
s = s.replace('import ExteriorPortRays\n', 'import ExteriorPortRays\n' + doc, 1)
open(S + '/source/ParametricPortSeam.lean', 'w').write(s)
open(P + '/P1.lean', 'w').write(s)
print('ok')
