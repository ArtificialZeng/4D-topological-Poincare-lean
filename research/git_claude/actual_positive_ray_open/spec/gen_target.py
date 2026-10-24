"""Generate the FROZEN Target/Raw of CL-ACTUAL-POSITIVE-RAY-OPEN (integration a4d8e0e5f).

The objects are the EXISTING `ActualKinkyBlockMappingCylinder.positiveRay sign` on the EXISTING domain
`PositiveBoundary sign × PositiveTime` (`PositiveTime = (0,1]`), into the ORIGINAL `Block sign`.
1. It is an open embedding.
2. Its range is exactly the complement of the original core `range FiniteKinkCore.coreDisk`.
3. It IS the positive product chart of the actual mapping-cylinder presentation `blockPresentation` (dbd9f7237).
4. Hence the positive product part of the ordinary mapping cylinder is an open embedding.

There is no projection injectivity, no openness input and no recognition input."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveRayOpenNext
open Set Topology unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract
open ActualPlumbingMappingCylinder (PositiveTime unitTime)
'''
BODY = '''  -- (1) the existing positive ray is an OPEN embedding into the original block
  (∀ (n : ℕ) (sign : Fin n → Bool), IsOpenEmbedding (ActualKinkyBlockMappingCylinder.positiveRay sign)) ∧
  -- (2) its range is EXACTLY the complement of the original core
  (∀ (n : ℕ) (sign : Fin n → Bool),
    range (ActualKinkyBlockMappingCylinder.positiveRay sign) = (range (FiniteKinkCore.coreDisk sign))ᶜ) ∧
  -- (3) it is the positive product chart of the ACTUAL mapping-cylinder presentation
  (∀ (n : ℕ) (sign : Fin n → Bool) (p : PositiveBoundary sign × PositiveTime),
    ActualKinkyBlockMappingCylinder.positiveRay sign p =
      (ActualKinkyBlockMappingCylinder.blockPresentation sign).realization
        (mappingCylinderProduct (ActualKinkyBlockMappingCylinder.blockProjection sign) (p.1, unitTime p.2))) ∧
  -- (4) the positive product part of the ordinary mapping cylinder is an open embedding
  (∀ (n : ℕ) (sign : Fin n → Bool),
    IsOpenEmbedding (fun p : PositiveBoundary sign × PositiveTime =>
      mappingCylinderProduct (ActualKinkyBlockMappingCylinder.blockProjection sign) (p.1, unitTime p.2)))'''
target = ('import KinkyBlockCylinderMain\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-POSITIVE-RAY-OPEN).** The existing positive ray is an open embedding, with
range exactly the core complement. It is the positive chart of the actual mapping-cylinder presentation.

NOT claimed: framing, Casson moves, 4.3, DET. -/
def positiveRayOpenTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualPositiveRayOpenNext

#print axioms Poincare4D.ActualPositiveRayOpenNext.positiveRayOpenTarget
''')
raw = ('import PositiveRayOpenTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : positiveRayOpenTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualPositiveRayOpenNext

#print axioms Poincare4D.ActualPositiveRayOpenNext.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'PositiveRayOpenTarget.lean'), 'w').write(target)
    open(os.path.join(out, 'PositiveRayOpenRaw.lean'), 'w').write(raw)
    print('ok')
