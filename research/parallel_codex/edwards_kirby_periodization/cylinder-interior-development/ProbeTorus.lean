import CylinderInteriorOpen
import CylinderQuotient
open EdwardsKirbyPeriodization
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
#synth CompactSpace (PeriodCircle × (Fin 2 → PeriodCircle))
#synth ConnectedSpace (PeriodCircle × (Fin 2 → PeriodCircle))
#synth T2Space (PeriodCircle × (Fin 2 → PeriodCircle))
#check Equiv.toHomeomorphOfContinuousClosed
#check Continuous.isClosedMap
