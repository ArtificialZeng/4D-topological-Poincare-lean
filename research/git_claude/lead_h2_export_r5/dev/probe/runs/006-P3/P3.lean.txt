import TriadContractR51Target
open Poincare4D DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open CompactTriadInterface ProperCobordism NativeComparisonTransport OriginalCountableMorseDecomposition CountableBufferedAttachments
open Lean Elab Command in
run_cmd do
  for n in [``sigNeg, ``chartHessianAt, ``IsCriticalPointAt, ``IsNondegenerateCriticalPointAt] do
    logInfo m!"{n}"
#print IsCriticalPointAt
#print IsNondegenerateCriticalPointAt
