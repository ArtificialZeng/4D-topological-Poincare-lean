import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens

set_option autoImplicit false
open Set Topology Filter

#check IsClosed.nhdsSet_inter_eq
#check IsOpen.mem_nhdsSet
#check Filter.mem_inf_iff_superset
#check mem_nhdsSet_iff_exists
#check TopologicalSpace.Opens
#check normal_separation

-- This packet checks the existing API only. No replacement proof is authored.
#print axioms IsClosed.nhdsSet_inter_eq
