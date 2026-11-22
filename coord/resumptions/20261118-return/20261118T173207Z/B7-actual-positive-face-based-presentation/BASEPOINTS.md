# Actual two-object basepoints for the relative comparison

The actual cover marks use the same original native rim point with
coordinates (R·i, r·i). After reading the signed cylinder, the two
model phases are (i,i) and (planeTwist b i, planeTwist b i).
For a negative cylinder they differ. The matching-phase specialization
of the independently proved vertical conjugacy does not identify these
distinct objects or their chosen outside whiskers.

For the actual middle-region whisker, move at the false model phase
from time 3/10 to 7/10, then use a path η between the two actual model
phases at time 7/10. Such a path follows by transporting a RimPort
path along portPhasesHomeo false false, as in the compiled V_joined
proof. The genuine true overlap loop is changed by that same η path.
Keep the nominated outside and middle connectors in the based
universal property instead of identifying different chosen paths.

The pushout can be tested into Grpd.of (ULift (SingleObj G)) using
roofMarkedPushout.exists_desc and hom_ext. The ULift and SingleObj
constructions in DifferentialGeometry/Topology/VanKampen/Based.lean
provide the implementation pattern. The final connected-overlap
theorem there cannot be applied to this two-component overlap.
