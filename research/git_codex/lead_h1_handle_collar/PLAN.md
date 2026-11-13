# HA0a collar proof plan (2026-11-13)

Authority: Claude leads; task LEAD-CX-H1-HA0A. Writes confined to this scope.
Frozen target: Poincare4D.H1.Handle.handleCollarTarget in H1HandleTargetR21.
The original Poincare theorem remains incomplete.

## Construction
1. Prove compactness of the finite union of core disks from compact coreDom and smoothness of core. Use local compactness of the capped cylinder to choose an open G containing all disks with compact closure contained in O.
2. Seek a local collar producer for a compact core neighbourhood: straighten the neat regular defining function, using tangential regularity at each face. A frontier flow must raise rho by exactly time and preserve both faces. Boundary collars must preserve rho and be injective on their full product domains.
3. Shrink G and choose one positive epsilon by compactness. Extend the three maps outside their prescribed domains with the required zero-time values; no global flow group law is requested.
4. If the local analytic producer cannot be supplied, expose its precise missing statement as an explicit hypothesis, prove the compact-neighbourhood supplier and assembly, and do not claim the frozen target unconditionally.

## Field-by-field suppliers
- G, isOpen, compact_closure, cores, sub: finite compact disk union and locally compact regular neighbourhood theorem.
- epsilon, epsilon_pos: uniform local analytic collar producer after compact shrinking.
- fflow, smooth, zero, level, strata: neat submersion collar/face-tangent field integration.
- bflow, smooth, zero, level, off, inj: bottom face submersion collar preserving rho.
- tflow and its six laws: top face analogue.
No field will be discharged by treating the complete target as an input. Any conditional result will list the exact remaining collar input.

## Module split and verification
- HCCompact: compact core disks, compact finite union, and relatively compact open G inside O.
- HCCollar: analytic collar construction if available; otherwise precise conditional assembly plus any nontrivial special cases.
- HCAudit: throwing exact-type and transitive axiom audit, allowing only propext, Classical.choice, Quot.sound.
After each module update REPORT.md and HANDOFF.md; build only with python3 environment/build.py MODULE, keeping official receipts in build/. Probes only through dev/probe/run.py. Each module has at most three failed official attempts. Every step is bounded by 240 seconds / 8 GiB.

## Implemented refinement
HCUniform isolates compact level-band shrinking. HCCollar supplies the precise conditional assembly from hcCompactLevelCollarsTarget. HCFlow additionally reuses CappedNativeCompleteness to give a uniform jointly smooth flow near any compact K, conditional only on its smooth compactly supported tangent field. Pointwise normalized directions are proved. No analytic germ supplier is asserted.
