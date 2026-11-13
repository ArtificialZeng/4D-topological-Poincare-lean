# Conditional β sphere bridge

Status: compact-core conditional theorem PROVED and audited; general bridge PARTIAL.
The original Poincare theorem remains INCOMPLETE.

The unrestricted B8/B9 → B10 implication is not established by this packet.
Uniform sphere approximants chosen independently on a compact exhaustion need
not agree on successive seams. Properness and local compactness supply no such
agreement. No counterexample to the manifold fine-localization theorem is claimed.

We freeze a stronger, useful compact-core version. Let q:X→Y be a proper
surjection between metric spaces. Let U⊆X and q(U)⊆Y be open, U saturated,
and all fibers meeting X\U singleton. Supply compact metric spaces S,T,
points a,b, and homeomorphisms i:U≃S\{a}, j:q(U)≃T\{b}.
A continuous f:S→T satisfies f(a)=b, f⁻¹{b}={a}, and
j(q(x))=f(i(x)) on U (under subtype inclusions).
Let C⊆T be closed and regular (all its fibers singleton), contain b,
and contain f(i(x)) for all protected collar points x∈A∩U.
**Additional hypothesis:** there is a compact K⊆U such that f(i(x))∈C
for every x∉K. Thus the exact regular set protects a whole tail at infinity,
not just the added point. This hypothesis is NOT in betaSphereControlTarget.

Assume for each ε>0 a homeomorphism S≃T is ε-close to f and equals f over C.
Then q has RelativeMajorantApproximation on the SAME A. Restrict an approximant
by removing a,b, compare errors using the continuous inverse of j, take a
positive minimum of the resulting control on K, and splice on X\U using q.
The splicing proof uses positive source and target boundary-distance controls;
it never enlarges A or assumes an approximating homeomorphism of X.
Properness is supplied, not deduced from quotient topology.

For the actual β application use X=D.Retained, q=realizedBetaMap B r,
U=B.Interior, A=range B.collar and the SAME s,t,r. The punctured target
comparison, metrization, open saturated interior, properness and collar fiber
conditions must be produced separately. The theorem conditionally supplies B10
in the compact-core case; it does not prove B0–B8, the full B10 with singular
fibers accumulating at infinity, or B11 collar transport.

The imported relative sphere theorem supplies the uniform approximation premise
when supplied its continuous-surjective, flat-singular-value, nowhere-dense and
closed-regular-set inputs. Finite-large-fiber control does not by itself appear
as an approximation hypothesis. The actual geometric producers remain open.

## Delivered declarations and scope

- `BetaSphereBridgeTarget.compactCoreBridgeTarget` is the frozen universal Prop
  (all declarations are in namespace `Poincare4D.BetaSphereBridge`). Its proof is
  `compactCoreBridge_holds : compactCoreBridgeTarget`.
- `sphereUniform_holds : sphereUniformTarget` applies the existing relative
  sphere theorem with its flat-singular-value hypothesis explicit.
- `beta_control_uniform` eliminates that flatness hypothesis from the actual
  frozen β control package by locally copying the proved countable-null bridge
  under new owned names. It retains the SAME s,t,C and all collar protection.
- `beta_recognition_of_compact_core` concludes the literal frozen
  `ActualBetaDesign.actualBetaRecognitionTarget B r`, conditional on the generic
  comparison/core/properness inputs, via a supplied metrization/model homeomorphism
  m to the SAME D.Retained. Its protected set is exactly m⁻¹(range B.collar).

The algebraic closed regular remainder is X\U: U is open, its fibers singleton,
and U is saturated. A genuine closed product collar may extend into U; the field
`protects` requires its entire prescribed portion there to map into C. The theorem
works for any protected A, so it needs no product coordinates and supplies no
geometric construction of a product collar. No larger collar is inferred.

This closes B9 as a conditional application to the frozen B8 output, and B10
only under the extra regular-tail hypothesis. Combining them still requires
binding d.f to the very same β sphere map by the displayed commuting comparison.
The general B10 implication is not frozen here as if it had been proved.
