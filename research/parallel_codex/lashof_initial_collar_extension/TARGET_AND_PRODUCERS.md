# Exact interface

The exported theorem is
`LashofInitialCollar.exists_initial_collar_extension` in
`InitialCollarExtension.lean`. Its inputs are h4, k, opens Ω/W/D₂ with
D₂≤W≤Ω, compact closure D₂⊂W, the original jointly continuous family
h:(((Fin k→I)×I)×W)→E with each fiber injective and values in Ω,
h((0,0),x)=x, and compact C⊂D₂. There is no B, J, ε or overlap premise.

It returns compact T⊂D₂; an actual open Nb with closure D₂⊂Nb≤W;
an actual time-open V containing zero; ε:I with 0<ε≤1; and
r:C(I,V) with r(0)=0 and r(t)=ε*t. It returns compact S⊂Ω, an open
C⊂N⊂D₂ and actual J:(Fin k→I)×I→(Ω≃ₜΩ), with:

- jointly continuous forward and inverse evaluation;
- J(0,0)=id and both directions identity outside S;
- J(q,t)(x)=h((q,ε*t),x) on the same N for every q,t;
- J(q,t)(x)=J(q,0)(x) for all x∈Ω outside the same T;
- J(q,0)(x)=h((q,0),x) on whole Nb for every q.

The two mathematical sources are `InitialTimeRescale.lean` (actual positive
linear time witness) and `InitialCollarExtension.lean` (actual original-data
consumer). The latter calls proved `cubical_extension`, then proved
`exists_uniform_local_time_extension_relative_support`, then the former.
The time rescale is native unitInterval multiplication, not a symbolic real
map requiring a later domain certificate.

This result supplies stronger data for the next initial-collar patch. It does
not itself construct that patch or a regular-family overlap, prescribed
support, full good-position, Lashof B or the original Poincare theorem.
