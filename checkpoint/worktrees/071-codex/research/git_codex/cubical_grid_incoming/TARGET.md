# Actual rectangular grid incoming overlap

Owned new implementation; all old/frozen sources read only. No Git or model calls.
Use exactly the accepted flat LashofHandleContract identity.

Time-first coordinates are `Cube(k+1)`, coordinate0=time, coordinate i.succ=spatial i.
Indices are the actual finite type `Fin(k+1)→Fin N`, with N>0. A closed cell has
`a_i ≤ N*x_i ≤ a_i+1`. Earlier means the first differing coordinate is smaller,
so this is time-layer first, then spatial coordinates in their natural order.

Main exact target:
`cell a ∩ (time-zero front ∪ union of all actual earlier closed cells) =`
`cell a ∩ (bottom-time facet ∪ union of positive-index spatial lower facets)`.
No compatible-cover or previous-overlap certificate is an input. The real
homeomorphism `(Cube k×I)≃Cube(k+1)` puts time first and transports the equation
back to the actual existing parameter space. N=1 and k=0 are included.

First differing coordinate supplies the forward lower-facet equation; an actual
index-decrement neighbor supplies its reverse. This is parameter geometry, not
an extension theorem or proof of full CX101. Finite regular-family pasting and
all later acceptance statuses remain separate.
