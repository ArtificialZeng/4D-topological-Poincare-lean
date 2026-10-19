# Source-neighborhood lift transport

Namespace LashofNeighborhoodLiftTransport. Generic M and Q have only TopologicalSpace structures; one literal flat LashofHandleContract identity is used.

`CubicalLiftOn M Q E K X` says that for every k, any open U, original regular f on Cube k×E and original regular g on (Cube k×I)×U agreeing near X at the front, there is an open N containing K, N≤E, and a genuine RegularFamily on N with the entire original front and a common AgreeNear X germ of the same g. No U≤E or outer-side condition is included.

`NeighborhoodLiftOn M Q K X` quantifies that contract over every open V containing K.

`of_compression` takes the model CubicalLiftOn, K⊆E, X⊆K, and real compression homeomorphisms: every open V⊇K admits e:M≃ₜM fixing K pointwise and MapsTo e E V. It proves NeighborhoodLiftOn. The compression hypothesis is explicit and is to be supplied by root's four actual geometric terminals; this file does not claim to construct it for arbitrary sets.

Actual proof: U'=e⁻¹U, pullOpen both original families, use E∩e⁻¹A as an actual common front witness, call model hc, then restore on e''N by e.symm. Pointwise fixation of K gives K⊆e''N and X⊆e''A'; no onto-E assumption is used. Preserve every front value and the same original g, not merely a reparameterized replacement.

Only this new directory may change. Old flat transport/Contract and their historical cache statuses remain read-only. Official435 emptyfresh/allowned, actual loader/source/main hash locks and final freeze required. No claim of general compression, full B/S2 or theorem acceptance.
