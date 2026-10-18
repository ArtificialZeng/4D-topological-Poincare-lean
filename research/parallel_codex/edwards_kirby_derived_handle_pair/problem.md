# Exact Lean contract and current approach

`ActualFourDimensionalHandlePair K s k` asks for a PL homeomorphism from
`StdSimplex(k) × StdSimplex(4-k)` to the actual derived cell, with the entire
first simplex boundary times the second simplex having image exactly the union
of actual lower-face cell intersections. This is the original pair, not an
abstract substitute. The predicate records a goal; defining it proves no instance.

Existing generic cell-ball and attachment results do not supply the pair.
The edge and triangle pair producers in the reference library require dimension
three. The original maximal-cell producer also assumes a boundaryless ambient
combinatorial manifold; that assumption would be inappropriate for a finite
nonempty full-dimensional complex in the original real four-space.

Root's subsequent task steering explicitly permits a genuine topological pair
homeomorphism; the consumer does not require that its rational formula be PL.
Root explicitly prioritized closing the middle index-two pair during this pass.
The stronger original all-index PL predicate remains a goal only.

Compiled producers now supply (i) actual lower trace equals the preceding
dimension filtration; (ii) an interior cell's actual conical base equals its
complete boundary in arbitrary dimension; (iii) the maximal-face pair with
ambient boundary allowed; (iv) exact lower/upper flag link decomposition;
(v) actual rational dual-factor product homeomorphism with both inverse identities;
(vi) entire attaching-trace recognition; (vii) the dimension-four, index-two
round-disk pair and a nonvacuous finite geometric example in the original R4.

The remaining original all-index obligation is recognition/transport of the
other-index factors and their standard disk pair parametrizations. The common
product and trace construction is already generic in the actual finite K/face.
The thickened ambient chart of property (4), any collar extension, global handle
fragmentation, global E-K, Lees/S2 and the original Poincare theorem are not claimed.
