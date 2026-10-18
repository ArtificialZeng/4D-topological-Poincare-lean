# Precise read of `NormalImmersionComplement`

Read scope: all of `research/core_complement_meridians/NormalImmersionComplement.lean`, including its full final signature and all intermediate proofs. This is a mathematical read, not a separate recursive kernel gate.

No mathematical blocker was found. The final theorem does not assume fundamental-group surjectivity, injectivity, normal generation, a meridian nullhomotopy, or a global normal tube. The actual geometric-dual sphere and its full embedded normal-disk patch supply the seed. The regular source with finitely many exceptional points removed is shown path connected; local nullity propagates over it. Finite exceptional ambient values are avoided by shrinking the actual charts, which gives good regular points on both punctured axes of each double chart. The crossing consumer then proves local nullity at the double point. The compact-loop and compact-nullhomotopy arguments establish the actual inclusion homomorphism's surjectivity and injectivity.

Important scope checks:

* `hsheets` and `hatlas` recognize the **entire image** in the actual chart, so hidden additional sheets are excluded by explicit geometric premises rather than ignored.
* Closedness of the whole image is a genuine input; compactness of the source is not required.
* The source is modeled on a real normed vector space of rank greater than one. It is a boundaryless source; replacing a surface with boundary by its interior still needs the actual proper-boundary transport.
* The theorem consumes a geometric dual, not merely an algebraic dual. Constructing it by singular Whitney transfer remains a distinct geometric obligation.
* The final range is exactly the bijectivity of the original complement inclusion on fundamental groups, at every supplied complement basepoint. No assertion about stronger homotopy equivalence, ambient isotopy, or all of Freedman's Lemma 3.1 is made.
