# Actual countable regular-ray family from original radial data

The new public producer accepts only q:ℕ→P (P=E4\{0}), finite positive-norm threshold sets, and positive-radial separation of different q_i. It constructs actual r_n : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P 3 satisfying:

* every center is the original q_n;
* the WHOLE chart image is contained in {x:P | norm(x)<3 norm(q_n)};
* WHOLE chart images are pairwise disjoint;
* the family of WHOLE chart images is locally finite in P.

No corridors, widths, desired charts, or properness certificates are public inputs. Each returned unchanged RegularRayChart contains the actual openEmbedding and properHalf fields. The first producer constructs corridors from the original radial data; the second constructs each actual chart in its original corridor. The private assembly helper does not replace either producer by a final hypothesis.

`exists_anchored_family` directly populates the existing literal LashofTubeAssembly.AnchoredFlatChartFamily P 3 ℕ. It retains original A.p n=q_n, the same norm bounds, and disjoint/local-finite full domains A.U n. The structure is not redefined.

`infinite_calibration` reuses the preceding source's actual q_n=(n+1)^(-1)e0+(n+1)^(-2)e1 and produced corridors, then constructs infinitely many nonempty actual regular charts with those exact original centers and all four properties.

Both precursor sources have frozen AUTHOR fresh/strict/std3 receipts. Their independent/root acceptance is not inferred from this composition. The current result is a candidate AUTHOR composition pending those separate dispositions and its own review. Original-manifold closed-margin transport is root-owned and is not implemented here. Controlled original-center radialization, prescribed whole holes, S2 and the original Poincare theorem remain separate.
