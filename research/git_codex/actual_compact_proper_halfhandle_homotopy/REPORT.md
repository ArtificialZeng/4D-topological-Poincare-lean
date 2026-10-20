# Actual compact support and proper relative halfhandle collapse

Task CX-ACTUAL-COMPACT-PROPER-HALFHANDLE-HOMOTOPY. Codex authors the actual support and specialization; DeepSeek DS149 independently owns the generic compact-support properness lemma. Original DS148 import-only WIP is preserved, not edited or taken as a proved result.

Status: AUTHOR COMPILED and frozen ready for root Git, not independently accepted as a major mathematical milestone. ActualCompactHalfhandleSupport-003 and ActualProperHalfhandleHomotopy-001 both compile on official Lean 4.35.0. The support log is empty; the proper module has one non-mathematical unused-binder lint warning, retained honestly without re-running an unchanged proof just for cosmetic cleanup.

The only geometric input is ANY same `F : FiniteSmoothRetainedFamily R m ...` from DS141. The target is the exact SAME `Enlarged F` (literal DS140 Aplus subtype), and the map is the exact SAME DS146 `actualCollapse F : C(I × Enlarged F, Enlarged F)`.

`actualSupport F` is literally the finite union, over Sum Ib Jt, of the ranges of `gluedBranchPoint F s` on ENTIRE actual whole domains. Compactness is internally derived from the actual whole branch closed embeddings/continuity, compact whole domains and finite indices. It does not assume compactness of the old tail or any desired support certificate.

`actualCollapse_eq_self_outside` uses the genuine gluing homeomorphism and its old-or-whole representatives: an actual point outside all actual branch images cannot have a whole-branch representative, so the already-proved SAME old-tail fixing law applies. This works uniformly for all times. `actualCollapse_maps_support` uses the SAME DS146 branch formula and the actual model collapse value to keep each branch within its own actual whole image.

`actualCollapse_preimage_subset C` proves the actual uniform bound H⁻¹(C) ⊆ univ_I × (K_F ∪ C), even without compactness of C. No properness certificate is assumed.

Actual target local compactness is derived from existing native capped-W local compactness and F.isClosed. The pinned Mathlib compact-preimage criterion requires `CompactlyCoherentSpace` (rather than an uninspected class name); this class is derived internally from the actual local compactness. T2 is inherited from the actual W subtype. No extra LC/CG/coherence hypothesis is added to the final geometric interface.

The fixed DS149 candidate 5463465fea6addef87d061893969e04ff39eddcc is genuinely consumed by `ActualProperHalfhandleHomotopy`: its generic supported_homotopy_isCompact_preimage, supported_homotopy_isProperMap and supported_homotopy_fixedTime_isProperMap are instantiated with SAME actualCollapse, SAME internally constructed actualSupport, its actual compactness and fixing law. The generic lemmas were not re-proved here.

The resulting actual declarations prove:

* actualCollapse_isCompact_preimage: the inverse image of EVERY compact actual C ⊆ Enlarged F under the FULL I×Enlarged map is compact;
* actualCollapse_isProperMap: the SAME full jointly continuous map is a genuine Mathlib IsProperMap;
* actualCollapse_fixedTime_isProperMap: EVERY fixed-time actual collapse map is proper, including time one;
* exists_actual_compact_proper_relative_collapse: the actual internally constructed compact K, outside-K fixing, K-invariance, full properness/compact-preimage and fixed-time properness, together with DS146's start identity, actual relative-core fixing and time-one landing laws, all on SAME F/map/actual spaces.

Only ANY same selected F is a geometric input. No new support, properness, target local compactness/coherence, compact old-tail, chosen deformation or desired inverse is added as a terminal hypothesis. The relative core is the old tail plus the actual physical traces, not all ambient W.

ONE Audit-001 covers ALL16 owned declarations (modules 12/4), including generated auxiliaries, plus ten exact #print axioms checks. Every transitive axiom set is contained in propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial and implementedBy are rejected. No dependency primary was rebuilt.

The exact fixed dependencies include DS146=36b69518ebf44922b58845dc15a75c6a0783e5e3, its source-integrated L2 alias 530d1655ee56dee1e1fe0009adeffba9825b7ea9, and generic DS149=5463465fea6addef87d061893969e04ff39eddcc.

No rounded boundary/manifold, relative handle exchange, global pi0, cancellation, DET, product or original Poincare completion claim. Root owns the guarded commit and substantive semantic review. Exact files are in host-files.txt; no Git/Engine or old proof was changed.
