# TimeClamp / TimeCoverAssembly / ParameterFibers — nonauthor semantic review

Status: complete source reading done; no semantic blocker. Final fresh3/all-owned gate is pending the exact ROOT_ACCEPTED independent FiniteParameterPasting object. This is not yet a final mechanical PASS.

Reviewer geometry_replacement is **not** the mathematical author of the three targets (root). The reviewer authored the old FiniteParameterPasting prerequisite; that authorship is disclosed. It will be reused only through its separately accepted nonauthor objects, not counted as a new independently reviewed source in this three-target gate. No author source or old evidence/cache is modified.

Read completely: TimeClamp.lean,72 lines, SHA caf4a4ed4ef22291e79c85c655f546251ffa6c9806b47f421ade1c8eb35f753d; TimeCoverAssembly.lean,120 lines, SHA f2f2212218f6ffcf58144a2a66d51194ed5273c1117d018dfbf081d497d92410. Every body and all local helper claims were checked against the actual finite-pasting API.

## Exact semantic contract

`LashofTimeCoverAssembly.exists_family_of_open_cover` has arbitrary topological P,X,Y and arbitrary index type ι. It takes:

- an actual source control set C⊂Y, initial open N₀ containing C, and actual open time cover V_i of the native unit interval;
- actual open N_i⊂Y containing C and actual compact support sets K₀,K_i⊂X;
- an actual initial ambient family L:P→Homeomorph(X), jointly continuous both ways and fixed outside K₀;
- actual LOCAL time families A_i:P×V_i→Homeomorph(X), jointly continuous both ways and fixed outside K_i;
- actual reference maps j₀(p,y),j_i(p,y), which may depend on all other parameters and need not agree;
- the original pointwise family f((p,t),y), with only the local equations L_p(j₀(p,y))=f(p,0,y) on N₀ and A_i(p,t)(j_i(p,y))=f(p,t,y) on N_i.

It produces one compact S⊂X and an actual whole-time family R:P×I→Homeomorph(X), jointly continuous forward and inverse, fixed outside S, starting EXACTLY at L_p for every p. It produces one actual open M⊂N₀ containing C on which R_p,t∘j₀ agrees with the SAME original f for all p,t. The optional all-times p₀-identity is proved if the original initial L_p₀ and every local A_i(p₀,t) are id. No ambientextension/image/onto/inverse conclusion for R is supplied as a premise; local A_i are the actual preceding section outputs.

The theorem does not assume f continuous because its conclusion is only pointwise agreement; continuity of the produced R comes from the actual local ambient families and their seam correction. It does not assume P compact: uniform-in-P local time domains are explicit local data, and compactness of the actual cube is used separately to PRODUCE that local data in the next application. It does not claim to have generated those local sections itself or completed the cubical induction.

## Clamp proof: all72 lines

`clamp` is the actual native projIcc retraction into the closed interval [a,b], followed by its actual inclusion into V using hV. Degenerate a=b is allowed. `clamp_eq` uses native projIcc_of_mem to recover the original t exactly for every t∈[a,b]. `extend` precomposes A by this same map, and both joint continuity proofs are genuine composition proofs. `extend_eq` proves the original local family is unaltered on the entire closed segment; support and normalized-parameter identity transfer pointwise. There is no assertion that the original A was already defined on the whole time interval, nor an unproved extension-by-identity step.

## Finite cover proof: all120 lines

The source really invokes native `exists_monotone_Icc_subset_open_cover_unitInterval`. Its cut starts at0, is monotone and is eventually1; hsub supplies an actual cover member containing EACH closed consecutive segment. The chosen idx is then used only through finitely many indices.

The indexing is correct and distinct from an accidental shifted/off-by-one construction:

- B₀(p,t)=L_p is an actual constant-in-time ambient family. Its agreement region t≤cut0 is precisely time0, by hzero and native interval bottom.
- B_(k+1) is A_(idx k) clamped to [cut k,cut(k+1)]. The finite recursion with final index n therefore uses B₀,…,B_n: initial L and exactly the selected local members idx0,…,idx(n−1).
- M=N₀∩⋂_(k:Fin n) N_(idx k). Thus EVERY selected local family used by the recursion has its source neighborhood included in M. No unused infinite intersection is taken, and M remains open and contains C by an actual finite intersection proof.
- The compact support sequence is K₀ followed by exactly the same K_(idx k). finiteSupport at n is its finite union; compactness and fixed complement are proved. K₀ is retained, rather than silently assuming L=id.
- hstart on M proves the initial degenerate piece. For each k<n, extend_eq and hMN give the actual closed-segment reference equation for B_(k+1). The finitePaste_agrees_all consumer uses these exact equations, the actual monotonicity proof and hmax(n) to prove original f agreement for EVERY native time. Duplicate cuts/zero-length segments are harmless. The theorem never needs an unsupplied strict-partition or n>0 premise.
- finitePaste_initial proves R(p,0)=L_p as an equality of entire ambient homeomorphisms, not merely agreement on C. The final identity statement propagates the optional initial/local full-homeomorphism identities through actual clamping and finite recursion.

The actual seam correction in the prerequisite is R_t∘R_s⁻¹∘L_s, so the spatial reference j_i can change without moving the ORIGINAL source M. This is why there is no additional spatial shrinking during each splice. There is exactly one finite spatial intersection after selection, one finite compact union and one finite recursion.

## Direct application and boundaries

For the full Theorem C application, X is the actual ambient Ω after the separately supplied open-subset restriction, Y is the original open spatial source, j₀ is its actual inclusion, and j_i is the original embedding at the local recentering time. At higher parameter dimension j_i may depend on the remaining cube coordinates, which the actual type allows. L is either identity for the normalized initial step or the genuinely constructed initial ambient slice. Common M must then be flattened from an open subset of the original source into an open Ω-neighborhood using the actual open source embedding; this routine adapter is not hidden in this generic theorem.

The current source does not prove the availability of uniform-in-cube open local time domains; that comes from the actual local section, slice extension/normalization, compact-open continuity and compactness of the cube. It does not claim complete TheoremCOpenEuclideanInput, C-to-B, Lashof realization or Poincare. Its assumptions are consistent: take a single cover member allI and any actual continuous compactly supported ambient family, let L be its time0 value and use j_i=j₀; the local equations become the actual family equations, so the source is not vacuous.

## Additional frozen direct consumer: ParameterFibers, all51 lines

Root added ParameterFibers.lean after the initial two-source reading, while preserving the original SOURCE_FREEZE and adding a separate FIBERS_SOURCE_FREEZE. SHA7dca5d0f8e38fe74d94b84e74e382425a0f9b55b064fb185a7cf9296ee1cccb3; complete51-line body read. No semantic blocker.

For arbitrary topological P and X, `ParameterHomeomorph.inverse_parameter` takes an actual total homeomorphism H:P×X≃P×X with forward first-coordinate preservation. It DERIVES first-coordinate preservation of H⁻¹ by applying the original condition to H⁻¹(z) and cancelling H∘H⁻¹. The inverse preservation property is not assumed.

`fiber H hp p` is an actual X-homeomorphism, forward x↦snd(H(p,x)), inverse x↦snd(H⁻¹(p,x)). Left and right inverse are genuine applications of H's whole inverse identities after proving that the intermediate point retains EXACTLY the same p. Both individual continuities follow by the actual fixed-p product map. `continuous_fiber` and `continuous_fiber_symm` are literally snd of the joint H and H⁻¹ maps; they give the uniform parameter-family continuity needed by the time-cover assembly. `fiber_eq_refl` proves equality of homeomorphisms from the actual original forward identity, since the inverse is already forced by the proved homeomorphism structure. No chosen arbitrary inverse, onto certificate or fiber-homeomorphism field is input.

This is precisely the local-to-time-cover adapter for the actual recentered total-homeomorphism output, not an extra global extension premise. The final independent gate will freshly compile TimeClamp, TimeCoverAssembly AND ParameterFibers, and reuse only the separately root-accepted old FiniteParameterPasting proof object.
