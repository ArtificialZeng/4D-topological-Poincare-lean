# Independent semantic milestone review: whole p-ball literal formula nonzero

Verdict: **PASS — WHOLE p-BALL LITERAL pChartCancellationModel NONZERO**. No concrete semantic defect was found. The actual proof establishes `PBallNonzero.nativePBallNonzeroTarget_holds`, with exactly the fixed target's explicit Hausdorff binder and without weakening the whole-ball conclusion.

The accepted conclusion is the literal vector expression `pChartCancellationModel C k y != 0` for every `morseNorm 5 y ^ 2 < 3*epsilon`. The candidate does **not** prove an ambient assembled-field S theorem or connect that model to S by an ambient pullback identity. Whole-field nonzero, cancellation, Whitney/DET, a global product and the original Freedman four-dimensional topological Poincare theorem remain **OPEN / NOT_COMPLETE**. Human expert review: **NOT_REVIEWED**.

## Scope and fixed statement

The reviewer did not author the candidate. I read `NativePBallNonzeroTarget.lean` (81 lines), the entire actual `NativePBallNonzero.lean` proof (682 lines), `build/RECEIPT-NPBN.md`, the actual `GateNPBN.lean` and successful gate log. I also read only the referenced supplier portions necessary to check the sheet/entry/radial transport, two-arm classification/confinement, inverse-frame derivative, actual axis inclusion and model algebra calls. The relevant reference comparison is `CancelField.lean:1603–1787`, with its axis/level helpers in 760–975 and the explicit scalar/vector lemmas called by the new proof.

Parent-supplied identities are proof commit `3d06fd3f05c019ba4a9956aba0c8b9421896524a`, receipt commit `3ff098caabff802e710fff127954af404c3ded88`, and handoff `75838859f`. No independent Git-to-blob claim is made. There were no Git/state/UI operations, Lean builds, old-bank rebuilds or library/object hash censuses. Only this review's REPORT and RESULT files were written.

The author target is byte-identical to the fixed root specification `codex/research/git_codex/native_pball_nonzero_spec/source/NativePBallNonzeroTarget.lean`. Its input type (target lines 67–77) is the original actual D/F/g context, original smoothness, hp/hq, positive epsilon, quantitative chart-radius bounds and critical-value gap, followed by the **already-produced** canonical C and actual full constants k. The only y restriction is the original squared-norm ball. There is no haxis, hlevel, lambda positivity, desired nonzero, chart-stay or successful support premise.

The literal model (target 33–62) retains the same original p chart, D/F, actual native zeta and actual p-frame derivative `pChartZ`. It uses the canonical annuli, C.e1, C.sigma, actual k.delta/k.tau, actual inner/outer plateau formulas and literal lambda. Its conditional middle term is present exactly on C.data's actual oriented tube. It is not a replacement ambient vector field.

## Same-data numerical and regular-band prerequisites

The terminal proof (493–579) actually calls DS184's producer on the same D/F/g/epsilon and original hypotheses. C's gamma/nu/lo/hi equations identify all levels with that producer; bufferEta is the literal min/2 formula. The proof derives the entire actual regular band, critical-ball avoidance, nu<epsilon, c1<c2, and both c1/c2 window memberships. It derives `nu-eta>0` and hence positive lambda; no successful numeric certificate is added.

The radius implication `norm^2<3*epsilon -> norm<rm_p` uses original `8*epsilon<rm_p^2`, so all original p-chart/normal-form uses lie in their valid domain. The pure index-zero model is correctly `-(theta*y)`, the p bump amplitude m is positive, and its uniform `theta*norm<m` bound is supplied with the correct `m=3/rp+3/rq+1` and positive rp/rq. The derived sqrt annuli satisfy the reference squared-radius relations and strict ordering.

The interval used in the two-arm level proof, `[g q-epsilon, g q-nu]`, is genuinely inside the original strip and the actual DS184 avoidance band. Its bounds are numeric consequences of the original value gap, canonical gamma/nu inequalities and positive eta (536–539), not an extra regularity assumption on the desired branch.

## CP1: actual zero-zeta axis and level, derived internally

`pb_pi_of_zeta_zero` (234–241) calls the actual `w_eq_sheet_zeta` theorem with the same selected signed arm, q index 1, nu and regular domain. Actual zeta=0 gives the actual sheet value `u0` via `sheet_zero`; `tube_w_spec` then yields `F.pi c2 x = chi_q u0`. The orientation is essential and is supplied by actual tube membership and C.sigma_forward. The proof does not choose the other sheet silently.

`pb_axis_of_pi` (246–305) uses that same projection identity together with **the same C.data.entry** to place the point and actual base `y0` on the same F orbit. The two height-order cases both reduce to positive-time actual index-zero radial flow. The actual `flow_eq_chart_smul` supplier derives a positive radial scale from the actual flow ray plus the actual target height; chart injectivity is used only at rm-valid coordinates. Positive scales and norm normalization give `y = norm(y) * axis`, with no antipodal ambiguity or assumed axis identification.

`pb_level_le_of_pi` (313–418) genuinely proves `g(chi_p y) <= g q-epsilon`:

- It constructs both actual q arms at level `g q-epsilon`, verifies their norms are below rm_q, and flows each for the negative time `nu-epsilon`.
- The actual negative-time `flow_mem_of_posPart_eq_zero` gives confinement and zero positive part. Actual unit-level transport along the supplied avoidance interval proves the endpoints lie on the nu left model sphere.
- The starting arms are distinct. Injectivity of the actual F flow and local q-chart injectivity make the endpoint coordinates distinct. The actual q-index-1 left sphere has exactly the two actual arm points; therefore one endpoint must equal the selected u0. No particular sign-preservation shortcut or desired arm-surjectivity assumption is used.
- If the p point had height above `g q-epsilon`, its actual orbit identity would express it as a nonpositive-time flow of that selected epsilon arm. Actual backward confinement would place it in the q-chart image while its original coordinate places it in the p-chart image. `D.disjoint` gives the contradiction.

The signs are consistent: `nu<epsilon`, backward time is `nu-epsilon`, and the final time from the epsilon arm to the hypothetical high p point is `g q-epsilon-g x<0`. All chart injections/confinements use the original charts and actual F, not reference replacements.

In the terminal oriented-tube/zeta-zero branch (591–624), these internally derived axis and level results give beta_p=beta_m=1, actual Z=0, and `psi_p+psi_m=1`. The last identity uses the proved height upper bound and the actual annulus square identities. The remaining vector is a strictly positive scalar multiple of the nonzero unit axis by `axis_ineq_p`. Thus it proves the literal original branch, not a reduced expression missing the middle term.

## Oriented tube with nonzero zeta

The actual transverse-field zero-set theorem turns zeta!=0 into actual Z!=0 (625–628). `pb_chart_mfderiv_symm_apply` (190–203) proves that the actual chart and inverse-chart manifold derivatives compose to identity on the relevant tangent space. Therefore `pb_chartZ_ne_zero` validly obtains nonzero actual pChartZ; it does not assume frame injectivity or identify a tangent vector with unrelated coordinates. Actual `pChartZ_orth` gives dot(y,Zp)=0 with the same original F and frame.

The generic algebra `pb_tube_formula_ne` (123–186) covers all cases:

- With zero perpendicular defect and negative axial coordinate, orthogonality gives dot(e,Zp)=0. Applying dot(Zp,-) to a hypothetical zero forces the outer middle coefficient Bc=0, since lambda>0 and Zp!=0. The internally established support nesting forces the inner middle coefficient Cm=0. Applying dot(e,-) then contradicts positive theta and nonnegative bump amplitude.
- A positive axial coordinate cannot coexist with zeta!=0. The actual `pb_pi_of_axis_band` (423–486) proves projection to the same selected arm over the **whole actual band**, in both height orders relative to y0. It uses original regular-band level transport and actual radial uniqueness, followed by the same entry identity. Thus the argument covers more than the annulus and is not an assumed successful positive-axis lemma.
- With positive perpendicular defect, the actual axial-defect derivative kills the radial model terms and is strictly negative on e. If Bc!=0, the cut support implies `0<||zeta||<deltaPrime`, so actual `k.hdB` applies. `pb_defect_eq` matches the model defect operator with that actual differential, and C.e1_eq matches its axis. Nonnegative amplitudes force both A and Bc to zero; the proved cutoff/plateau nesting gives Cm=0. The remaining nonzero radial model yields the contradiction.

The support implication `Bc=0 -> Cm=0` is actually proved from nested cuts and the exact inner/outer plateaus (636–645). In particular the proof does not use a defect sign outside its supplied small-zeta domain.

## Outside the actual oriented tube

The whole exterior branch (659–680) preserves the exact condition in the target's `if`. With psi_p=1 it uses the existing pure p-bump/model nonzero theorem. Otherwise the norm is strictly above rhoA. At or above rhoB, psi_p=0 and only the nonzero radial model remains. In the remaining annulus, a hypothetical zero of model plus bump forces `y=norm(y)*e1` with a nonnegative scalar, using positive theta and nonnegative amplitude.

That actual positive-axis annulus is inside the actual oriented tube by `C.data.axis_mem_orientedConeDomain`. I inspected this supplier's actual proof: it uses the actual pi/coordinate/zero-zeta identities on the annulus and C.sigma_forward, with only positive deltaPrime. It is not a supplied conclusion about p-ball nonzero, nor an assumption that the exterior point lies in the tube. The resulting membership contradicts precisely the branch hypothesis.

These cases include y=0, the inner region, annulus boundaries and the rest of the entire open ball. No positivity or tube-membership restriction on y is added to the final target.

## Kernel evidence reused and limits

The existing target001, main002 and GateNPBN001 JSON receipts have actual exit0 official Lean 4.35.0 results. Main002 has an empty log. Targeted comparisons of the current three source files with the source SHA-256 values in their own successful receipts all match:

- target: `afab650633bfbad80d7131805d221c3320fa179c0046e7201a84026f45985b51`;
- proof: `a6f02967d22fba068a1846fafed44d2fff3437de4ea87295e6b3230b65ee70ae`;
- gate: `e92273f115d6958668fe06086cbfc351ade45d6bf21d80b1b56865e573799efd`.

The actual gate audits all **19** declarations in the proof module and **8** in the unchanged specification, including private/generated declarations: **27** total. It rejects owned axioms, unsafe, partial, implementedBy and transitive axioms outside `propext`, `Classical.choice`, `Quot.sound`. The actual log prints the terminal theorem type and std3 axiom list, and the successful gate contains the separately typed exact-target example with the original T2 binder. No new compilation or broad provenance census was performed by this review.

There is no circular nonzero supplier or hidden axis/level/nonzero premise in the reviewed chain. The imported successful hdB and cone infrastructure is used only through its stated actual conclusions; CP1 and the branch conditions needed to consume it are proved here. **This PASS is for the whole literal p-chart model only. The ambient S connection and all whole-field/cancellation/topological conclusions require their separate real proofs.**
