# Independent semantic milestone review: original DS187 q-chart Z producer

Verdict: **PASS — EXACT ORIGINAL DS187 PRODUCER CLOSURE**. No concrete semantic defect was found in the actual new proofs. The accepted result is precisely the original DS187 proposition: the whole actual q-chart flow segment stays in the actual rm ball, actual zeta is a positive multiple of the original positive coordinate, and the actual q-frame pullback of the existing native transverse field has the stated explicit transport formula.

This does not prove nonvanishing of the assembled cancellation field, cancellation, Whitney/DET, a global product, or the original Freedman four-dimensional topological Poincare theorem. The original project theorem remains **NOT_COMPLETE**. Human expert review remains **NOT_REVIEWED**.

## Exact scope and evidence policy

The reviewer did not author these new mathematical sources. Both new main files were read in full:

- `native_qchart_z_formula/source/NativeQChartTransport.lean`, successful Transport004 source identity `e2672a3256fe6a3c8ac128a4b45c8e78efb70c195fc7acd08e1b1ac049741482`.
- `native_qchart_z_formula/source/NativeQChartZFormula.lean`, successful Formula003 source identity `1d62c8a7767046960ce04e6536340b24fddc3edb3feed389506c05b25b91c23d`.

The comparison target was the actual frozen `deepseek-4/research/git_deepseek/DS-187-native-qchart-z/source/NativeQChartZTarget.lean`. Its one targeted SHA-256 check equals the supplied identity `1ec9a460370e7ba2a73f21ccf1d7ba7b9c27b1df2a71bcdfc6533d1a76140948`. The recorded import path resolves `NativeQChartZTarget.olean` to that original DS187 directory, with only one matching target module. Neither new main source redefines the target, qChartZ, or qTransportKappa.

The exact existing CP1 checkpoint, the actual mixed DeepSeek/Codex CP2 recovery source, and the actual uniform deformed-segment source were read in full. CP2's candidate identity `881a05b133457ea04aef1845ee7193e29ff01c01` is parent-supplied provenance, not a Git-to-blob claim by this reviewer. Its selected main004 receipt source identity is `9c4443cadc4e99b070408f64b32ddcaa825805577a959ae7b01013b53bf45b1b`. Uniform main003 records `1be5e8240260ac2201f659aefa86a2a1e9c3b37f54f011fe916894a5b77fd170`.

No Lean process, rebuild, old-bank recompile, library/object hash census, Git/state operation, UI operation or new model was performed. Only this scope's `REPORT.md` and `RESULT.json` were written. Existing successful kernel receipts were reused.

## Original statement and absence of hidden terminal premises

The original target (frozen lines 50–84) quantifies the original `D : GradientLikeStrip fiveModel g a b {p,q}`, the original `F : RelativeGradientFlow D`, smooth g, hp/hq, q index 1, positive epsilon, the original quantitative chart bounds and value gap. It retains its explicit c2-in-strip and whole-window regular-domain premises. Its y-domain is exactly `morseNorm 5 y ^ 2 < 3*epsilon` plus membership of the original q-chart point in the actual transverse tube. All three desired assertions are conclusions.

The new terminal theorem `nativeQChartZTarget_proof` (Formula160–190) proves this original proposition directly. The original q-index binder is retained even though the generic helper is stronger and does not need that index specialization. No original premise is weakened or omitted from the proposition, and no new good-pair, hstay, transport, nonzero or successful-domain premise is added.

In the terminal proof:

- `hstay` is produced by the existing original-formula CP1 theorem, rather than introduced by an extra `intro`.
- `morseNorm y < rm_q` follows from `morseNorm y^2 < 3*epsilon` and the original `8*epsilon < rm_q^2`.
- Positive nu, eta and the c1<c2 inequality come from the actual DS184 buffer producer on the same original D/F/g.
- `c2` belongs to the actual open lo/hi window by eta positivity and c1<c2.
- The generic helper's `hi <= g q` premise is derived from `buf.level_right`, namely `c2+eta < g q-rq^2/2`, and square nonnegativity.

The explicit c2-in-strip and regular-domain hypotheses are exactly the already-frozen target's premises, not newly inserted assumptions. CP1, CP2 and CP3 all return conclusions for the same literal canonical formulas.

## Flow, projection and uniform deformation domain

The imported `NativeQChartZ.lean` currently supplies the actual CP1 confinement statements; its actual source has no full target proof to create a circular dependency. The checkpoint (lines 24–54) specializes those statements to the literal DS184 formulas and proves the necessary numerical estimates internally. It does not assume hstay.

CP2's `flow_segment_pi_mem_qChartBall` (88–106) correctly reverses the segment. Since `F.pi c2 x = F.flow (g x-c2) x`, applying `F.flow s` with `s` between 0 and `c2-g x` gives an original-flow time `(g x-c2)+s` between 0 and `g x-c2`. Its proof handles both time signs using the original `F.add`; there is no replacement flow or time reversal in the field definition.

The actual uniform helper `NativeQDeformationSegment.eventually_segment_mem` (35–84) takes the already obtained reversed projection segment. Its open set contains the complete compact closed time interval times `{0}`. It uses continuity of the literal level lift, continuity of the actual q chart only on its legitimate rm-domain, smoothness of the same F.flow, and the generalized tube lemma. The resulting single neighborhood in r controls both the lifted initial coordinate and the entire deformed flow segment. Thus the later differentiations have an eventual identity around zero, rather than pointwise choices of an r-neighborhood depending on time.

In particular, the endpoint `nativeLevelDeformation F hq c2 nu r x` is in the actual q-chart rm ball for every r in that neighborhood. Every chart inverse and Morse normal-form use is justified by the corresponding rm<R/R' bounds and actual source membership. No global chart continuity or boundaryless ambient assumption is used. The common model is the original native capped cylinder translated to `fiveModel` by the existing `fiveCoordinates` adapter.

## Actual product identity and its derivative

The new public `coordinate_product_const` (Transport29–53) reproduces the existing private DS188 generic coordinate-product proof, with explicit DeepSeek/Codex attribution. It is correctly treated as reuse, not new independent geometry. The negative model coordinate derivative is `theta*u` and the positive derivative is `-theta*v`; the product derivative cancels exactly.

`product_invariant_deformation` (172–196) applies the actual `F.hasDerivAt_symm_flow_Icc` to the actual deformed starting point and whole actual segment. It compares the 0 and `c2-g x` endpoints through the same constant-product theorem and actual chart left inverse. `product_w_eq` specializes this to r=0, using the actual `lev_zero` and `G_zero`. `product_deformation_eq` therefore proves for actual coordinates

`u_i(G_r x) * v_j(G_r x) = transverseScale(r) * u_i(x) * v_j(x)`.

The literal scale is

`sqrt(exp(-2*r)*A+2*nu) / sqrt(A+2*nu) * exp(-r)`, where `A=||nativeTransverseZeta F hq c2 x||^2`.

It equals 1 at zero, and its derivative at zero is

`-A/(A+2*nu)-1 = -(2*A+2*nu)/(A+2*nu)`.

This is exactly the negative of the **original target's** `qTransportKappa F hq c2 nu x` (frozen lines 37–42), evaluated at the actual zeta. Nu positivity makes all square-root/denominator operations legitimate. The proof neither replaces A with `||posPart y||^2` nor reverses the sign of kappa.

Formula57–70 obtains the derivative of the actual curve `chi.symm (G_r x)` from `TransverseField.hasDerivAt_G`, applied to the actual inverse-chart derivative of the actual existing native transverse field. Its use of `NormedSpace.fromTangentSpace` preserves the correct Euclidean tangent identification. Differentiating the actual product identity gives exactly `u'_i*v_j+u_i*v'_j = -kappa*u_i*v_j` (71–103), where u',v' are the components of that actual derivative.

## Level derivative, zero case and uniqueness of the actual Z

Formula104–126 differentiates the actual constant-height identity, rather than assuming an orthogonality certificate. On the common r-neighborhood, actual deformed endpoints lie in the q chart and `g(G_r x)=g x`. The actual Morse normal form then makes `||v(r)||^2-||u(r)||^2` the constant `2*(g x-g q)`. Its derivative is zero, giving `inner v v' = inner u u'` with the correct signs and factor two.

The two product/level derivative identities determine the actual Z components after the required degeneracies are handled:

- The original y negative part u is nonzero (Formula139–144), because actual tube membership and derived `hi<=g q` give `g(chi y)<g q`; a zero negative part would contradict the actual Morse normal form.
- If the original positive part v is zero, actual CP2 supplies `zeta=mu*v=0`. The existing actual transverse-field zero-set theorem then gives actual `Z=0`, hence both frame derivative components vanish (127–138). This is proved, not a missing `hv0` input.
- CP2 itself treats the zero positive part honestly: it first derives zero actual zeta from the conserved products and the nonzero actual projected negative part, then chooses mu=1. For the nonzero case it proves a nonvanishing coordinate along the whole actual segment and uses continuity/intermediate value to establish the endpoint sign and hence positive mu. It does not assume positive scaling.

`solve_transport` (Transport57–110) is the pure finite-dimensional reference theorem from `CancelTransverse.lean:226–279`; the reference's `Boundaryless` binder only begins later at line 287. Its coordinate argument proves u',v' are scalar multiples, obtains alpha+beta=-kappa and the norm relation, and solves using the strictly positive denominator `||u||^2+||v||^2`. The zero-v case is explicitly supplied as above. Thus the product constraints and level constraint really determine the actual Z; they are not a stand-in vector satisfying a weaker collection of identities.

Formula145–156 recombines those actual components. The result is exactly the original qChartZ definition, retaining the actual q-chart k/hk and the original literal coefficients.

## Kernel evidence reused and milestone limit

Transport004 and Formula003 have actual exit0 official Lean 4.35.0 receipts and empty logs. Their current sources match their saved compiler snapshots byte-for-byte.

The single new-owned gate `AuditQChartZFormula-001` completed with actual exit0 at `2026-10-21T14:16:05.486629+00:00`. Its current source matches its saved compiler snapshot. I read the actual audit source and successful log: all **13 + 3 = 16** declarations owned by the two new main modules, including private/generated declarations, have transitive axioms only `propext`, `Classical.choice`, `Quot.sound`; owned axioms, unsafe, partial and implementedBy are rejected. The log includes `ACTUAL_FULL_QCHART_Z_ALL_OWNED_STD3_SAFETY_PASS` and the separately typed original-proposition consumer marker `ACTUAL_FULL_QCHART_Z_EXACT_ORIGINAL_TARGET_PROOF`.

The actual prior CP1 main001, CP2 recovery main004/Audit002 and uniform main003/Audit003 receipts inspected are successful. The recorded first import resolution uses the repaired CP2 `NativeQZScale.olean`, the actual uniform `NativeQDeformationSegment.olean`, and the original frozen DS187 target. No independent old-module audit or rebuild was required.

The dependency direction is CP1 -> CP2 -> uniform segment and actual product transport -> actual qChartZ formula -> original target theorem. There is no import/proof cycle, desired-result premise, replacement field or replacement flow. **PASS closes the original DS187 infrastructure producer only. Full cancellation-field nonzero, function/flow cancellation, Whitney/DET and the original theorem remain open.**
