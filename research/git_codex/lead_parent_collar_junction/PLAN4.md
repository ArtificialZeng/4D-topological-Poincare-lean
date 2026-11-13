# PLAN4 — audit of arbitrarily small uniform junction scale (2026-11-14)

Authority: new lead allocation, prior gate AcceptPCollJunctionUniform f3be5c5ee (lead provided). Writes only in the allocated scope. No agents/network/Git mutation/configuration edits. Strikes count OFFICIAL builds only. Existing accepted source, failed candidates and staged objects are preserved.

## Verdict before packet coding

No genuine fixed positive LOWER bound on junction eta was found. There are positivity requirements eta>0 and W>0, relative geometric comparisons, and intermediate inverse powers; none imposes eta>=a positive constant independent of eta/profile. The potentially dangerous ratios are cancelled as detailed below. The conclusion is NOT that an unchanged old profile can be used at every smaller eta: the NEW profile must satisfy kappa<=c*NEW eta, exactly as the frozen statement requires.

The old implementation already selected eta<=1/1024<0.0092, but its public existential type did not expose arbitrary smallness. We will reinstantiate the fixed-scale packet proof rather than claim that maps at different eta coincide: jCut and hence jLocalR2 actually change with eta.

## Construction

Keep a,C,p,B,Ke,Kc,epsilon,cs,c,r_false,r_true,r exactly as PCJTransfer3. All are selected before profiles and both junctions. Let oldEta=min(r/8,pcjEta), newEta=min(oldEta,eta1), with eta1>0.

* newEta>0; newEta<=eta1 by min_le_right.
* newEta<=oldEta<=pcjEta=1/1024<=1/32 and newEta<=r/8; 2*newEta<r still follows from r>0.
* kappa<=c*newEta and c<=1 imply kappa<=newEta. Both coordinate box widths shrink with newEta; W<=abs(Im x)+kappa<2*newEta<r.
* Cutoff cost: (W-D)*norm(dphi)<=kappa*2B/newEta<=2Bc.
* Active cutoff/cone overlap: newEta<=W, so 0<=u-t<=(kappa/newEta)<=c. Mismatch <=c*(a+2)*jB<=1/16.
* Full weight derivative O(1/W) times collar-difference/addback errors O(W) gives constants independent of newEta. Other constants and the p/16 actual coercivity budget remain unchanged.

PCJSmall4 will copy only the packet construction that fixes eta internally (and add the public eta<=eta1 conjunct). Every general-scale lemma is reused. The generic private strip identity in PCJTransfer3 has a compiled internal name; it will be referenced directly, source/object bound by the audit, not re-proved or aliased. No accepted source is modified.

PCJJunctionSmall4 will repeat the already proved integration/closed-parent/injectivity/invertibility/IFT consumer at the NEW packet's eta and prove the exact A2 frozen junctionSmallTarget. The consistency corollary uses the frozen junctionUniformTarget_of_junctionSmall.

## Top packet line audit

PCJTransfer3.lean:71 chooses the only fixed eta. Lines 72-74 require positivity and UPPER bounds eta<=1/32,2eta<r. Lines 77-89 use kappa<=c*eta and the two box coordinate upper bounds. Lines 96-113 instantiate smoothness and general local error estimates at that eta. Lines 121-122 /149 use the general weight/cutoff formula. Lines 185-217 concern cutoff addback: the only ratios are kappa/eta<=c and eta<=W in active overlap. Lines 238-245 cancel W from derivative*jump products. Remaining scalar budget (lines 249-289) is eta-free. No eta>=fixed-epsilon or eta>=delta constraint occurs.

## External geometry/calculus boundary

The complete owned dependency inventory below has 81 reachable declarations (including the packet and the private strip formula). External non-owned callees were checked at their interfaces:

* JunctionBlend.soft_estimates chooses an auxiliary compact-slice radius r_out>0, independent of this eta and profile; it is used only with norm(x-tau)<r_out. It imposes an upper neighborhood condition. The NEW H estimate is pcj_local_uniform2, not the old local derivative estimate applied to a changed map.
* JunctionFormula.cda_jBase / cda_jLocal / cda_jOut: goodL/goodB chart membership. The fixed r supplied before eta controls these conditions; smaller eta/width stays in the same neighborhood. Slice derivative identities fderiv_jLocal_eq_LA, LA_apply/LB_apply, slice_diff_zero have no junction-scale input.
* JunctionDeriv.jBase_tau has |2*jRL*X|<gap/2: an UPPER displacement condition. In the negative case the review's cap about 0.0092 is not a lower bound. Our min retains the previous 1/1024 upper cap and adds eta1.
* cda_sqrt_sum', cda_collarRadius1'/2', cda_smoothWeight, cda_complexMk and ordinary Frechet chain rules require the displayed nonzero radicands/width or chart hypotheses, not a fixed eta floor. W>0 is derived pointwise; it may tend to zero and is never bounded below by a fixed number in the transfer.
* smoothTransition has fixed global derivative bound jB and flat ends. Its cutoff derivative alone grows like 1/eta (higher derivatives need not be uniformly bounded either). The target is C-infinity for each eta>0, not uniform C-k estimates; the only quantitative cutoff derivative used is multiplied by W-D and cancelled above.
* Model coercivity uses only a>=1/2, 0<=t,u<=1, finite jB and the dimensionless mismatch budget. Generic ordered-field, norm, compactness, continuity and mean-value lemmas are scale-polymorphic and use only their explicitly supplied positivity/neighborhood assumptions.
* Final consumers pcj_strong_mono_interior, pcj_strong_mono_closed, pcj_inj_of_coercive, pcj_inv_of_coercive, pcj_open_image accept arbitrary box parameters. They do not impose a lower eta bound. Negative box convexity and shifting use the positive gap eta-|Im x| at each point, which exists for every positive eta.

## Complete reachable PCJ declaration inventory

Each entry records declaration start and ALL source lines containing the junction eta symbol. Empty eta list means no direct junction-scale parameter/use; calls still follow this same dependency inventory. Full call edges and literal line text are retained in dev/probe/scale4_dependencies.json. Source hashes will be bound in the final audit.

| Declaration | Source | eta lines | Classification |
|---|---|---|---|
| `pcj_jCut_core` | source/PCJCutoff.lean:11 | 11,13,14 | RELATIVE UPPER: eta>0 and |X|<=eta/2 give phi=1. No absolute positive floor. |
| `pcj_contDiff_jCut` | source/PCJCutoff.lean:18 | 18,23,24,26,28,31 | POSITIVITY ONLY: eta>0; the local constant neighborhood at X=0 has radius eta/2>0 for each fixed eta. It may shrink. No uniform higher-derivative bound is claimed. |
| `pcj_contDiff_profile_norm` | source/PCJCutoff.lean:33 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cda_regDepth` | source/PCJCutoff.lean:49 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cda_jWeightR` | source/PCJCutoff.lean:62 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cutoff_bound` | source/PCJCutoffBounds.lean:11 | 11,12,21,25,26,27,28,29,36,38,39,40,41,43,44 | POTENTIAL SINGULAR FACTOR 2B/eta (11-12), eta>0 only. It is NOT used alone to demand an absolute bound as eta->0; pcj_cutoff_cost multiplies by W-D<=kappa. |
| `pcj_cutoff_cost` | source/PCJCutoffBounds.lean:47 | 47,48,49,50,52,58,60,61,62,63,65,68,70,72 | SCALE-RELATIVE / CANCELLED: kappa<=c*eta (49) and eta>0 give kappa*(2B/eta)<=2Bc (56-58). No fixed eta lower bound. |
| `pcj_depth_remainder2` | source/PCJDepthControl2.lean:11 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_depth_deriv_bound2` | source/PCJDepthControl2.lean:33 | 33,34 | BOX PARAMETER ONLY: eta describes membership; derivative <=(1+L)*norm(v), no size restriction on eta. |
| `pcjProfileLift2` | source/PCJDepthControl2.lean:50 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_fderiv_depth` | source/PCJDepthDeriv.lean:11 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_fderiv_blend` | source/PCJDeriv.lean:11 | 11,12,15,16,17,18,19 | POSITIVITY ONLY eta>0 plus general goodL/goodB and W>0; exact Frechet chain rule, no fixed scale. |
| `pcjLowering` | source/PCJDeriv.lean:25 | 25,26 | ALGEBRAIC: phi(eta,X)*(W-D). The potentially singular cutoff derivative is controlled by the previous cost theorem. |
| `pcj_fderiv_lowering` | source/PCJDeriv.lean:28 | 28,29,31,32,35,36,37,44 | POSITIVITY ONLY eta>0 for smooth cutoff; exact full product derivative includes both dphi and dW. Bounds supplied elsewhere cancel eta. |
| `pcjEta` | source/PCJDomain.lean:12 | none | INDEPENDENT FIXED CAP: pcjEta=1/1024. This is an UPPER cap on selected eta, not a lower bound. |
| `pcjC` | source/PCJDomain.lean:14 | none | INDEPENDENT FINITE CONSTANT 1/1024; bounds c, not a lower bound on eta. |
| `pcj_constants` | source/PCJDomain.lean:16 | none | NUMERICAL CONSTANT CHECK: pcjEta=1/1024<0.009 and <=1/32; positivity of the CAP is used to choose a positive min. No eta>=pcjEta assumption. |
| `pcj_regDepth_nonneg` | source/PCJDomain.lean:25 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_depth_le` | source/PCJDomain.lean:28 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_regDepth_pos` | source/PCJDomain.lean:33 | 34 | BOX PARAMETER ONLY: W>0 follows from Im x<0 OR delta<norm(zeta). No uniform positive lower bound on W. |
| `pcj_depth_ratio` | source/PCJDomain.lean:42 | 43 | BOX PARAMETER ONLY: 0<=D/W<=1 from W>=D and W>0. Scale-free. |
| `pcjJetB2` | source/PCJJointTaylor2.lean:10 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_local_jet_slice2` | source/PCJJointTaylor2.lean:13 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_jet_difference2` | source/PCJJointTaylor2.lean:21 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_joint_taylor2` | source/PCJJointTaylor2.lean:31 | none | NO JUNCTION eta INPUT: independent true depth/width Taylor estimate <=2epsilon*max(norm(x-tau),|W|). Active-cone scaling gives O(epsilon*W). |
| `pcjJetReg2` | source/PCJLocalJet2.lean:11 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjJetReg2_apply` | source/PCJLocalJet2.lean:18 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjJetDelta2` | source/PCJLocalJet2.lean:24 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjLocalJet2` | source/PCJLocalJet2.lean:28 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_local_jet_identity2` | source/PCJLocalJet2.lean:33 | 33,34,36 | IDENTITY FOR EVERY eta: no positivity/size hypothesis. Independent-depth jet plus cutoff addback. |
| `pcj_cda_local_jet2` | source/PCJLocalJet2.lean:44 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjJetNormal2` | source/PCJLocalSlice2.lean:10 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjJetNormal2_apply` | source/PCJLocalSlice2.lean:16 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjJetA2` | source/PCJLocalSlice2.lean:21 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjJetA2_apply` | source/PCJLocalSlice2.lean:24 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_local_jet_decompose2` | source/PCJLocalSlice2.lean:33 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_delta_slice_deriv2` | source/PCJLocalSlice2.lean:41 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_local_slice_deriv2` | source/PCJLocalSlice2.lean:65 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_local_substitution2` | source/PCJLocalSubstitution2.lean:11 | 11,12,13 | IDENTITY FOR EVERY eta: no positivity/size hypothesis. |
| `pcj_fderiv_local_substitution2` | source/PCJLocalSubstitution2.lean:20 | 20,21,23,27,39,40,41,48 | POSITIVITY ONLY eta>0; exact profile composition. No magnitude bound imposed on eta. |
| `pcjLocalD2` | source/PCJLocalSubstitution2.lean:52 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_local_error_identity2` | source/PCJLocalSubstitution2.lean:57 | 57,58,60,63,66,67,68 | POSITIVITY ONLY eta>0; exact derivative-error decomposition. |
| `pcj_local_error_bound2` | source/PCJLocalSubstitution2.lean:73 | 73,74,75,78,80,84,85,87,88,92,95,98,99,107,111,112 | SCALE-RELATIVE INPUT kappa<=c*eta, eta>0; final error (epsilon*(1+L)+L+2Bc)*norm(v) has NO eta dependence. |
| `pcjJetGood2` | source/PCJLocalUniform2.lean:10 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_isOpen_jetGood2` | source/PCJLocalUniform2.lean:13 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cdo_jet2` | source/PCJLocalUniform2.lean:16 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_local_uniform2` | source/PCJLocalUniform2.lean:21 | none | INDEPENDENT POSITIVE NEIGHBORHOOD r from compactness; no junction eta input. Smaller eta keeps points inside this fixed r. |
| `pcj_joint_uniform2` | source/PCJLocalUniform2.lean:67 | none | INDEPENDENT NEIGHBORHOOD r=min(r_local,r_out)>0; eta only needs 2eta<r later. Does not fix a lower junction scale. |
| `pcj_L_nonneg` | source/PCJLowerBounds.lean:10 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_norm_fderiv_profile` | source/PCJLowerBounds.lean:15 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_lam_ratio` | source/PCJLowerBounds.lean:27 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_effective_ratio` | source/PCJLowerBounds.lean:67 | 67,68,69,70,72,73 | BOX-RELATIVE: eta appears only in the box and cutoff; t,u in [0,1] at any parent-side point. No lower bound. |
| `pcjSlope` | source/PCJModel.lean:12 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_slope_le` | source/PCJModel.lean:28 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjCr` | source/PCJModelPair.lean:10 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cr_bound` | source/PCJModelPair.lean:14 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjModelD` | source/PCJModelPair.lean:45 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_model_coercive` | source/PCJModelPair.lean:50 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_profile_nonneg` | source/PCJRegBounds.lean:10 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_kappa_nonneg` | source/PCJRegBounds.lean:16 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_regDepth_le` | source/PCJRegBounds.lean:19 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjRegPoint` | source/PCJRegBounds.lean:33 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cda_regPoint` | source/PCJRegBounds.lean:36 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_jBase_regPoint` | source/PCJSmooth.lean:11 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cda_jLocalR` | source/PCJSmooth.lean:17 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_cda_jLocalR2` | source/PCJSmooth.lean:50 | 50,51,53,55,56 | POSITIVITY ONLY eta>0 for global smoothness of jCut; other hypotheses goodL,W>0 do not introduce eta floors. |
| `pcj_cda_jPolarR2` | source/PCJSmooth.lean:64 | 64,65,67,68 | POSITIVITY ONLY eta>0 and general geometric goodL/goodB,W>0. No hidden lower bound. |
| `pcjConeY2` | source/PCJStripBounds2.lean:10 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjDepthT2` | source/PCJStripBounds2.lean:13 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcjCutoffT2` | source/PCJStripBounds2.lean:16 | 16,17 | ALGEBRAIC eta parameter only through phi=jCut eta X; u=1-phi*(1-t). No lower scale assumption. |
| `pcj_active_width2` | source/PCJStripBounds2.lean:20 | 20,21,22,23,26,28 | RELATIVE UPPER ON eta: if phi!=1 and stD(y)!=0, eta/2<|X| and 2|X|<=W imply eta<=W (20-39). W is variable, not a fixed positive floor. This is the condition used to cancel ratios. |
| `pcj_active_ratio_gap2` | source/PCJStripBounds2.lean:42 | 42,43,44,45,46,47,49,51,52,56,62,64,65,66,67 | CONTROLLED RATIO: 0<=u-t<=(kappa/eta) (45-46), with eta<=W and W-D<=kappa (49-64). Later kappa/eta<=c. Not a divergent final estimate. |
| `pcj_strip_mismatch2` | source/PCJStripBounds2.lean:76 | 77,78,79,81,88,89,96,108 | CONTROLLED RATIO: global error <=(kappa/eta)*(A+2)*jB (80-81). Flat branches have zero mismatch; active branch uses the preceding gap. |
| `pcj_exists_strip_threshold2` | source/PCJStripModel2.lean:11 | none | NO eta INPUT: selects c threshold from a,jB; remains unchanged for all eta1. |
| `pcj_strip_budget2` | source/PCJStripModel2.lean:27 | 28,29,30,31,36,37 | SCALE-RELATIVE INPUT kappa<=c*eta (29); divide only with eta>0, final mismatch<=1/16 independent of eta. |
| `pcjStripD2` | source/PCJStripModel2.lean:41 | none | ETA-FREE: no direct junction eta parameter; algebra, profile, independent-depth jet, slice derivative, regularization or model estimate. Dependencies are audited separately in this inventory. |
| `pcj_strip_coercive2` | source/PCJStripModel2.lean:47 | none | NO eta INPUT: dimensionless model, t,u,y and mismatch bound; uniform p/8 margin. |
| `pcj_strip_formula3` | source/PCJTransfer3.lean:10 | 10,12,13,15 | GENERIC ALGEBRAIC IDENTITY for arbitrary eta, requiring W>0 only. Private compiled helper will be reused by its exact internal name rather than duplicating this general proof. |
| `pcj_actual_uniform_packet3` | source/PCJTransfer3.lean:24 | 25,27,28,29,30,71,72,73,74,75,77,78,89,96,98,105,109,112,113,121,122,149,151,185,196,197,204,212,217,250,252,256,281,284,289 | FIXED CHOICE / UPPER: lines 71-74 choose eta=min(r/8,pcjEta), require eta<=1/32 and 2eta<r; replace by min(old choice,eta1). Lines 77-89 use kappa<=c*eta and box upper bounds. Remaining eta uses instantiate the general lemmas below. |
| `pcj_weight_deriv2` | source/PCJWeight2.lean:10 | none | NO eta INPUT: exact weight derivative has W denominators, W>0; uses no fixed positive W floor. |
| `pcj_weight_deriv_bound2` | source/PCJWeight2.lean:41 | 41,42 | BOX PARAMETER ONLY; bound jB/W*(3+L)*norm(v). Potential W^-1 is cancelled by jump remainder O(W) in packet lines 238-245, not by W>=a fixed positive number. |

## Literal eta-use ledger

### pcj_jCut_core

- source/PCJCutoff.lean:11: `theorem pcj_jCut_core {η X : ℝ} (hη : 0 < η) (hX : |X| ≤ η / 2) : jCut η X = 1 := by`
- source/PCJCutoff.lean:13: `change 1 ≤ 2 - 2 * |X| / η`
- source/PCJCutoff.lean:14: `have hd : 2 * |X| / η ≤ 1 := (div_le_one hη).2 (by linarith)`

### pcj_contDiff_jCut

- source/PCJCutoff.lean:18: `theorem pcj_contDiff_jCut {η : ℝ} (hη : 0 < η) : ContDiff ℝ ∞ (jCut η) := by`
- source/PCJCutoff.lean:23: `have he : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 0] jCut η := by`
- source/PCJCutoff.lean:24: `have hn : {x : ℝ | |x| < η / 2} ∈ 𝓝 (0 : ℝ) := by`
- source/PCJCutoff.lean:26: `simpa using half_pos hη`
- source/PCJCutoff.lean:28: `exact (pcj_jCut_core hη hx.le).symm`
- source/PCJCutoff.lean:31: `(contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_id.abs hX)).div_const η))`

### pcj_cutoff_bound

- source/PCJCutoffBounds.lean:11: `theorem pcj_cutoff_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (η : ℝ), 0 < η → ∀ (j : Bool) (q : ℂ × ℂ),`
- source/PCJCutoffBounds.lean:12: `‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η := by`
- source/PCJCutoffBounds.lean:21: `intro η hη j q`
- source/PCJCutoffBounds.lean:25: `have harg : |(2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η)| ≤`
- source/PCJCutoffBounds.lean:26: `(2 / η) * ‖p - q‖ := by`
- source/PCJCutoffBounds.lean:27: `have he : (2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η) =`
- source/PCJCutoffBounds.lean:28: `(2 / η) * (|q.1.re - jTau j| - |p.1.re - jTau j|) := by ring`
- source/PCJCutoffBounds.lean:29: `rw [he, abs_mul, abs_of_pos (div_pos (by norm_num) hη)]`
- source/PCJCutoffBounds.lean:36: `change |jCut η (p.1.re - jTau j) - jCut η (q.1.re - jTau j)| ≤ _`
- source/PCJCutoffBounds.lean:38: `_ ≤ B * |(2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η)| := by`
- source/PCJCutoffBounds.lean:39: `have ht := hlip.dist_le_mul (2 - 2 * |p.1.re - jTau j| / η) (2 - 2 * |q.1.re - jTau j| / η)`
- source/PCJCutoffBounds.lean:40: `change |jCut η (p.1.re - jTau j) - jCut η (q.1.re - jTau j)| ≤`
- source/PCJCutoffBounds.lean:41: `B * |(2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η)| at ht`
- source/PCJCutoffBounds.lean:43: `_ ≤ B * ((2 / η) * ‖p - q‖) := mul_le_mul_of_nonneg_left harg hB`
- source/PCJCutoffBounds.lean:44: `_ = (2 * B / η) * ‖p - q‖ := by ring`

### pcj_cutoff_cost

- source/PCJCutoffBounds.lean:47: `theorem pcj_cutoff_cost {lam : ℝ → ℝ} {δ L κ η c B : ℝ}`
- source/PCJCutoffBounds.lean:48: `(hp : IsProfile lam δ L κ) (hη : 0 < η) (hB : 0 ≤ B)`
- source/PCJCutoffBounds.lean:49: `(hκ : κ ≤ c * η) (j : Bool) (q v : ℂ × ℂ) (hi : q.1.im ≤ 0)`
- source/PCJCutoffBounds.lean:50: `(hcut : ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η) :`
- source/PCJCutoffBounds.lean:52: `fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v| ≤ 2 * B * c * ‖v‖ := by`
- source/PCJCutoffBounds.lean:58: `have hcost : κ * (2 * B / η) ≤ 2 * B * c := by`
- source/PCJCutoffBounds.lean:60: `_ ≤ (c * η) * (2 * B / η) := mul_le_mul_of_nonneg_right hκ (by positivity)`
- source/PCJCutoffBounds.lean:61: `_ = 2 * B * c := by field_simp [hη.ne']`
- source/PCJCutoffBounds.lean:62: `have hop : |fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v| ≤`
- source/PCJCutoffBounds.lean:63: `‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ * ‖v‖ := by`
- source/PCJCutoffBounds.lean:65: `(fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q).le_opNorm v`
- source/PCJCutoffBounds.lean:68: `_ ≤ κ * (‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ * ‖v‖) := by`
- source/PCJCutoffBounds.lean:70: `_ ≤ κ * ((2 * B / η) * ‖v‖) := mul_le_mul_of_nonneg_left`
- source/PCJCutoffBounds.lean:72: `_ = (κ * (2 * B / η)) * ‖v‖ := by ring`

### pcj_depth_deriv_bound2

- source/PCJDepthControl2.lean:33: `theorem pcj_depth_deriv_bound2 {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} {j : Bool} (hδ : 0 < δ)`
- source/PCJDepthControl2.lean:34: `(hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)`

### pcj_fderiv_blend

- source/PCJDeriv.lean:11: `theorem pcj_fderiv_blend (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}`
- source/PCJDeriv.lean:12: `(hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}`
- source/PCJDeriv.lean:15: `fderiv ℝ (jPolarR2 negative j lam η) q =`
- source/PCJDeriv.lean:16: `fderiv ℝ (jLocalR2 negative j lam η) q +`
- source/PCJDeriv.lean:17: `(jWeightR j lam q • (fderiv ℝ (jOut negative j) q - fderiv ℝ (jLocalR2 negative j lam η) q) +`
- source/PCJDeriv.lean:18: `(fderiv ℝ (jWeightR j lam) q).smulRight (jOut negative j q - jLocalR2 negative j lam η q)) := by`
- source/PCJDeriv.lean:19: `have hl := (pcj_cda_jLocalR2 negative j hη hδ hp hW hg).differentiableAt (by simp)`

### pcjLowering

- source/PCJDeriv.lean:25: `def pcjLowering (j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) : ℝ :=`
- source/PCJDeriv.lean:26: `jCut η (q.1.re - jTau j) * (regDepth lam (-q.1.im) q.2 - -q.1.im)`

### pcj_fderiv_lowering

- source/PCJDeriv.lean:28: `theorem pcj_fderiv_lowering {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}`
- source/PCJDeriv.lean:29: `(hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}`
- source/PCJDeriv.lean:31: `fderiv ℝ (pcjLowering j lam η) q v =`
- source/PCJDeriv.lean:32: `jCut η (q.1.re - jTau j) *`
- source/PCJDeriv.lean:35: `fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v := by`
- source/PCJDeriv.lean:36: `have hc : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q :=`
- source/PCJDeriv.lean:37: `(pcj_contDiff_jCut hη).contDiffAt.comp q (contDiff_re_fst.contDiffAt.sub contDiffAt_const)`
- source/PCJDeriv.lean:44: `change fderiv ℝ (pcjLowering j lam η) q v = _ at hx`

### pcj_regDepth_pos

- source/PCJDomain.lean:34: `{j : Bool} {ρ η : ℝ} {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) :`

### pcj_depth_ratio

- source/PCJDomain.lean:43: `{j : Bool} {ρ η : ℝ} {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η)`

### pcj_local_jet_identity2

- source/PCJLocalJet2.lean:33: `theorem pcj_local_jet_identity2 (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) :`
- source/PCJLocalJet2.lean:34: `jLocalR2 negative j lam η q =`
- source/PCJLocalJet2.lean:36: `((⟨(1 - jCut η (q.1.re - jTau j)) * (regDepth lam (-q.1.im) q.2 + q.1.im), 0⟩ : ℂ), 0) := by`

### pcj_local_substitution2

- source/PCJLocalSubstitution2.lean:11: `theorem pcj_local_substitution2 (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) :`
- source/PCJLocalSubstitution2.lean:12: `jLocalR2 negative j lam η = fun q => pcjLocalJet2 negative j (pcjProfileLift2 lam q) +`
- source/PCJLocalSubstitution2.lean:13: `(regDepth lam (-q.1.im) q.2 + q.1.im - pcjLowering j lam η q) • (((1 : ℂ), 0) : ℂ × ℂ) := by`

### pcj_fderiv_local_substitution2

- source/PCJLocalSubstitution2.lean:20: `theorem pcj_fderiv_local_substitution2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}`
- source/PCJLocalSubstitution2.lean:21: `(hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}`
- source/PCJLocalSubstitution2.lean:23: `fderiv ℝ (jLocalR2 negative j lam η) q v =`
- source/PCJLocalSubstitution2.lean:27: `fderiv ℝ (pcjLowering j lam η) q v) • (((1 : ℂ), 0) : ℂ × ℂ) := by`
- source/PCJLocalSubstitution2.lean:39: `have hphi : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q :=`
- source/PCJLocalSubstitution2.lean:40: `(pcj_contDiff_jCut hη).contDiffAt.comp q (contDiff_re_fst.contDiffAt.sub contDiffAt_const)`
- source/PCJLocalSubstitution2.lean:41: `have hLow : ContDiffAt ℝ ∞ (pcjLowering j lam η) q := by`
- source/PCJLocalSubstitution2.lean:48: `(regDepth lam (-p.1.im) p.2 + p.1.im - pcjLowering j lam η p) • (((1 : ℂ), 0) : ℂ × ℂ)) _ q at hd`

### pcj_local_error_identity2

- source/PCJLocalSubstitution2.lean:57: `theorem pcj_local_error_identity2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}`
- source/PCJLocalSubstitution2.lean:58: `(hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}`
- source/PCJLocalSubstitution2.lean:60: `fderiv ℝ (jLocalR2 negative j lam η) q v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v =`
- source/PCJLocalSubstitution2.lean:63: `(-jCut η (q.1.re - jTau j) *`
- source/PCJLocalSubstitution2.lean:66: `fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v) • (((1 : ℂ), 0) : ℂ × ℂ) := by`
- source/PCJLocalSubstitution2.lean:67: `rw [pcj_fderiv_local_substitution2 negative j hδ hη hp hW hg,`
- source/PCJLocalSubstitution2.lean:68: `pcj_fderiv_lowering hη hδ hp hW, sub_apply, pcjJetA2_apply]`

### pcj_local_error_bound2

- source/PCJLocalSubstitution2.lean:73: `theorem pcj_local_error_bound2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ ρ η ε c B : ℝ}`
- source/PCJLocalSubstitution2.lean:74: `(hδ : 0 < δ) (hη : 0 < η) (hp : IsProfile lam δ L κ) (hε : 0 ≤ ε) (hB : 0 ≤ B)`
- source/PCJLocalSubstitution2.lean:75: `(hκ : κ ≤ c * η) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)`
- source/PCJLocalSubstitution2.lean:78: `(hcut : ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η)`
- source/PCJLocalSubstitution2.lean:80: `‖fderiv ℝ (jLocalR2 negative j lam η) q v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v‖ ≤`
- source/PCJLocalSubstitution2.lean:84: `have hphi0 : 0 ≤ jCut η (q.1.re - jTau j) := Real.smoothTransition.nonneg _`
- source/PCJLocalSubstitution2.lean:85: `have hphi1 : jCut η (q.1.re - jTau j) ≤ 1 := Real.smoothTransition.le_one _`
- source/PCJLocalSubstitution2.lean:87: `have hcost := pcj_cutoff_cost hp hη hB hκ j q v hi hcut`
- source/PCJLocalSubstitution2.lean:88: `have hprof : |jCut η (q.1.re - jTau j) *`
- source/PCJLocalSubstitution2.lean:92: `have hs : |-jCut η (q.1.re - jTau j) *`
- source/PCJLocalSubstitution2.lean:95: `fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v| ≤`
- source/PCJLocalSubstitution2.lean:98: `(-(jCut η (q.1.re - jTau j) * (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im)))`
- source/PCJLocalSubstitution2.lean:99: `(-((regDepth lam (-q.1.im) q.2 - -q.1.im) * fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v))`
- source/PCJLocalSubstitution2.lean:107: `rw [pcj_local_error_identity2 negative j hδ hη hp hW hg]`
- source/PCJLocalSubstitution2.lean:111: `‖(-jCut η (q.1.re - jTau j) * (fderiv ℝ (fun p : ℂ × ℂ => regDepth lam (-p.1.im) p.2) q v + pcjDepthT2 lam q * v.1.im) -`
- source/PCJLocalSubstitution2.lean:112: `(regDepth lam (-q.1.im) q.2 - -q.1.im) * fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v) •`

### pcj_effective_ratio

- source/PCJLowerBounds.lean:67: `theorem pcj_effective_ratio {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}`
- source/PCJLowerBounds.lean:68: `(hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :`
- source/PCJLowerBounds.lean:69: `0 ≤ 1 - jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) ∧`
- source/PCJLowerBounds.lean:70: `1 - jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) ≤ 1 := by`
- source/PCJLowerBounds.lean:72: `have hφ0 : 0 ≤ jCut η (q.1.re - jTau j) := Real.smoothTransition.nonneg _`
- source/PCJLowerBounds.lean:73: `have hφ1 : jCut η (q.1.re - jTau j) ≤ 1 := Real.smoothTransition.le_one _`

### pcj_cda_jLocalR2

- source/PCJSmooth.lean:50: `theorem pcj_cda_jLocalR2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}`
- source/PCJSmooth.lean:51: `(hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}`
- source/PCJSmooth.lean:53: `ContDiffAt ℝ ∞ (jLocalR2 negative j lam η) q := by`
- source/PCJSmooth.lean:55: `have hc : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q :=`
- source/PCJSmooth.lean:56: `(pcj_contDiff_jCut hη).contDiffAt.comp q`

### pcj_cda_jPolarR2

- source/PCJSmooth.lean:64: `theorem pcj_cda_jPolarR2 (negative j : Bool) {lam : ℝ → ℝ} {δ L κ η : ℝ}`
- source/PCJSmooth.lean:65: `(hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}`
- source/PCJSmooth.lean:67: `(hb : q ∈ goodB j) : ContDiffAt ℝ ∞ (jPolarR2 negative j lam η) q := by`
- source/PCJSmooth.lean:68: `have hl := pcj_cda_jLocalR2 negative j hη hδ hp hW hg`

### pcjCutoffT2

- source/PCJStripBounds2.lean:16: `def pcjCutoffT2 (j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) : ℝ :=`
- source/PCJStripBounds2.lean:17: `1 - jCut η (q.1.re - jTau j) * (1 - pcjDepthT2 lam q)`

### pcj_active_width2

- source/PCJStripBounds2.lean:20: `theorem pcj_active_width2 {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}`
- source/PCJStripBounds2.lean:21: `(hp : IsProfile lam δ L κ) (hη : 0 < η) {q : ℂ × ℂ}`
- source/PCJStripBounds2.lean:22: `(hq : q ∈ jBoxR2 j δ ρ η) (hd : stD (pcjConeY2 j lam q) ≠ 0)`
- source/PCJStripBounds2.lean:23: `(hφ : jCut η (q.1.re - jTau j) ≠ 1) : η ≤ regDepth lam (-q.1.im) q.2 := by`
- source/PCJStripBounds2.lean:26: `have hx : η / 2 < |q.1.re - jTau j| := by`
- source/PCJStripBounds2.lean:28: `exact hφ (pcj_jCut_core hη (not_lt.mp h))`

### pcj_active_ratio_gap2

- source/PCJStripBounds2.lean:42: `theorem pcj_active_ratio_gap2 {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}`
- source/PCJStripBounds2.lean:43: `(hp : IsProfile lam δ L κ) (hη : 0 < η) {q : ℂ × ℂ}`
- source/PCJStripBounds2.lean:44: `(hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)`
- source/PCJStripBounds2.lean:45: `(hd : stD (pcjConeY2 j lam q) ≠ 0) (hφ : jCut η (q.1.re - jTau j) ≠ 1) :`
- source/PCJStripBounds2.lean:46: `0 ≤ pcjCutoffT2 j lam η q - pcjDepthT2 lam q ∧`
- source/PCJStripBounds2.lean:47: `pcjCutoffT2 j lam η q - pcjDepthT2 lam q ≤ κ / η := by`
- source/PCJStripBounds2.lean:49: `have hηW := pcj_active_width2 hp hη hq hd hφ`
- source/PCJStripBounds2.lean:51: `have hφ0 : 0 ≤ jCut η (q.1.re - jTau j) := Real.smoothTransition.nonneg _`
- source/PCJStripBounds2.lean:52: `have hφ1 : jCut η (q.1.re - jTau j) ≤ 1 := Real.smoothTransition.le_one _`
- source/PCJStripBounds2.lean:56: `have hgap : 1 - pcjDepthT2 lam q ≤ κ / η := by`
- source/PCJStripBounds2.lean:62: `apply (div_le_div_iff₀ hW hη).2`
- source/PCJStripBounds2.lean:64: `_ ≤ κ * η := mul_le_mul_of_nonneg_right (by linarith : regDepth lam (-q.1.im) q.2 - -q.1.im ≤ κ) hη.le`
- source/PCJStripBounds2.lean:65: `_ ≤ _ := mul_le_mul_of_nonneg_left hηW hk`
- source/PCJStripBounds2.lean:66: `have he : pcjCutoffT2 j lam η q - pcjDepthT2 lam q =`
- source/PCJStripBounds2.lean:67: `(1 - jCut η (q.1.re - jTau j)) * (1 - pcjDepthT2 lam q) := by`

### pcj_strip_mismatch2

- source/PCJStripBounds2.lean:77: `{j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} (hp : IsProfile lam δ L κ)`
- source/PCJStripBounds2.lean:78: `(hη : 0 < η) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :`
- source/PCJStripBounds2.lean:79: `|(pcjCutoffT2 j lam η q - pcjDepthT2 lam q) * pcjConeY2 j lam q *`
- source/PCJStripBounds2.lean:81: `(κ / η) * (A + 2) * jB := by`
- source/PCJStripBounds2.lean:88: `by_cases hφ : jCut η (q.1.re - jTau j) = 1`
- source/PCJStripBounds2.lean:89: `· have he : pcjCutoffT2 j lam η q - pcjDepthT2 lam q = 0 := by`
- source/PCJStripBounds2.lean:96: `have hg := pcj_active_ratio_gap2 hp hη hq hi hd hφ`
- source/PCJStripBounds2.lean:108: `_ ≤ ((κ / η) * 1) * (A + 2) * jB := by gcongr`

### pcj_strip_budget2

- source/PCJStripModel2.lean:28: `(hc : c * (A + 2) * jB ≤ 1 / 16) {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}`
- source/PCJStripModel2.lean:29: `(hp : IsProfile lam δ L κ) (hη : 0 < η) (hκ : κ ≤ c * η)`
- source/PCJStripModel2.lean:30: `{q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :`
- source/PCJStripModel2.lean:31: `|(pcjCutoffT2 j lam η q - pcjDepthT2 lam q) * pcjConeY2 j lam q *`
- source/PCJStripModel2.lean:36: `_ ≤ (κ / η) * (A + 2) * jB := pcj_strip_mismatch2 ha hA hp hη hq hi`
- source/PCJStripModel2.lean:37: `_ ≤ c * (A + 2) * jB := by gcongr; exact (div_le_iff₀ hη).2 hκ`

### pcj_strip_formula3

- source/PCJTransfer3.lean:10: `private theorem pcj_strip_formula3 (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ)`
- source/PCJTransfer3.lean:12: `pcjStripD2 (2 * jRL negative) j (pcjConeY2 j lam q) (pcjDepthT2 lam q) (pcjCutoffT2 j lam η q) v =`
- source/PCJTransfer3.lean:13: `pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v +`
- source/PCJTransfer3.lean:15: `(mB j v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v) +`

### pcj_actual_uniform_packet3

- source/PCJTransfer3.lean:25: `∃ η c p : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧ 0 < c ∧ 0 < p ∧ p ≤ 1 ∧`
- source/PCJTransfer3.lean:27: `IsProfile lam δ L κ → L ≤ c → κ ≤ c * η →`
- source/PCJTransfer3.lean:28: `ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) ∧`
- source/PCJTransfer3.lean:29: `∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}, ∀ v,`
- source/PCJTransfer3.lean:30: `p / 16 * nsq v ≤ jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v := by`
- source/PCJTransfer3.lean:71: `let η := min (r / 8) pcjEta`
- source/PCJTransfer3.lean:72: `have hη : 0 < η := lt_min (by positivity) pcj_constants.1`
- source/PCJTransfer3.lean:73: `have hη32 : η ≤ 1 / 32 := (min_le_right _ _).trans pcj_constants.2.1`
- source/PCJTransfer3.lean:74: `have hηr : 2 * η < r := by have hh := min_le_left (r / 8) pcjEta; dsimp [η]; linarith`
- source/PCJTransfer3.lean:75: `refine ⟨η, c, p, hη, hη32, hc, hp0, hp1, ?_⟩`
- source/PCJTransfer3.lean:77: `have hkη : κ ≤ η := by nlinarith`
- source/PCJTransfer3.lean:78: `have hNear : ∀ q ∈ jBoxR2 j δ ρ η,`
- source/PCJTransfer3.lean:89: `have hGeom : ∀ q ∈ jBoxR2 j δ ρ η,`
- source/PCJTransfer3.lean:96: `have hsmooth : ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) := by`
- source/PCJTransfer3.lean:98: `exact (pcj_cda_jPolarR2 negative j hη hδ hp (pcj_regDepth_pos hp hq)`
- source/PCJTransfer3.lean:105: `let u := pcjCutoffT2 j lam η q`
- source/PCJTransfer3.lean:109: `have hE := pcj_strip_budget2 ha (le_refl a) hcBudget hp hη hκ hq.1 hq.2`
- source/PCJTransfer3.lean:112: `have hlocal := pcj_local_error_bound2 negative j hδ hη hp hε.le hBcut hκ hq.1 hq.2`
- source/PCJTransfer3.lean:113: `(hGeom q hq.1).1 (hGeom q hq.1).2.2.1 (hCut η hη j q) v`
- source/PCJTransfer3.lean:121: `have herror : |jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v) v| ≤ p / 16 * nsq v := by`
- source/PCJTransfer3.lean:122: `have hmod := pcj_strip_formula3 negative j lam η q hW v`
- source/PCJTransfer3.lean:149: `let EL := fderiv ℝ (jLocalR2 negative j lam η) q v - A0`
- source/PCJTransfer3.lean:151: `let EJ := jOut negative j q - jLocalR2 negative j lam η q - J`
- source/PCJTransfer3.lean:185: `let φ := jCut η (q.1.re - jTau j)`
- source/PCJTransfer3.lean:196: `· have hgap := pcj_active_ratio_gap2 hp hη hq.1 hq.2 hd hφ`
- source/PCJTransfer3.lean:197: `have hcR : κ / η ≤ c := (div_le_iff₀ hη).2 hκ`
- source/PCJTransfer3.lean:204: `have hLH : jLocalR2 negative j lam η q - pcjLocalJet2 negative j (q, W) = R • base := by`
- source/PCJTransfer3.lean:212: `have hLHn : ‖jLocalR2 negative j lam η q - pcjLocalJet2 negative j (q, W)‖ ≤ c * W := by`
- source/PCJTransfer3.lean:217: `(jLocalR2 negative j lam η q - pcjLocalJet2 negative j (q, W)) := by dsimp [EJ]; abel`
- source/PCJTransfer3.lean:250: `have heVec : fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v =`
- source/PCJTransfer3.lean:252: `rw [pcj_fderiv_blend negative j hη hδ hp hW (hGeom q hq.1).1 (hGeom q hq.1).2.1, hmEq]`
- source/PCJTransfer3.lean:256: `have hN : ‖fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v‖ ≤`
- source/PCJTransfer3.lean:281: `have hNB : ‖fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v‖ ≤ (p / 64) * ‖v‖ :=`
- source/PCJTransfer3.lean:284: `_ ≤ 4 * ‖fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v‖ * ‖v‖ := abs_jPair_le hp0.le hp1 j _ v`
- source/PCJTransfer3.lean:289: `have hneg := neg_abs_le (jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v -`

### pcj_weight_deriv_bound2

- source/PCJWeight2.lean:41: `theorem pcj_weight_deriv_bound2 {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ} (hδ : 0 < δ)`
- source/PCJWeight2.lean:42: `(hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0)`

