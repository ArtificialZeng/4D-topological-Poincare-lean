# Independent milestone review: actual radial/exterior field and complete flow

Reviewer: internal Codex arc_api_hint, 2026-10-20. I authored none of the four
reviewed mathematical modules. Root owns acceptance/integration separately.

**PASS for the exact conditional field-and-complete-flow milestone.** No
mathematical defect found in the reviewed construction or its final theorem
`Poincare4D.ActualRadialExteriorPatch.exists_joint_radial_exterior_field_and_flow`.
This PASS does not certify protected crossing trajectories or a common-level
belt family.

## Frozen sources and compiler evidence

Sources are in `research/git_codex/actual_radial_exterior_patch/`.

| Module | Current SHA-256 | Matching successful receipt |
|---|---|---|
| PrescribedLocalFieldGluing | b6fa36e732a4939d832320dc751b955e5f2ac2c26442a874026887f3c6dc0186 | gluing-build/PrescribedLocalFieldGluing-002.json |
| NativeOriginalLocalFields | aec9e1e94b7c9ff1aab048b9dd9fab77f45152e3452e9fd5f8fadf60ab10ceef | local-build/NativeOriginalLocalFields-001.json |
| ActualRadialExteriorPatch | f28f4daa4131f80c86714913a5fef0415c1005ac7054c266f3ddb61945863e47 | build/ActualRadialExteriorPatch-005.json |
| ActualRadialExteriorFlow | 0dca66469ad20b4e52de93542e6a31315eaf63ee8d3c824885810738d3d3f6d8 | build/ActualRadialExteriorFlow-001.json |

Each listed pinned official Lean 4.35.0 receipt has exit 0 and matching
before/after hashes with source_stable=true. Their corresponding logs have
zero warnings. The matching current patch receipt is -005; I did not infer a
later receipt number from the handoff description.

I also read the all-owned gate and its actual successful Audit-001 log. At
that checkpoint it audits the first THREE modules: counts 2, 1, 25, total 28,
all only propext, Classical.choice and Quot.sound. The gate additionally
rejects owned axioms, unsafe, partial and implementedBy declarations. Its
source hash was 7bc5e688c0d6f049bc44477a7436c2a0c8a915a095aafa20787b3bb29233a454,
and its recorded log hash matches
13ecf4ea42d9293f329af69596f7833f9c4944bb87211cd7d70c0482e95e0fc5.
The fourth module has its own observed successful compiler receipt; I do not
relabel the three-module checkpoint as an all-four audit. Any later expanded
audit is separately recorded by root.

This review used existing author compiler output and directly required source
signatures. No compilation or library rebuild was performed by the reviewer.

## Mathematical checks

1. **The homogeneous constraints actually force equality.**
   `PrescribedLocalFieldGluing.lean:51–59` augments the original constraint
   index with every continuous dual functional phi on the model fiber. Its
   additional linear map evaluates
   `phi(v + rate(v) * R(x))` on A. This is linear in v, so the existing native
   constrained partition theorem applies without an affine constraint being
   smuggled into a homogeneous interface. At x in A, the prescribed local R
   satisfies rate(R)=-1, making its new constraints zero. At x outside closed
   A, the original neighborhood is intersected with A-complement; the new
   constraints there are vacuous. This gives genuine local data covering K.
   After gluing, x in A intersect K has rate(Z)=-1, so every continuous dual
   functional annihilates Z-R. SeparatingDual then gives Z=R
   (`PrescribedLocalFieldGluing.lean:87–93`). Neither equality nor the desired
   patched field is an assumption. Arbitrarily many dual constraints are
   legitimate: the reused partition theorem allows an arbitrary constraint
   index, while its locally finite sum is over the compact-cover index.

2. **Both sign changes are consistent.**
   The local/partition interface uses decreasing rate -1. The prescribed
   field is R=-chartRadialField (`ActualRadialExteriorPatch.lean:79`), whose
   rate is proved -1 from the SAME original g radial-rate theorem at 90–93.
   The glued Z therefore equals -radial on A intersect K. The final V=-Z
   equals +radial there (111–116), has dg(V)=+1 on K (131–134), and global
   scalar derivative bounds [0,1] (135–139). Negating the homogeneous height
   constraint preserves zero (140–142); negation also preserves support
   exactly (125–130). There is no increasing/decreasing flow convention mixup.

3. **The radial field is the actual original Dq field.**
   I checked the directly used `ActualRadialShellGeometry` and
   `OriginalRadialShellField` source. The actual shell is the original chi
   image of a strict chart-radius region away from BOTH split axes. The
   native vector is the derivative of that SAME forward chart applied to
   `(-u/(2||u||^2), v/(2||v||^2))` at its SAME original inverse coordinate.
   The actual g-rate +1 follows from the genuine chart chain rule and original
   normal form, not an assumed radial-rate certificate. The original
   inverse-chart radius observable has derivative zero there. These are the
   exact theorems used at patch lines 93 and 145. Smoothness is on the actual
   OPEN shell; no smoothness across the excluded axes is assumed or inferred.

4. **The exterior local providers work on whole open neighborhoods.**
   `NativeOriginalLocalFields.lean:28–77` uses H(x,s)=g(x) and K times {0},
   identifies the literal bottom/top restrictions with original f0/f1, and
   applies the existing real end/interior local producers. It slices their
   genuine open full-W-times-time neighborhood at time zero. The resulting
   O is open in original W; smoothness, dg(Z)=-1, and end tangency hold for
   EVERY point of O (with the end condition where applicable), not only
   O intersect K. The inherited LocalSpatialFieldAt contract and actual
   boundary normalization prove precisely these neighborhood properties.
   No desired local field or false boundaryless atlas is supplied.

5. **Native end tangency is retained globally.**
   On the prescribed shell, the intermediate theorem explicitly assumes
   native interior and uses the true boundary=bottom-union-top identity to
   show its end constraint is vacuous (patch 97–107). Elsewhere the true
   original end-local providers supply height tangency. The constrained
   gluing theorem gives height derivative zero on BOTH complete original end
   sets, and the final negation preserves it. This is tangency, not a claim
   that the field vanishes along the ends.

6. **The field is genuinely globally smooth and compactly supported.**
   Original compact sublevels supply the sigma-compact ambient space needed
   by the existing native partition theorem; compact support is an output
   of that theorem, not a desired support input. The section is globally
   native smooth, and its exact support is preserved on negation. The result
   states compact support only: it does not state that the support lies in
   the prescribed g-window, outside the excluded inner ball, or inside K.
   Such location control must not be added to descriptions of this theorem.

7. **The actual JointFamily discharges shell interior.**
   `exists_joint_radial_exterior_field` at patch 154–168 uses
   `indexTwoChart (F.interior.D q) hq` and invokes the existing
   `joint_actualShell_native_interior` from F's original chart-target
   interior geometry. It does not replace Dq or retain an independent desired
   shell-interior certificate in the original-joint terminal.

8. **The fourth module produces the complete flow of this SAME V.**
   `ActualRadialExteriorFlow.lean:42–51` applies existing native capped
   completeness to exactly F.V, F.smooth, F.tangent_ends and F.compact.
   I checked both called signatures. `exists_capped_complete_solution_family`
   supplies actual all-time integral curves, group law, end-set/support
   invariance, stationarity off support and local joint smoothness. The
   existing `exists_smooth_native_complete_family` preserves the selected
   family and upgrades its joint smoothness to arbitrary time. The returned
   structure retains these actual laws with the correct tuple projections.
   The final theorem at flow 60–75 first produces F from original data and
   then produces its flow; no desired complete family is assumed.

## Exact retained inputs

The final original-joint theorem retains the original smooth Hausdorff P,
original capped W, complete OriginalMorseData D for original g/f0/f1, actual
JointFamily J, actual q and its true index-two equality. It also retains:

- A supplied compact K, actual g(K) subset [a,b], and native noncriticality
  at EVERY point of K. It assumes no full native regular band THROUGH q.
- Noncriticality of the literal original physical functions f0 and f1 on
  their ENTIRE closed [a,b] windows, not merely at two levels or on K.
- A supplied globally closed A contained in the SAME actual open q-shell.
  A need not be a subset of K; exact radial equality and radius derivative
  zero are asserted only on A intersect K. No coverage or nonemptiness of A
  or K is an output of the generic statement.

No desired patched field, local provider, radial matching equality, compact
support, end-tangency certificate or complete flow is an input. The radius
observable and radial field remain tied to the original Dq.

## Remaining protected-crossing obligations

The actual K and A still must be instantiated from genuine original geometry.
The present theorem does NOT supply a singleton-critical slab or prove that
the chosen actual compact crossing region is noncritical. A later supplier
must construct the safe compact exterior set using an actual isolated q
window and the proved barrier, verify its true g-range/compactness and native
regularity, and retain true whole-window physical-end regularity.

It must also construct a CLOSED prescribed annular region A inside the actual
shell, with strict chart-radius and both-axis margins, covering every place
where the planned trajectory needs the radial formula. A raw spherical
annulus is not automatically in actualShell because both split axes are
excluded. Original energy/radius inequalities can establish the margins, but
that construction has not been supplied by this theorem.

Although a genuine complete smooth native flow is now produced, it is not
yet a protected crossing flow. Field rate=1 is only on K, and radial/radius
rate zero only on A intersect K. Therefore there is no established all-time
formula g(flow(x,t))=g(x)+t, no established radius confinement, and no proof
that an entire old belt trajectory stays outside the inner chart ball or
inside the required K/A region until the desired exit time. Initial lower-
level belt/barrier disjointness alone does not prove trajectory avoidance.
One must prove the barrier invariance/confinement and then use actual ODE
uniqueness to identify the local formula and cross-critical endpoints, with
the genuine inverse and open-overlap compatibility still required.

The flow preserves both physical end SETS; it need not fix each physical end
point. No common-level placement of the whole belt family, original handle
attachment compatibility across the crossing, Whitney disk/move, dual system,
DET, cancellation, product structure or Poincare conclusion is certified.

Only this new review file was written. No mathematical source, task state,
compiler artifact, shared index or Git commit was changed by the reviewer.
