# Actual quotient local index: exact next Whitney-framing producer

Status: **SPEC_READY**, not a new Lean theorem. This bounded task advances the relative normal-degree bridge from C2's actual normal quotient, independently of native collar insertion. It does not assert a change of the original canonical Whitney integer.

## 1. Current suppliers and distinct claims

C1 sealed `78c0e2eec`: `EndpointFlatTwistStrip.endpointFlatPacket` (ALL134/14 modules, FINAL_VERIFICATION PASS) proves its old endpoint-flat strip and literal quotient, including bottom loop winding **0**. Preserve that result. C2 owns the different closed patch with support in the original upper source rectangle and an actual normal-section zero at `(τ,1/4)`. Its `ClosedPatchTarget.lean` is the exact frozen consumer; this audit saw source `PatchZeroDifferential` and successful constituent builds, but no final C2 REPORT yet. Do not treat a live candidate as a sealed packet.

The next leaf computes the existing `integerWinding` of the literal local quotient reading around that zero. The input is an actual derivative and continuity, not a successful local degree or a chosen frame twist.

## 2. First frozen raw target (generic analytic core)

The following is a precise Lean contract sketch; the author must freeze an elaborated official435 target before proof work. Existing namespaces are `ActualIntegerFramingObstruction` and `ActualFramingCoordinateNaturality`.

```lean
def negativeLocalCircleTarget : Prop :=
  ∀ (f : ℂ → ℂ) (p : ℂ) (R : ℝ) (A : ℂ ≃L[ℝ] ℂ),
    0 < R → ContinuousOn f (Metric.ball p R) → f p = 0 →
    HasFDerivAt f (A : ℂ →L[ℝ] ℂ) p →
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0 →
    ∃ ε : ℝ, 0 < ε ∧ ε < R ∧
      ∀ r : ℝ, 0 < r → r < ε →
        ∃ c : C(Circle, Punctured),
          (∀ z : Circle, (c z).val = f (p + (r : ℂ) * (z : ℂ))) ∧
          c.Homotopic (linearLoop A (standardTwist 1)) ∧
          integerWinding c = -1
```

**Continuity on a neighborhood is essential.** Differentiability at the center alone does not ensure continuity on any surrounding circle. Conversely no smoothness, injectivity of f, global zero count, properness, global trivialization, or desired winding is needed for this local analytic theorem. Derivative invertibility is supplied as the actual continuous linear equivalence; negativity is the actual real determinant.

Proof route: choose `C=‖A.symm‖+1>0`, so `‖v‖ ≤ C‖A v‖`. The derivative error is `o(v)`; obtain a neighborhood where its norm is at most `‖v‖/(2C)`. For `v=r*z`, `‖z‖=1`, the straight homotopy from f(p+v) to A(v) stays nonzero. Produce its continuity using the given local ContinuousOn hypothesis. A positive radial scaling homotopy then changes A(r*z) to A(z). Use the ALREADY PROVED real-linear negative winding theorem and standard twist winding1. This does not reprove winding classification or determinant-sign naturality.

Exact existing APIs:
- Mathlib `hasFDerivAt_iff_isLittleO_nhds_zero`, FDeriv/Basic.lean:814;
- `Asymptotics.IsLittleO.bound`, Asymptotics/Defs.lean:185;
- `Poincare4D.ActualFramingCoordinateNaturality.integerWinding_real_linear_negative`, LinearWindingNaturality.lean:37;
- `Poincare4D.ActualIntegerFramingObstruction.integerWinding_homotopy`, WindingTwists.lean:50;
- `integerWinding_standardTwist`, WindingTwists.lean:69.

## 3. Mandatory literal C2 consumer

Do not replace C2's quotient reading with the sheet-normal ellipse or C1's old bottom loop. Put

```
pτ = (τ : ℂ) + (1/4 : ℂ)*I
f(z) = (sectionReading (z.re,z.im)).1
       + I * (sectionReading (z.re,z.im)).2
qτr(z) = (τ+r*(z:ℂ).re, 1/4+r*(z:ℂ).im).
```

For the SAME τ satisfying `1/4<τ<3/4`, `flatTime τ=1/4`, and `0<deriv flatTime τ`, prove

```
∃ ε>0, ∀ r, 0<r → r<ε →
  (∀ z:Circle, qτr(z)∈interior rectangle ∧ aCoeff(qτr(z))≠0) ∧
  ∃ c:C(Circle,Punctured),
    (∀ z, (c z).val = complexify(sectionReading(qτr(z)))) ∧
    integerWinding c = -1.
```

Require the raw consumer also to state the EXISTING pointwise interpretation of `sectionReading q` as the coordinates of `[e1] : Four / range(fderiv completePatch q)` using C2's actual quotient CLE on aCoeff≠0. No independent unrelated loop is acceptable.

C2's `PatchZeroDifferential.local_hasFDerivAt` and `local_section_eq` provide the actual derivative; `section_zero` provides the actual zero. `PatchReadingSmooth.joint_reading_smooth` gives a genuine local smooth reading. At pτ, use the real linear map

```
L(A,B) = (t*A, -t*A/2-2*B),   t=2*pi*deriv flatTime τ > 0.
L⁻¹(x,y)=(x/t, -y/2-x/4).
```

Transport by the standard real-linear ℂ≃ℝ×ℝ equivalence. Its actual determinant is −2t, not merely an informal matrix sign. C2's `orientation_at_zero` establishes that `(Fu,Fv,e2,e3)` has determinant +1; retain this pin to interpret the result as the oriented actual quotient index. The scalar coordinate value and its local winding can be proved first even if the full quotient packet is still sealing.

Freeze the generic target first and prove it without waiting for C2's final review. Bind the literal consumer to coherent successful C2 source/object/receipt pins once available; don't import an active source with a stale object. No foreign rewrites, no whole-bank rebuild. The author may use its existing C1 environment plus the pinned naturality objects, with consistent path precedence.

## 4. Precise downstream original consumer; do not skip these leaves

The local index is one necessary input to the actual prescribed integer change. The following remain separate obligations:

1. A coherent **whole-patch** actual quotient trivialization, with orientation matched to the actual local e2/e3 frame at the zero. C2's local rational reading is not globally defined as quotient coordinates where aCoeff=0.
2. A relative boundary-degree/excision theorem: the actual nonzero section on the whole rectangle boundary has winding equal to this isolated local index. This can be proved using a nonvanishing radial annulus homotopy in coherent full coordinates; no general Brouwer-degree library is logically required. Producing global coordinates and their transition is part of the obligation, not a success input.
3. A genuine original adapted room and finite insertion, preserving actual boundary parameters, actual sheet, and outside/corner germs and tracking the one NEW disk–sheet intersection. Global separation from the original outside disk/sheets needs proof.
4. A NEW original collar, since the patch changes the inward derivative. Reusing the old `ProtectedGenericDisk.eq_open` with the unchanged collar would be false.
5. Actual old/new complete `actualFrontierLift` comparison on EVERY physical frontier point, including corners, through the true old/new tangent quotient transport. Then relative excision/additivity gives the signed difference. The weaker `WholeBoundarySection` record is not permission to choose an arbitrary favorable theta.

The final existing consumer is `ActualWholeBoundaryInteger.WholeBoundaryIntegerData`, whose `sigma_value` is exactly the complete frontier representative and whose `whole_extension_iff` tests its integer zero. The actual producer of that representative is `ActualWholeWhitneyBoundarySection.actualFrontierLift` in WholeBoundarySectionFinal.lean:168, built from actual lower/upper/corner curves. Existing coordinate-loop multiplication (`actualBoundaryCoordinateTwistTarget`) explicitly changes a chosen section and is NOT a geometric disk move. No current local result eliminates the original whole-boundary zero condition by itself.

## 5. Provenance and acceptance

The analytic local-index proof is elementary differentiability plus the project's already proved homotopy/winding theorems; it asserts no new external theorem. The geometric source correspondence remains Freedman (1982), printed p.437 (`research/sources/freedman1982.txt:3322–3354`) for the particular extendible Whitney boundary section, and Schneiderman, *Introduction to Whitney Towers*, §2.2, Fig.28, pp.25–26 for boundary twisting with an added disk–sheet intersection. The explicit C2 formula is our construction, not a quoted formula. The exact canonical identification remains leaf5.

Author acceptance: frozen raw generic and C2 consumer targets; real official Lean4.35.0 compilation; all-owned private/generated std3/safety audit; exact successful snapshots and hashes; failures preserved; no sorry/admit/sorryAx/new axioms/unsafe/partial/implementedBy. This report is a task contract, not an accepted proof, and changes no project completion percentage.
