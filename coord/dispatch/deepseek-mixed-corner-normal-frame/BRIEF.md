# DS105 — actual full linear frame for the prescribed corner plane

Task DS-105-MIXED-CORNER-FRAME. DeepSeek in existing isolated /Users/zeng/Lean4D-worktrees/deepseek-4, branch agent/deepseek-4. Exclusive NEW research/git_deepseek/DS-105-mixed-corner-frame/. DS104 completed and host-committed d4420df43580279a2a9910f42484578c8958cb29 (source12875efcd5cb65fde3f1bf8059b5b713f9442fbbeb2d2c72f4b34efef4477438; math+allowned1Audit official435 passed). Do not repeat its mixed derivative injectivity or original manifold immersion. Codex now actually author-compiled exact DS103 same-C/eps/H/hH generic immersion + actual two-tube consumer, allowned10/std3. New real consumer CX-ACTUAL-PRESCRIBED-CORNER-NORMAL-FRAME has ACKed YOUR exact required type below, in disjoint codex/research/git_codex/actual_prescribed_corner_normal_frame/. Do not read/edit that active scope or prove it here.

One mathematical module MixedCornerFrame.lean, plus Audit/evidence. Use explicit E2 = EuclideanSpace ℝ (Fin2), not a replacement norm/model. Namespace Poincare4D.MixedCornerFrame. Define the ACTUAL fixed quarter-turn continuous linear map and prove its two coordinate formulas; then PRODUCE the actual continuous linear equivalence with EXACT formula:

```lean
noncomputable section
set_option autoImplicit false
open Function
namespace Poincare4D.MixedCornerFrame
-- E2 below abbreviates EuclideanSpace ℝ (Fin2); may use full type directly.
abbrev E2 := EuclideanSpace ℝ (Fin2)
def quarterTurn : E2 →L[ℝ] E2 := ...
@[simp] theorem quarterTurn_apply_zero (a:E2) : (quarterTurn a) 0 = -a 1 := by ...
@[simp] theorem quarterTurn_apply_one (a:E2) : (quarterTurn a) 1 = a 0 := by ...
theorem exists_mixed_frame_equiv (a b:E2) (ha:a≠0) (hb:b≠0) :
  ∃L : ((ℝ×ℝ)×(ℝ×ℝ)) ≃L[ℝ] (E2×E2),
    ∀s t u v : ℝ,
      L ((s,t),(u,v)) = (t • b + u • quarterTurn b,
                        s • a + v • quarterTurn a) := by ...
end Poincare4D.MixedCornerFrame
```

The ellipses indicate YOUR proofs to implement, not allowed axioms/sorry in final source. E2 alias is only definitionally the actual EuclideanSpace model already used by the consumer. Do not choose a quarterTurn based on a/b or assume an arbitrary derivative/basis certificate. Prove its true coordinate formulas. You may use at most THREE mathematical modules but prefer ONE with small genuine helpers. No whole-disk/normalframe/circle/chart/manifold theorem here.

Elementary proof route: for each nonzero vector a, a and quarterTurn a form a basis of real E2. Their coordinate determinant is a0²+a1²>0; the inverse coefficients for x are ((a0*x0+a1*x1)/(a0²+a1²),(-a1*x0+a0*x1)/(a0²+a1²)). This gives an actual linear/continuous linear equivalence from ℝ×ℝ to E2. Apply it for b to (t,u) and for a to (s,v), with the actual coordinate permutation between ((s,t),(u,v)) and ((t,u),(s,v)). Alternatively prove the displayed 4D forward linear map bijective by the same explicit inverse. Finite dimensionality provides continuity; do not assume bijectivity or desired frame. No orientation theorem or determinant value about actual spheres is claimed.

FIRST tool call writes actual OWN Lean proof source and build setup; compiler-error-driven correction next. Use supplied direct contract, no repeated broad API/index/library census or plan-only probes. At most TWO narrow API reads AFTER actual compiler diagnostics. Keep actual failed proof and exact error if blocked by step28; root can take over a concrete diagnostic, not a no-source reasoning loop. Do not exceed the mathematical claim or add input basis/equiv/normal independence premises.

Actual consumer: at each original H-patch point, Codex has true actual nonzero a=alpha-prime,b=beta-prime. Your first two columns are EXACT mixed tangents (0,a),(b,0); last two are (quarterTurn b,0),(0,quarterTurn a). The actual inverse chart derivative transports them to a basis of the actual tangent space, and their classes yield a genuine Fin2 basis of the actual normal quotient. Frame continuity comes from EXPLICIT coordinate vectors and real smooth chart derivatives, so no continuous choice of your L as a/b vary is required. This local patch framing DOES NOT establish extension of canonical Whitney boundary framing over a global disk.

Use official Lean4.35.0 and inherited DS104 environment/build.py. Prefix own objects; keep inheritedpaths in order; no reference/package/toolchain/atlas edits or dependency rebuild. Only standard Mathlib finite-dimensional linear algebra/EuclideanSpace imports needed. No old sources, Git/index/state/otherworktree edits or worker launch. Save only own scope.

Own .gitignore should ignore objects/cache and explicitly unignore !build/,!build/*.log,!build/*.json. Keep .gitignore OUT of hostmanifest. Reserve final8steps: Audit all declarations owned by every new math module (private/generated included), only propext/Classical.choice/Quot.sound; reject ownaxiom/unsafe/partial/implementedBy. IMPORTANT successful Audit output should list ACTUAL allowed collected axioms; do NOT print the literal word sorryAx even in a negation, because generic host log sentinel treats it as a failure. Never strip a real forbidden axiom or compiler warning. Use successful math compile as primary READY.build, with actual all-owned Audit receipt separately included and source-bound. DS104's prior descriptive '(no sorryAx)' falsepositive was fixed metadata-only; source/log retained unchanged.

Finish REPORT.md, verification.json, READY_FOR_COMMIT.json with ALL own Lean source hashes; actual current successful math+Audit receipts and logs; sourcebefore/after stability; exact executable argv/cwd/time/log SHA; fixed prerequisiteSHA and precise residuals. All files and successful logs/receipts listed; no objects/cache/.gitignore/unrelated files. Do not run unchanged broad audits, extra controls, repeat environment hash censuses, or spend10steps rewording metadata. Truthful compact receipt is sufficient; root trustedhost commits after writerstops. No original theorem acceptance or milestone status fabrication.
