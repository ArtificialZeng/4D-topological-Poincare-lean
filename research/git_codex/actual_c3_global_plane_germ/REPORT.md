# CX-RESUME-C3-GLOBAL-PLANE-GERM

Status: author compiled, all owned declarations std3/safety PASS. No independent semantic acceptance is claimed.

## Exact result

`Poincare4D.ActualC3GlobalPlaneGerm.globalPlaneGermTarget_holds`, exported by `GlobalPlaneMain`, supplies the SAME original-disk `f`, source chart `ψ` and global homotopy `G` as the root compact modification. The target was compiled and frozen before the proof, in `3653a0098`.

All root fields are retained: whole `f ∘ originalDiskGluing = truncC3Map`, actual original source collar value, genuine open chart source, continuity of f/G, G at zero equals f, compact support ψ''K, equality outside that support at all times, and fixed actual child/outer portions at all times. The existing precise local formula and coordinate regularity of G at time one are retained too.

For every x in readoutRect with `6/64 < x.1 < 10/64`, the SAME endpoint `G(1,·)` agrees on an actual open subset V of the ORIGINAL complex source plane with a map `j : ℂ → ieSet`. V contains `(ψ x : ℂ)`, lies strictly in the actual annulus `R < ‖z‖ < (1+t₁)R`, and j is C∞ and has injective real manifold derivative at every point of V. The center `(1/8,1/8)` is separately proved in this core region (`center_mem_core`).

## Real producer connection

Root supplier `f39b3556b`, `GlobalRoundingMain`, is consumed directly once to obtain f,ψ,G. Claude supplier `428999f4d`, `PlaneRounding`, is consumed at each x to obtain its actual original-collar local homeomorphism e and plane map j. Both supplier constants occur in the checked proof closure.

Define `coreStrip = {y | 6/64 < y.1 ∧ y.1 < 10/64}` and `V = e '' (e.source ∩ coreStrip)`. Its openness is from the actual partial homeomorphism and its source. No synthetic replacement chart or unrelated global endpoint is introduced. Each original disk z in V is identified with ψ y by equality in ℂ and subtype extensionality. Root's all-time local formula, `H_one_core`, and Claude's exact collar formula give `G(1,z) = j(z : ℂ)`. The actual original collar norm formula supplies both strict annulus inequalities.

## Verification

Official Lean 4.35.0: Target/Core/Main/Audit all first-build success, zero warnings. Literal raw consumer `globalPlaneGerm_raw` has the entire frozen signature written out; it receives no success premise. All 19 owned declarations (0 private, 11 generated) have only propext/Classical.choice/Quot.sound. Transitive producer closure: 83,565 constants; no unsafe constant; five Lean/core implementedBy constants are recorded separately, zero owned implementedBy/partial/unsafe and zero owned axioms. Frozen terminal type is checked by actual expression equality. Receipt bytes/hash checks passed.

Compile locally with `python3 research/git_codex/actual_c3_global_plane_germ/environment/build.py <Module>`, where Module is GlobalPlaneTarget, GlobalPlaneCore, GlobalPlaneMain or AuditGlobalPlane. Dependency environment reuses existing compiled suppliers; no clean whole-project rebuild is claimed. This task only wrote its own scope in agent/codex-3.

## Honest boundary

This closes the original-complex-source coordinate-compatibility obligation for the existing compact modification's central core. It does NOT prove smoothness across the amplitude taper, the time-zero seam, whole-original-disk immersion, a framed Whitney disk, Casson standardness, DET, actual 2/3 cancellation or the original Poincaré theorem. Those remain independent tasks. This proof does not assume them.
