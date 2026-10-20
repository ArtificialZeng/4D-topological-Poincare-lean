# DS090: actual finite native perturbation avoiding prescribed values

ExternalDeepSeek author; worktree /Users/zeng/Lean4D-worktrees/deepseek-4,
agent/deepseek-4. Exclusive research/git_deepseek/DS-090-finite-critical-forbidden-values/.
One bounded proof, no Git mutation. Existing DS089 already completed and its
real Codex IFT consumer actually imports it. Do not repeat that work.

NEW obligation, not existing finite distinctness: for an ARBITRARY finite
forbidden set B of real output values, simultaneously make the actual native
critical values of a given finite set s pairwise distinct AND all avoid B,
retaining actual compact interior support, full OriginalMorseData, original
physical functions, critical locations and indices. This is consumed by root
global LF perturbation to avoid physical-boundary critical values. Existing
finite separation preserves support/distinctness but has NO avoidance output.
Root independently supplies actual boundary bad-value sets and their geometric
consumer, so do not duplicate them or whole globalLF assembly.

Author exact theorem in module ActualFiniteForbiddenCriticalValues, namespace
Poincare4D.ActualFiniteForbiddenCriticalValues. Use same P/topology/Euclidean4
atlas/IsManifold infinity/T2 and native U/g/f0/f1 types as existing module.
For every s : Finset (CappedCylinder (U:Set P)), a b : Real,
B : Set Real, hB : B.Finite, original D0 : OriginalMorseData U g f0 f1,
and hs : forall x in s, g x in Ioo a b AND IsCriticalPointAt nativeModel g x,
prove exists g', D' : OriginalMorseData U g' f0 f1, K : Set actualW:
 IsCompact K AND K subset g^-1(Ioo a b) AND all x in K nativeInterior x
 AND EqOn g' g K.compl AND ModifiedWithin g a b g'
 AND (forall x, critical g' x iff critical g x)
 AND (forall oldcritical x, index g' x = index g x)
 AND Set.InjOn g' (s:Set actualW)
 AND (forall x in s, g' x NOTIN B)
 AND D'.neighborhood=D0.neighborhood
 AND D'.bottom_neighborhood=D0.bottom_neighborhood minus K
 AND D'.top_neighborhood=D0.top_neighborhood minus K.
Name exists_actual_finset_critical_value_separation_avoiding_with_support.
Do not supply desired g'/K/support/distinctness or an extra chart as premise.
Empty s must work; do not strengthen hs to a vacuous or already-solved input.

Pinned proof prerequisites, readonly:
C=/Users/zeng/Lean4D-worktrees/codex
C/research/git_codex/actual_finite_critical_value_separation/ActualSingleCriticalValueSeparation.lean
 (proof61aff2971385b8790bc5bf87e4c159b4ada66e87)
 already proves exists_actual_shift_avoiding_finite_with_support D p hcrit hband hB.
C/research/git_codex/actual_finite_critical_value_separation/ActualFiniteCriticalValueSeparation.lean
 (same61aff297) is the finite induction TEMPLATE. Import/reuse its single-shift
geometry, do not reprove bump construction. In the insert step avoid the finite
UNION of original B with current values of previous s; all other critical
values are unchanged, retaining previous avoidance. True band support is
pulled back by ModifiedWithin.preimage_Ioo, not silently relabelled.
ActualNativeCriticalValueShift stronger support source e76837b4f8e6c985e988bf7feca169b6a33f9261
is already compiled in its objectbank and accepted chain.

Build officialLean4.35.0, Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679.
Copy C/research/git_codex/actual_original_smooth_buffer_transport/environment-distinct.json
compiler/LEAN_PATH, prepend OWN objects. Use existing objects/imports; no old
library rebuild, entireproject census, generic API inventory or source edits
outside own scope. Actual Lean compilation + all-owned private/generated
standard3 and safety Audit required. No sorry/admit/unsafe/newaxioms/implementedBy.
No claim of indexordering, arbitrarily crossing boundarycritical levels,
Whitney/DET/cancellation/properproduct/Poincare. One useful exact source is enough.
