# Supported original triangular path — exact existing flow supplier

2026-10-22 UTC. **Docs-only bounded source check; no new Lean theorem or compilation claimed.** No foreign edits, model calls or Git operations. The physical target remains native dimension4; the localization below is in the actual Euclidean coordinate space ℂ×ℂ, so its boundaryless coordinate model is legitimate and is not an extra Boundaryless assumption on the original X/W.

## Decision: reuse the theorem already proving the proposed construction

Do **not** start another compactly supported time-dependent-flow development. The exact useful theorem already exists, including fixed-set preservation and equality on an **open neighborhood** of the compact set:

`Diffeomorph.exists_contDiff_compact_isotopy_eqOn_preserving_linear_map`

in DG `DifferentialGeometry/Topology/Diffeomorph/CompactLocalIsotopy.lean:211–255` (prefix DG below). Its actual assumptions and conclusion are:

```lean
(H : ℝ → (E ≃ₘ[ℝ] E))
(hH : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2))
(hHi : ContDiff ℝ ∞ (fun z : ℝ × E => (H z.1).symm z.2))
(L : E →L[ℝ] F) (hL : ∀ t x, L (H t x) = L x)
{A : Set E} (hfixed : ∀ t, EqOn (H t) id A)
{a b : ℝ} {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
(htrace : ∀ t ∈ Icc a b, ∀ x ∈ K, H t x ∈ O) :
∃ V : Set E, IsOpen V ∧ K ⊆ V ∧
 ∃ Φ : ℝ → (E ≃ₘ[ℝ] E),
  ContDiff ℝ ∞ (fun z : ℝ × E => Φ z.1 z.2) ∧
  ContDiff ℝ ∞ (fun z : ℝ × E => (Φ z.1).symm z.2) ∧
  Φ a = Diffeomorph.refl 𝓘(ℝ,E) E ∞ ∧
  (∀ t ∈ Icc a b, ∀ x ∈ V, Φ t (H a x) = H t x) ∧
  (∀ t, EqOn (Φ t) id A ∧ EqOn (Φ t).symm id A) ∧
  (∀ t x, L (Φ t x) = L x) ∧
  ∃ S : Set E, IsCompact S ∧ S ⊆ O ∧ ∀ t,
    EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ
```

E needs NormedAddCommGroup, real NormedSpace and FiniteDimensional, F the corresponding normed real-space classes. No compact-source manifold, embedding-certificate, global chart, target orientation, or successful-localization premise is present.

## Actual C4 input and direct frozen consumer to implement

C4 scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_triangular_plumbing_isotopy/source/TriangularPath.lean`, namespace `Poincare4D.ActualTriangularPlumbingIsotopy`:

- actual definition `triangularPath C t := triangularLift ((1-Real.smoothTransition t) • C.A) (normalPath C t)`;
- `triangularPath_joint_smooth C` proves joint C∞ forward AND inverse;
- `triangularPath_before C 0 le_rfl` gives exactly `C.Lambda`;
- all paths fix every `(u,0)` (direct triangularLift formula/map_zero, also exact frozen raw target);
- `triangularPath_after_formula C 1 le_rfl` gives `(u,reflection C w)` with actual determinant sign.

C4 author reports ALL93 and exact ActualGPair consumer; the code used here was read and hash-pinned, without repeating its gates.

The following actual consumer is a correct bounded target, not an already proved declaration. Ambient=`ℂ×ℂ`; `TriangularChange`, `triangularPath` are the ORIGINAL definitions. No selected path or desired ambient isotopy is an input:

```lean
∀ (C : ActualGlobalPlumbingCompatibility.TriangularChange)
  (K U : Set (ℂ × ℂ)) (hK : IsCompact K) (hU : IsOpen U)
  (htrack : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K,
    ActualTriangularPlumbingIsotopy.triangularPath C t x ∈ U),
 ∃ V : Set (ℂ × ℂ), IsOpen V ∧ K ⊆ V ∧
 ∃ Φ : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)),
  ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => Φ p.1 p.2) ∧
  ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (Φ p.1).symm p.2) ∧
  Φ 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ ∧
  (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ V,
    Φ t (C.Lambda x) = ActualTriangularPlumbingIsotopy.triangularPath C t x) ∧
  (∀ t u, Φ t (u,0) = (u,0) ∧ (Φ t).symm (u,0) = (u,0)) ∧
  ∃ Q : Set (ℂ × ℂ), IsCompact Q ∧ Q ⊆ U ∧ ∀ t,
    EqOn (Φ t) id Qᶜ ∧ EqOn (Φ t).symm id Qᶜ
```

Instantiation: `H t := (triangularPath C t).toDiffeomorph`, `A := range (fun u:ℂ => (u,0))`, auxiliary conserved map `L := (0 : Ambient →L[ℝ] ℝ)`, `a=0,b=1`. Mathlib `ContinuousLinearEquiv.toDiffeomorph` is the actual existing conversion. The inverse matching on the moving compact set then follows from Φ's inverse law, not an extra assumption.

**Necessary normalization:** Φ₀=id whereas C4 starts at C.Lambda, generally not id. The true conclusion is Φₜ(C.Lambda x)=Lₜx, or Φₜy=Lₜ(C.Lambda⁻¹y) on C.Lambda(V). Claiming Φₜx=Lₜx with Φ₀=id on arbitrary K would be wrong. Both signs are retained; localization does not convert an orientation-reversing Lambda itself into a compactly supported id-isotopy.

A genuine small-room producer can remove htrack from an ORIGINAL-data task: given C and U open containing0, use compact time Icc01 and joint continuity at `(t,0)` to choose ε>0 with **all** `triangularPath C t '' closedPolydisk ε ⊆ U`, then apply this consumer with K=closedPolydisk ε. This shrinks the matched compact set. It does not assert arbitrary large K fits arbitrarily small U.

## Actual velocity/cutoff/flow chain already in that supplier

`CompactLocalIsotopy` builds φ(t,x)=(t,Hₜx), with true inverse(t,Hₜ⁻¹x), and applies its corresponding PartialDiffeomorph theorem. The field is literally `(fderiv ℝ φ (φ.symm z) (1,0)).2`, hence ∂ₜHₜ(Hₜ⁻¹x). It proves that field vanishes on A from hfixed plus inverse-reflection of A.

`DifferentialGeometry/Topology/Diffeomorph/LocalFlowExtension.lean` exports `Diffeomorph.exists_contDiff_compact_isotopy_eqOn_integralCurve_of_mem_submodule`. It chooses a smooth compact **spacetime** bump equal1 near the compact tracked set using `DifferentialGeometry.Analysis.exists_bump_compact`, multiplies the actual velocity, then calls the true nonautonomous flow. Thus there is no invalid pointwise cutoff interpolation of diffeomorphisms, and no missing temporal compactness requirement.

`DifferentialGeometry/Topology/Diffeomorph/TimeDependentFlow.lean` supplies actual `Diffeomorph.timeDependentFlow`, `contDiff_timeDependentFlow`, `contDiff_timeDependentFlow_symm`, `timeDependentFlow_eqOn_Icc`, `timeDependentFlow_apply_eq_self_of_forall_eq_zero`, and `timeDependentFlow_eqOn_compl_image_tsupport`. It proves full diffeomorphisms, uniqueness along tracked curves, fixed-set preservation and one compact projected spatial support. These exact existing proofs already solve the analytical proposal in the parent request; do not reprovision them under new names.

## What remains for the actual relative port consumer

This localization DOES give a correct relative coordinate change and exact open-germ matching. It does not on its own standardize the original finite block's whole attaching diagram:

1. **Actual track placement:** choose the actual compact normalization region K for each G.jets.left/right change and a genuine larger open coordinate room U containing its ENTIRE time track, within the actual source/normal bounds. If a fixed original port collar must stay unchanged, require that collar disjoint U (or the eventual compact support), not merely disjoint K. With arbitrary prescribed K/U this is not automatic.
2. **Source coordinate version:** conjugate Φ by C.Lambda to obtain Ψₜ=C.Lambda⁻¹∘Φₜ∘C.Lambda. On V it equals C.Lambda⁻¹∘Lₜ and fixes the same zero section. This gives `oldBranch(Ψₜ p)=H0(Lₜp)` on actual plateau rooms, provided the whole moved arguments remain in the original G.delta/G.rho room. The inverse-path convention is available by swapping Ψ and Ψ⁻¹; state which one the consumer uses.
3. **Global source domain and ports:** separately chosen branch coordinate diffeomorphisms must have compact support INSIDE the disjoint original branch parameter rooms; then extension by identity preserves the original compact parameter domain and entire outer attaching mark. Actual support containment, not only axis fixation, is needed for this extension. Two paths on the source branches do not define two independent ambient-X isotopies on their overlapping image; the global quotient transition must be conjugated coherently.
4. **Finite gluing/standard signs:** localizing each original Lambda path does not prove the two endpoint determinant signs equal, move the actual finite source holes to the FiniteKinkPorts positions, identify rounded local bodies, or establish the original full port equations with the standard Space sign. These remain the correctly recorded next geometric leaves.

Recommendation: reuse the one existing supported-isotopy theorem immediately for an exact C4 consumer (small proof), then spend the actual new engineering effort on **same G finite room/track/support placement and consequent port equations**. No new ODE/ambient-isotopy architecture is justified. For pointwise protection of the entire physical source axis the fixed-set output suffices; it does not imply identity on a neighborhood of that axis.

## Evidence and scope limits

DG prefix: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/`. Read only the exact named files/ranges, plus the Mathlib conversion and C4's actual path/consumer. `SOURCE_PINS.json` binds them. Existing theorem source is a reuse candidate; this note did not run a fresh official435 build or axiom census for that DG module. The actual consumer must compile and pass normal std3/safety/source-binding before acceptance. No whole finite-model homeomorphism, zero framing, Whitney move, DET or Poincare theorem is asserted.
