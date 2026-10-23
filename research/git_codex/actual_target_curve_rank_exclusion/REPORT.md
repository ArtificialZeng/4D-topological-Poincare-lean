# Actual target-curve native rank exclusion

The original arbitrary half-space-charted four-manifold X is retained. The package constructs the actual smooth function `theta u = ((u.val 2)+1)/2` on the canonical `CellBoundary 3`, proves `range theta = Icc 0 1`, and proves that native mixed surjectivity of the given beta against `gamma ∘ theta` on `C × univ` excludes every coincidence `beta z = gamma t` for `z∈C` and `t∈Icc 0 1`.

Import `TargetCurveRankCore` for the convenient APIs, or `TargetCurveRankMain` for the complete frozen target. Namespace: `Poincare4D.ActualTargetCurveRankExclusion`.

- `theta : CellBoundary 3 → ℝ`, with its literal affine third-coordinate definition.
- `smooth_theta : ContMDiff SphereModel 𝓘(ℝ, ℝ) ∞ theta`.
- `range_theta : Set.range theta = Set.Icc (0 : ℝ) 1`.
- `target_curve_disjoint_of_native_mixed β γ hβ hγ C hC` gives `∀ z ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, β z ≠ γ t`.
- `targetCurveRankExclusionTarget_holds` proves the entire frozen conjunction and arbitrary-X telescope.

The explicit inputs are only the original topological/charted-half-space/IsManifold structure on X, the given globally smooth beta and gamma, C, and the existing `NativeMixedSurjectiveOn β (γ ∘ theta) (C × univ)` condition. No Hausdorff/compactness, source curve, success chart, intersection-line, regular sphere-map, or avoidance premise is added. In particular gamma is an arbitrary fixed target curve `ℝ → X`; it is not constrained to factor through the disk beta.

## Genuine construction and derivative argument

Smoothness of theta composes the existing canonical smooth sphere inclusion with the real continuous linear third-coordinate projection and the affine scalar map. Range containment follows from the unit norm. For any t∈[0,1], put a=2t−1 and use the actual sphere vector `(sqrt(1−a²),0,a)` to realize theta=t. This proves both endpoints and all intermediate parameters, rather than assuming a parameter cover.

At q=(z,u), the actual native `mfderiv_comp` chain rules identify the mixed derivative with

`(v,w) ↦ A(v) − B(L(w))`,

where A is the disk derivative, B is the derivative of the SAME gamma at theta(u), and L is the derivative of theta at u. It factors through `ℂ × ℝ`, of real dimension three. Surjectivity would induce a surjection from that three-dimensional space onto the original four-dimensional tangent model, contradicting `LinearMap.finrank_le_finrank_of_surjective`. No global target chart, Euclidean substitute target, or ambient tangent trivialization is constructed.

The final theorem takes any hypothetical coincidence at t∈[0,1], realizes t by the actual theta, and contradicts the supplied native mixed-surjectivity condition at that same coincidence. The inherited mixed models and `NativeMixedSurjectiveOn` are unchanged.

## Scope and downstream boundary

This packet discharges rank exclusion and the full smooth parameter cover. It does not produce a relative disk replacement or native mixed transversality; root's finite target-curve preparation consumes this theorem with the separate movable finite-sheet producer. No embedded Whitney theorem, DET, smooth isotopy, or unconditional Freedman/Poincare theorem is claimed. Original geometry, signed pairing and simultaneous boundary-data obligations elsewhere remain unaffected. Prior ledger/source proofs and all supplier sources were left unchanged.

The frozen Target hash is `d55f347803fee87910d0122b7882731051523e3428776c14d45b470329002bef`. `TargetCurveRankRaw` contains its literal full proposition body. The final author gate verifies exact Target/Main/Raw type equality, every owned declaration including private/generated declarations, standard-three transitive axioms and safety. See `VALIDATION.json` for exact final receipts, counts and hashes. Independent semantic acceptance is not claimed by this author gate.

The bounded official wrapper and existing supplier objects were reused. The final environment corrects inherited descriptive scope fields; its executable, import roots and watchdog settings are unchanged. The complete six-module chain was then compiled under that one recorded environment. The earlier successful receipts remain as development history, including the initial unused-tactic warning removed before the final chain. No supplier/global rebuild was performed. This is the current checkpoint; no successor proof scope is started.
