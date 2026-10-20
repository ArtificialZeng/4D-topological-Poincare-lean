# SAME original q radial-shell field: compiled local checkpoint

Status: author-compiled local mathematical checkpoint; global exterior patch and protected crossing remain open. Four mathematical modules plus the all-owned audit compile on official Lean 4.35.0, with zero warnings. All 60 owned declarations (including generated helpers) use only `propext`, `Classical.choice`, `Quot.sound`; audit also rejects owned axioms, unsafe, partial and implementedBy. Exact source hashes and receipts are in verification.json. No unchanged reference was recompiled.

## Actual construction

For Euclidean split coordinates p=(u,v), `splitRegular` is exactly u≠0 and v≠0. `radialField p` is

```
(-(2*‖u‖²)⁻¹ • u, (2*‖v‖²)⁻¹ • v).
```

The field is C∞ at every such p and C∞ on this open set. Direct Frechet calculus proves

```
d[c+(‖v‖²-‖u‖²)/2](radialField)=1,
d[‖u‖²+‖v‖²](radialField)=0.
```

`modelRadialField hk` recombines exactly these negative/positive Euclidean coordinate vectors into the original MorseModel. The model itself has its existing Pi norm; no false substitution of that norm for the Euclidean Morse norm is made. The compiled Morse-normal-form and Morse-norm derivative statements use the actual split decomposition lemmas.

Let Dq be the SAME original `MorseChart 5 2 two_le_five c fiveModel g`. No new chart is chosen. The open model shell is

```
modelShell Dq = {y | morseNorm 5 y² < chartComplementRadius Dq² ∧
  splitCoordinates two_le_five y ∈ splitRegular}.
actualShell Dq = Dq.χ '' modelShell Dq.
```

Here chartComplementRadius=min(Dq.R,Dq.smoothRadius)/2, exactly the prior original local-complement radius, so it equals twice the original handleRadius. Source membership and actual smooth-radius bounds are proved from this radius, not assumed as output certificates.

The actual ambient native tangent field is defined by the actual native derivative:

```
chartRadialField Dq x : TangentSpace nativeModel x :=
  mfderiv 𝓘(ℝ,MorseModel 5) nativeModel Dq.χ (Dq.χ.symm x)
    (modelRadialField two_le_five (Dq.χ.symm x)).
```

The definition is a total dependent function for Lean; the smoothness and rate claims are restricted to the genuine open actualShell. Nothing asserts smoothness across either excluded split axis or a smooth zero extension. The native target model is used directly in the derivative, rather than silently confusing its Euclidean5 tangent space with the reindexed fiveModel tangent space.

## Exact terminal API

Namespace: `Poincare4D.ActualCriticalShellField`.

All statements are on the SAME literal W=`CappedCylinder (U:Set P)` and SAME original g. They retain the original topological/charted P data. The smooth tangent-section statements additionally require `[IsManifold 𝓘(ℝ,Euclidean4) ∞ P]`; this smooth-P premise remains explicit.

```
contMDiffOn_actualRadialField (Dq : MorseChart 5 2 two_le_five c fiveModel g) :
  ContMDiffOn nativeModel nativeModel.tangent ∞
    (fun z => (⟨z,chartRadialField Dq z⟩ : TangentBundle nativeModel W))
    (actualShell Dq)

original_dg_actualRadialField (D₀ : OriginalMorseData U g f₀ f₁)
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {x : W} (hx : x ∈ actualShell Dq) :
  (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (chartRadialField Dq x) : ℝ) = 1

original_dRadiusSq_actualRadialField
    (Dq : MorseChart 5 2 two_le_five c fiveModel g)
    {x : W} (hx : x ∈ actualShell Dq) :
  (mfderiv nativeModel 𝓘(ℝ,ℝ) (actualRadiusSq Dq) x
    (chartRadialField Dq x) : ℝ) = 0
```

`actualRadiusSq Dq x = morseNorm 5 (Dq.χ.symm x)²` uses the SAME original inverse chart. No purported conserved quantity is supplied as a premise.

`inverseChart_radialField Dq hy` proves the native derivative of that inverse chart, applied to the actual pushed vector at χ(y), recovers exactly `modelRadialField two_le_five y`. The original dg identity uses D₀.smooth, the true native chart chain rule, and the original Dq.normalForm_on on an actual open neighbourhood; it does not infer dg from an unrelated model certificate.

Finally

```
joint_actualShell_native_interior (F : JointFamily U g f₀ f₁ a b N)
    (q : {x : W | g x∈Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : F.interior.k q = 2) {x : W}
    (hx : x∈actualShell (indexTwoChart (F.interior.D q) hq)) :
  nativeModel.IsInteriorPoint x
```

internally obtains chart-native-interior geometry from the SAME original family q chart and the already proved genuine reindexing equality. No final assumed shell-interior certificate remains.

## Build and audit boundary

Final receipt files are listed in verification.json. The all-owned audit is build/Audit-001.log, counts 27+9+12+12=60. Audit enumerates module ownership in the environment, including generated/private constants, then collects transitive axioms and rejects forbidden declaration flags. Only new source modules were compiled. Previous actual complement and thick-tube-clearance imports reuse their author-compiled banks.

## Exact remaining global supplier

The local field is not a global compact smooth end-tangent field and gives no full flow. Root owns the next separate global patch. The precise existing original exterior supplier is

```
NativeRelativeCriticalSwap.exists_native_regular_background
  (D : OriginalMorseData U g f₀ f₁) {a b : ℝ}
  (K : Set W) (hK : IsCompact K)
  (hband : ∀x∈K,g x∈Icc a b)
  (hreg : ∀x∈K,¬IsCriticalPointAt nativeModel g x)
  (hB : ∀x:P,f₀ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
  (hT : ∀x:U,f₁ x∈Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
  Nonempty (NativeRegularBackground U g K)
```

in research/git_codex/native_relative_critical_swap/NativeRegularBackground.lean. It retains smooth P and T2 P. Its output contains an actual globally smooth native V, compact tsupport, dg(V)=-1 on K, global rate bounds [-1,0], and derivative of original BoundaryCompatibleSeed.height U equal to zero on both physical-end sets. Negating V gives exterior rate +1. Its separately constructed charts are not being substituted for Dq.

The substantive next step is a genuine smooth cutoff/convex patch to this SAME-Dq local field on a protected radial shell, with exact field equality near the fixed total-Morse-radius barrier proved as output. Choose the original safe compact set and smaller excluded q ball from the actual whole-belt clearance/barrier producer. Preserve dg=1 and native physical-end tangency by the real patch construction. Then derive complete native flow, prove the protected trajectories cannot cross the barrier, and use integral-curve uniqueness to match the existing local asymmetric track on an OPEN overlap. No field, flow, shell-match or trajectory-safety certificate should be a final substitute input.

No original energies, original normal coordinates or physical ends were altered here. No regular band through q, whole p-belt transport, original attachment compatibility, working-level group, Whitney/DET/cancellation/product or Poincare conclusion is claimed.
