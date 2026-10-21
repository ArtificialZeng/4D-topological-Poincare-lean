# DS193 existing public selected-sheet API correction

This is a source-grounded reuse correction for root to deliver safely at an author boundary. It has NOT been delivered to or acknowledged by the running DS193 model. No active session, frozen task, target, build script, proof or state was changed. The DS193 exact targets remain unchanged.

The preparation initially checked LevelTransition's forward H→pi/zeta identities and missed the following already PUBLIC reverse helpers in CancelHdB. Do not reprove their one-dimensional uniqueness or flow-add argument. The new raw canonical closed-tube width-family basin producer remains a real missing consumer.

Source: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_cancel_hdB/source/NativeCancelHdB.lean`, SHA256 d63cf78643a22f27208118f22eb15ac1239287faef82e79854a79e2921dddba2, lines321–391. Import `NativeCancelHdB`. Namespace `Poincare4D.NativeRelativeCriticalSwap.CancelHdB`.

Ambient parameters are the same actual capped W, fiveModel, global g, `D : GradientLikeStrip fiveModel g a b crit`, `F : RelativeGradientFlow D`, `q ∈ crit`. Both helpers OMIT the section T2Space P premise. They use the genuinely constructed relative flow, not reference boundaryless D.flow. The unused p/hp parameters are dropped from the actual helper types: their call prefix is `F hq`, not `F hp hq`.

Full source-level type of the first public helper, with its proof omitted and the ambient D/F/q/hq context just described:

```lean
theorem w_eq_sheet_ζ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hkq : (D.chart q hq).k = 1) {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) {σ : ℝ}
    (hσu₀ : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq u₀) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    (hσx : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq (nativeTransverseCoordinates F hq c₂ x)) :
    nativeTransverseCoordinates F hq c₂ x =
      transitionSheet (D:=D) hq ν u₀ (nativeTransverseZeta F hq c₂ x)
```

Full source-level type of the second public helper, with its proof omitted:

```lean
theorem flowedSheet_ζ (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₁ c₂ ν : ℝ} (hν : 0 < ν)
    (hc₂ : c₂ = g q - ν) (hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂) (hc₂ab : c₂ ∈ Ioo a b)
    (hkq : (D.chart q hq).k = 1) {u₀ : Fin 5 → ℝ} (hu₀pos : posPart (D.chart q hq).hk u₀ = 0)
    (hu₀sq : morseNorm 5 u₀ ^ 2 = 2 * ν) {σ : ℝ}
    (hσu₀ : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq u₀) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ nativeTransverseTube F hq lo hi c₂)
    (hσx : 0 < σ * negativeCoordinate (D.chart q hq).hk hkq (nativeTransverseCoordinates F hq c₂ x)) :
    flowedTransitionSheet F hq c₁ c₂ ν u₀ (nativeTransverseZeta F hq c₂ x) = F.flow (g x - c₁) x
```

For the exact DS193 C and closed tube, instantiate with:

- `lo := C.data.lo`, `hi := C.data.hi`.
- `nu := C.data.nu`, `c2 := g q-C.data.nu`, `c1 := g p+C.data.gamma`.
- `hkq := C.data.hkq`, `u0 := C.data.u0`, `sigma := C.sigma`.
- `hnu := C.data.hnu` (Lean spelling below), `c2eq := rfl`, purity `C.data.u_pure`, square `C.data.u_sq`, selected orientation `C.sigma_forward`.
- `hreg : g ⁻¹' Ioo C.data.lo C.data.hi ⊆ F.regularFlowDomain (g q-C.data.nu)` and `hc2ab : g q-C.data.nu ∈ Ioo a b` must be DERIVED from the original hg/hε/hchart/gap via `CancellationBufferTargets.nativeCancellationBuffers` and C.lo_eq/hi_eq/nu_eq. They are not new final-target premises. The already-frozen CanonicalCancelConsts specialization lines45–76 gives the exact pattern.

The following call form uses the actual Lean field spellings; it is a source-faithful instantiation recipe, not a separately compiled new theorem:

```lean
-- buf is the actual nativeCancellationBuffers producer, specialized to SAME raw D/F.
-- hreg and hc₂ab have been derived from buf and the canonical C equalities.
-- hη : 0 < bufferEta D hp hq ε.
-- hxS : x ∈ canonicalClosedMiddleTube D F hp hq C δPrime.
-- hrad : 2*δPrime^2+2*C.data.ν < D.rm q hq^2.
let L := g p+C.data.γ-bufferEta D hp hq ε/2
let H := g q-C.data.ν+bufferEta D hp hq ε/2
have hlo : C.data.lo < L := by
  dsimp [L]
  rw [C.lo_eq, C.gamma_eq]
  linarith
have hhi : H < C.data.hi := by
  dsimp [H]
  rw [C.hi_eq, C.nu_eq]
  linarith
have hxOT := CancelMiddleTube.closedFlowTube_subset_orientedTube
  F hq hg C.data.hkq C.data.hν rfl C.sigma_cases hlo hhi hrad hreg hxS
have hσu : 0 < C.σ * NativeCancelHdBTargets.negativeCoordinate
    (D.chart q hq).hk C.data.hkq C.data.u₀ := C.sigma_forward
have hσx : 0 < C.σ * NativeCancelHdBTargets.negativeCoordinate
    (D.chart q hq).hk C.data.hkq
    (nativeTransverseCoordinates F hq (g q-C.data.ν) x) := hxOT.2
have hw := CancelHdB.w_eq_sheet_ζ F hq hg C.data.hν rfl hreg hc₂ab
  C.data.hkq C.data.u_pure C.data.u_sq hσu hxOT.1 hσx
have hH := CancelHdB.flowedSheet_ζ F hq hg
  (c₁ := g p+C.data.γ) C.data.hν rfl hreg hc₂ab
  C.data.hkq C.data.u_pure C.data.u_sq hσu hxOT.1 hσx
-- hw is exactly DS193's selected-sheet coordinate equality.
-- hH.symm is exactly DS193's F.flow(gx-c1)x = flowedTransitionSheet(zeta x).
```

`negativeCoordinate hk hkq y` is literally `negPart hk y ⟨0,by omega⟩` (NativeCancelHdBTarget.lean:34–35), as are C.data.qUq/CancelModel.uq up to proof irrelevance. No mathematical orientation change is needed; a `change`/definitional simplification can resolve presentation differences.

Scope of reuse: hw and hH hold for every actual oriented-tube point; no bound on zeta or FullCancelConsts is a helper input. DS193 still needs the actual closed-tube-to-oriented-tube specialization, the <=deltaPrime bound from its q-norm/level equation, the internally selected positive delta0 ceiling from DS192, and the whole closed-tube actual p-basin conclusion. In particular retain the lower height face where gx-c1 may be negative and use the already proved all-real-time basin invariance. Do not add a nonnegative-time premise or erase boundaries.

No assertion that the running author has seen or used this note. Root may deliver it on a safe same-session continuation if still useful; if the author has already reused these exact helpers, no repeat is needed. Human expert NOT_REVIEWED; original theorem NOT_COMPLETE.
