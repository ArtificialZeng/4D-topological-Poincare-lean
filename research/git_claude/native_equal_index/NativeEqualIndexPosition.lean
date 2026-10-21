import ActualNativeGeneralPosition
import NativeEqualIndexSard

/-!
# CL-NATIVE-EQUAL-INDEX, CP1–CP2: the actual equal-index (index-one) pair perturbation

Root dispatch `0210928e3`, CP1 and CP2. The context is EXACTLY that of Codex's frozen actual native producer
`Poincare4D.NativeRelativeCriticalSwap.exists_native_gradient_generalPosition`
(`ActualNativeGeneralPosition.lean`, `ff37ddebe`). The objects are the original physical-boundary five-manifold
`W = CappedCylinder (U : Set P)` with its two physical ends `range (bottom U)` and `range (top U)`, the original `g`,
the original `D`, and the actual `F : RelativeGradientFlow D`. No `Boundaryless` instance is used, and `W` is never
replaced by its interior.

* **CP1, `exists_native_gradient_generalPosition_index_one`.** Its type is the COMPLETE type of the producer. The ONLY
  change is that the strict input `hidx : morseIndex fiveModel g q < morseIndex fiveModel g p` is replaced by
  `hkq : (D.chart q hq).k = 1` and `hkp : 1 ≤ (D.chart p hp).k`. In particular, `p` and `q` may BOTH have index one.
  - The proof is the producer's proof, copied verbatim, except at one place: its unique strict-index use (the `hlt`
    derivation and the strict Sard call `F.exists_sard_z … hlt …`) is replaced by the CP0 witness
    `exists_sard_z_index_one`, which avoids the finite actual image.
  - `build/cp1-diff-vs-producer.txt` is the full diff against the frozen producer.
  - **Audit:** after the replacement, no `hidx`, `hlt` or `morseIndex` hypothesis is in scope. The downstream
    consumers (`twisted`, `disjoint_spheres_twisted`, `leftSphere_twisted`, `exists_relative_gradient_flow`,
    `exists_tube_disjoint`, `exists_small_radius`, `shrink₂`, `flow_image_eq_of_agree_levels`,
    `nocommon_of_agree`) therefore cannot use a strict index. The compiled proof checks this.
* **CP2.**
  - `end_not_mem_chartBall` and `flow_eq_on_ends_of_V_eq`: genuine local-uniqueness relative preservation on the two
    physical ends. Pointwise `V` equality on the ends, together with the actual end invariance `F₂.ends`, makes every
    end trajectory of `F₂` an integral curve of the old field. The existing native local uniqueness
    `NativeFlow.integralCurveAt_eventuallyEq` then gives a clopen agreement set in `ℝ`. Tangency is not substituted
    for equality.
  - `exists_native_gradient_generalPosition_both_index_one`: the transparent specialization with BOTH chart indices
    equal to one. Its output keeps the actual `D'` and `F'`, the physical-end tangency, all support and `V` laws, the
    spheres, the all-real-time small-ball avoidance and the thick tubes. It also adds `F'.flow t x = F.flow t x` for
    every `t` and every point `x` of the two physical ends.
  - `exists_native_gradient_generalPosition_morseIndex_one`: the same statement, indexed by `morseIndex`, through the
    chart field `hkidx`.

**Namespace.** Everything lives in the NEW sub-namespace `Poincare4D.NativeRelativeCriticalSwap.EqualIndex`.
Name resolution then prefers the native declarations exactly as in the frozen producer. A plain `open` would make
the native lemmas ambiguous with their `Boundaryless` reference namesakes in `GradientLikeStrip` (for example
`disjoint_spheres_twisted`), and that overload search times out. No Codex declaration is changed.

This is ONE real local pair perturbation. It does NOT prove the finite all-pairs equal-index separation stage, the
positive-time arm avoidance of `leftSphere_direct`, global `armsAgree`, the bridge, cancellation, working-level SC,
the proper product, or Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.EqualIndex
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **CP1: the actual equal-index pair perturbation.** This is Codex's actual native producer
`exists_native_gradient_generalPosition` with its COMPLETE output. Its only strict input `hidx` is replaced by
`hkq : (D.chart q hq).k = 1` and `hkp : 1 ≤ (D.chart p hp).k`, so `p` and `q` may both have index one. The proof is
the producer's proof verbatim, except that its unique strict-index Sard witness is replaced by the CP0 finite-image
witness `exists_sard_z_index_one`. -/
theorem exists_native_gradient_generalPosition_index_one (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {D : GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (htan:NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x) {p q : (CappedCylinder (U:Set P))} (hp : p ∈ crit) (hq : q ∈ crit) (hpq : p ≠ q)
    (hkq : (D.chart q hq).k = 1) (hkp : 1 ≤ (D.chart p hp).k) {ε c : ℝ} (hε : 0 < ε)
    (hr₀p : (D.chart p hp).r₀ ^ 2 < 2 * ε) (hr₀q : (D.chart q hq).r₀ ^ 2 < 2 * ε)
    (hrmp : 24 * ε < D.rm p hp ^ 2) (hrmq : 4 * ε < D.rm q hq ^ 2)
    (hc : g p + 8 * ε < c) (hcq : c < g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + ε) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp') :
    ∃ (D' : GradientLikeStrip fiveModel g a b crit) (F':RelativeGradientFlow D'),
      NativeFlow.TangentToEnds U (toNativeField D'.V) ∧
      (∀ p' hp', (D'.chart p' hp').χ = (D.chart p' hp').χ ∧
        (D'.chart p' hp').k = (D.chart p' hp').k ∧ (D'.chart p' hp').R = (D.chart p' hp').R ∧
        (D'.chart p' hp').R' = (D.chart p' hp').R') ∧
      (∀ p' hp', (D'.chart p' hp').r₀ ≤ (D.chart p' hp').r₀) ∧
      D'.rm p hp ^ 2 = 8 * ε ∧ (∀ p' hp', p' ≠ p → D'.rm p' hp' = D.rm p' hp') ∧
      (∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
        x ∉ (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' → D'.V x = D.V x) ∧
      (∀ x, (g x ≤ g p + 4 * ε ∨ g p + 8 * ε ≤ g x) →
        x ∉ (D.chart p hp).χ '' {y | morseNorm 5 y ≤ (D.chart p hp).r₀ / 2} →
        x ∉ (D.chart q hq).χ '' {y | morseNorm 5 y ≤ (D.chart q hq).r₀ / 2} → D'.V x = D.V x) ∧
      F'.leftSphere q hq ε c = F.leftSphere q hq ε c ∧
      Disjoint (F'.rightSphere p hp ε c) (F'.leftSphere q hq ε c) ∧
      ∃ r', 0 < r' ∧ (D'.chart p hp).r₀ < r' ∧ (D'.chart q hq).r₀ < r' ∧ r' ^ 2 < ε ∧
        (∀ x ∈ (D'.chart p hp).χ '' {y | morseNorm 5 y < r'}, ∀ t,
          F'.flow t x ∉ (D'.chart q hq).χ '' {y | morseNorm 5 y < r'}) ∧
        ∃ δ, 0 < δ ∧ δ ≤ ε ∧ r' ^ 4 ≤ 2 * ε * δ ∧
          Disjoint (F'.flow (g p + ε - c) '' ((D'.chart p hp).χ '' D'.rightTube p hp ε δ))
            (F'.flow (g q - ε - c) '' ((D'.chart q hq).χ '' D'.leftTube q hq ε δ)) := by
  have hpa : a < g p := (D.f_mem_Ioo p hp).1
  have hqb : g q < b := (D.f_mem_Ioo q hq).2
  have hpq' : q ≠ p := Ne.symm hpq
  have hrmp0 := D.rm_pos p hp
  have hrmq0 := D.rm_pos q hq
  have hrmpR : D.rm p hp ^ 2 ≤ (D.chart p hp).R ^ 2 := pow_le_pow_left₀ hrmp0.le (D.hrm p hp).2 2
  have hrmqR : D.rm q hq ^ 2 ≤ (D.chart q hq).R ^ 2 := pow_le_pow_left₀ hrmq0.le (D.hrm q hq).2 2
  have hr₀p0 := (D.chart p hp).hr₀
  have hr₀q0 := (D.chart q hq).hr₀
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 8 * ε := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ε := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hρ : 0 < ρ := by rw [hρdef]; exact hε
  have hsupp : 2 * η + 18 * ρ ^ 2 / η < (D.chart p hp).R ^ 2 := by
    rw [hρdef, hηdef]
    have : 18 * ε ^ 2 / (8 * ε) = 9 * ε / 4 := by field_simp; ring
    rw [this]; linarith
  have hηrm : η ≤ D.rm p hp ^ 2 := by rw [hηdef]; linarith
  have hr₀η : 4 * (D.chart p hp).r₀ ^ 2 < η := by rw [hηdef]; linarith
  have hεη : ε ≤ η / 2 := by rw [hηdef]; linarith
  have hr₀ε : (D.chart p hp).r₀ ^ 2 ≤ 8 * ε := by linarith
  have hB : 2 * η + ρ ^ 2 / ε < D.rm p hp ^ 2 := by
    rw [hρdef, hηdef]
    have : ε ^ 2 / ε = ε := by field_simp
    rw [this]; linarith
  have hεq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by linarith
  have hεp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by linarith
  have hηc : g p + η < c := by rw [hηdef]; exact hc
  have hlevη : ∀ y, g y ∈ Icc (g p + η) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp' :=
    fun y hy => hlev y ⟨by rw [hηdef] at hy; linarith [hy.1], hy.2⟩
  obtain ⟨z, hzρ, hzF⟩ := exists_sard_z_index_one F p hq ε c η hp hkq hkp hρ
  have hz : ‖z‖ ≤ ρ := hzρ.le
  obtain ⟨Dt, hDt⟩ : ∃ Dt : GradientLikeStrip fiveModel g a b crit,
    twisted (z := z) hf hη hρ hsupp hηrm hr₀η = Dt := ⟨_, rfl⟩
  have hDtchart : Dt.chart = D.chart := by rw [← hDt]; rfl
  have hDtrmp : Dt.rm p hp = Real.sqrt η := by rw [← hDt]; exact twisted_rm_self _ _ _ _ _ _
  have hDtrmq : ∀ p' hp', p' ≠ p → Dt.rm p' hp' = D.rm p' hp' := fun p' hp' h => by
    rw [← hDt]; exact twisted_rm_of_ne _ _ _ _ _ _ hp' h
  have hDtsmall : ∀ p' hp', Dt.smallBall p' hp' = D.smallBall p' hp' := fun p' hp' => by
    rw [← hDt]; rfl
  have hDtV_ge : ∀ x, g p + η ≤ g x → Dt.V x = D.V x := fun x hx => by
    rw [← hDt]; exact twistedV_eq_of_level_ge hη hρ hsupp hx
  have hDtV_le : ∀ x, g x ≤ g p + η / 2 → Dt.V x = D.V x := fun x hx => by
    rw [← hDt]; exact twistedV_eq_of_level_le hη hρ hsupp hx
  have hDtV_out : ∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → Dt.V x = D.V x :=
    fun x hx => by rw [← hDt]; exact twistedV_of_notMem hx
  have htanDt : NativeFlow.TangentToEnds U (toNativeField Dt.V) := by
    intro x hx
    have hbdy : x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U];exact hx
    have hpout : x∉(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
      intro hm
      exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hint p hp x hm) hbdy
    have heq := congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hDtV_out x hpout)
    rw [show toNativeField Dt.V x=toNativeField D.V x from heq]
    exact htan x hx
  obtain ⟨Ft⟩ := exists_relative_gradient_flow Dt htanDt
  have hsep : Disjoint (Ft.rightSphere p hp ε c) (Ft.leftSphere q hq ε c) := by
    subst Dt
    exact disjoint_spheres_twisted (F:=F) (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η
      hq hε hεη hr₀ε hz hB hεq hηc hcq hlevη hzF
  have hleft : Ft.leftSphere q hq ε c=F.leftSphere q hq ε c := by
    subst Dt
    exact leftSphere_twisted (F:=F) (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η hq hεq hηc hcq.le
  have hDtrmp2 : Dt.rm p hp ^ 2 = 8 * ε := by
    rw [hDtrmp, Real.sq_sqrt hη.le, hηdef]
  have hDtrmq2 : Dt.rm q hq = D.rm q hq := hDtrmq q hq hpq'
  obtain ⟨δ₀, hδ₀, htube₀⟩ := Ft.exists_tube_disjoint p hp q hq hε (by rw [hDtchart]; exact hεp)
    (by rw [hDtchart]; exact hεq) hsep
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δ₀ ε := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min hδ₀ hε
  have hδε : δ ≤ ε := by rw [hδdef]; exact min_le_right _ _
  have hδδ₀ : δ ≤ δ₀ := by rw [hδdef]; exact min_le_left _ _
  have htube : Disjoint (Ft.flow (g p + ε - c) '' ((Dt.chart p hp).χ '' Dt.rightTube p hp ε δ))
      (Ft.flow (g q - ε - c) '' ((Dt.chart q hq).χ '' Dt.leftTube q hq ε δ)) := by
    refine htube₀.mono (image_mono (image_mono fun y hy => And.intro hy.1 (hy.2.trans hδδ₀)))
      (image_mono (image_mono fun y hy => And.intro hy.1 (hy.2.trans hδδ₀)))
  obtain ⟨r', hr', hr'p, hr'q, hr'ε, hr'δ⟩ := exists_small_radius hr₀p0 hr₀q0 hε
    (show 0 < 2 * ε * δ by positivity)
  have hr₁ : 0 < r' / 2 := by positivity
  have hle₁ : r' / 2 ≤ (Dt.chart p hp).r₀ := by rw [hDtchart]; linarith
  have hle₂ : r' / 2 ≤ (Dt.chart q hq).r₀ := by rw [hDtchart]; linarith
  obtain ⟨D', hD'⟩ : ∃ D' : GradientLikeStrip fiveModel g a b crit,
    shrink₂ (D := Dt) hf hp hq hpq' hr₁ hle₁ hr₁ hle₂ = D' := ⟨_, rfl⟩
  have hχ : ∀ p' hp', (D'.chart p' hp').χ = (Dt.chart p' hp').χ := fun p' hp' => by
    rw [← hD']; rfl
  have hk : ∀ p' hp', (D'.chart p' hp').k = (Dt.chart p' hp').k := fun p' hp' => by
    rw [← hD']; rfl
  have hR : ∀ p' hp', (D'.chart p' hp').R = (Dt.chart p' hp').R := fun p' hp' => by
    rw [← hD']; rfl
  have hR' : ∀ p' hp', (D'.chart p' hp').R' = (Dt.chart p' hp').R' := fun p' hp' => by
    rw [← hD']; rfl
  have hrm : D'.rm = Dt.rm := by rw [← hD']; rfl
  have hr₀p' : (D'.chart p hp).r₀ = r' / 2 := by
    rw [← hD']; exact shrink₂_r₀_p _ _ _ _ _ _ _ _
  have hr₀q' : (D'.chart q hq).r₀ = r' / 2 := by
    rw [← hD']; exact shrink₂_r₀_q _ _ _ _ _ _ _ _
  have hr₀' : ∀ p' hp', p' ≠ p → p' ≠ q → (D'.chart p' hp').r₀ = (Dt.chart p' hp').r₀ :=
    fun p' hp' h1 h2 => by rw [← hD']; exact shrink₂_r₀_of_ne _ _ _ _ _ _ _ _ hp' h1 h2
  have hsmall : ∀ p' hp', D'.smallBall p' hp' ⊆ Dt.smallBall p' hp' := fun p' hp' => by
    rw [← hD']; exact smallBall_shrink₂_subset _ _ _ _ _ _ _ _ p' hp'
  have hεp' : (Dt.chart p hp).r₀ ^ 2 < 4 * ε := by rw [hDtchart]; linarith
  have hεq' : (Dt.chart q hq).r₀ ^ 2 < 4 * ε := by rw [hDtchart]; linarith
  have hV : ∀ x, g p + ε / 2 ≤ g x → g x ≤ g q - ε / 2 → D'.V x = Dt.V x := fun x hx1 hx2 => by
    rw [← hD']; exact shrink₂_V_eq _ _ _ _ _ _ _ _ hεp' hεq' hx1 hx2
  have hV_out : ∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      x ∉ (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' → D'.V x = Dt.V x :=
    fun x hxp hxq => by
      rw [← hD']
      exact shrink₂_V_of_notMem _ _ _ _ _ _ _ _ (by rw [hDtchart]; exact hxp)
        (by rw [hDtchart]; exact hxq)
  have htan' : NativeFlow.TangentToEnds U (toNativeField D'.V) := by
    intro x hx
    have hbdy : x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U];exact hx
    have hout (r) (hr:r∈crit) : x∉(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' := by
      intro hm
      exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hint r hr x hm) hbdy
    have heq : D'.V x=D.V x := (hV_out x (hout p hp) (hout q hq)).trans (hDtV_out x (hout p hp))
    have hn := congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) heq
    rw [show toNativeField D'.V x=toNativeField D.V x from hn]
    exact htan x hx
  obtain ⟨F'⟩ := exists_relative_gradient_flow D' htan'
  have hV_half : ∀ x, x ∉ (D.chart p hp).χ '' {y | morseNorm 5 y ≤ (D.chart p hp).r₀ / 2} →
      x ∉ (D.chart q hq).χ '' {y | morseNorm 5 y ≤ (D.chart q hq).r₀ / 2} → D'.V x = Dt.V x :=
    fun x hxp hxq => by
      rw [← hD']
      exact shrink₂_V_of_notMem_half _ _ _ _ _ _ _ _ (by rw [hDtchart]; exact hxp)
        (by rw [hDtchart]; exact hxq)
  have hUo := isOpen_between (M := CappedCylinder (U:Set P)) hf.continuous (g p + ε / 2) (g q - ε / 2)
  have hV' : ∀ x ∈ {x : (CappedCylinder (U:Set P)) | g p + ε / 2 < g x ∧ g x < g q - ε / 2}, Dt.V x = D'.V x :=
    fun x hx => (hV x hx.1.le hx.2.le).symm
  have hcab : c ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hunitL : ∀ y, g y ∈ uIcc (g q - ε) c → ∀ p' hp', y ∉ Dt.smallBall p' hp' := by
    intro y hy p' hp'
    rw [uIcc_of_ge hcq.le] at hy
    rw [hDtsmall]
    exact hlev y ⟨by linarith [hy.1], hy.2⟩ p' hp'
  have hunitR : ∀ y, g y ∈ uIcc (g p + ε) c → ∀ p' hp', y ∉ Dt.smallBall p' hp' := by
    intro y hy p' hp'
    rw [uIcc_of_le (by linarith)] at hy
    rw [hDtsmall]
    exact hlev y ⟨hy.1, by linarith [hy.2]⟩ p' hp'
  have hUL : ∀ y, g y ∈ uIcc (g q - ε) c → y ∈ {x : (CappedCylinder (U:Set P)) | g p + ε / 2 < g x ∧ g x < g q - ε / 2} := by
    intro y hy
    rw [uIcc_of_ge hcq.le] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hUR : ∀ y, g y ∈ uIcc (g p + ε) c → y ∈ {x : (CappedCylinder (U:Set P)) | g p + ε / 2 < g x ∧ g x < g q - ε / 2} := by
    intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hℓL : g q - ε ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hℓR : g p + ε ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hleftD' : F'.leftSphere q hq ε c = Ft.leftSphere q hq ε c := by
    unfold RelativeGradientFlow.leftSphere
    rw [hχ q hq, leftModelSphere_eq (hk q hq)]
    exact flow_image_eq_of_agree_levels Ft F' hf hℓL hcab hunitL hUo hV' hUL fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      exact (Dt.chart q hq).f_chart_of_mem_leftModelSphere (by rw [hDtchart]; exact hεq) hy
  have hrightD' : F'.rightSphere p hp ε c = Ft.rightSphere p hp ε c := by
    unfold RelativeGradientFlow.rightSphere
    rw [hχ p hp, rightModelSphere_eq (hk p hp)]
    exact flow_image_eq_of_agree_levels Ft F' hf hℓR hcab hunitR hUo hV' hUR fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      exact (Dt.chart p hp).f_chart_of_mem_rightModelSphere (by rw [hDtchart]; exact hεp) hy
  have hlevel_tube : ∀ (p' : (CappedCylinder (U:Set P))) (hp' : p' ∈ crit) (y : Fin 5 → ℝ), morseNorm 5 y ^ 2 ≤ 4 * ε →
      4 * ε ≤ (Dt.chart p' hp').R ^ 2 → g ((Dt.chart p' hp').χ y) =
        morseNormalForm (Dt.chart p' hp').hk (g p') y := fun p' hp' y hy hR =>
    (Dt.chart p' hp').hnorm y (MorseNormalChart.morseNorm_le_of_sq_le (Dt.chart p' hp').R_pos.le
      (hy.trans hR))
  have htubeD' : F'.flow (g p + ε - c) '' ((D'.chart p hp).χ '' D'.rightTube p hp ε δ) =
      Ft.flow (g p + ε - c) '' ((Dt.chart p hp).χ '' Dt.rightTube p hp ε δ) := by
    rw [hχ p hp, rightTube_eq hp (hk p hp)]
    exact flow_image_eq_of_agree_levels Ft F' hf hℓR hcab hunitR hUo hV' hUR fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hlevel_tube p hp y ?_ (by rw [hDtchart]; linarith)]
      · exact hy.1
      · have h1 := ModelField.nf_sub_eq (Dt.chart p hp).hk (g p) y
        rw [hy.1] at h1
        rw [morseNorm_sq_eq_negPart_add_posPart (Dt.chart p hp).hk]
        linarith [hy.2]
  have htubeD'L : F'.flow (g q - ε - c) '' ((D'.chart q hq).χ '' D'.leftTube q hq ε δ) =
      Ft.flow (g q - ε - c) '' ((Dt.chart q hq).χ '' Dt.leftTube q hq ε δ) := by
    rw [hχ q hq, leftTube_eq hq (hk q hq)]
    exact flow_image_eq_of_agree_levels Ft F' hf hℓL hcab hunitL hUo hV' hUL fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hlevel_tube q hq y ?_ (by rw [hDtchart]; linarith)]
      · exact hy.1
      · have h1 := ModelField.nf_sub_eq (Dt.chart q hq).hk (g q) y
        rw [hy.1] at h1
        rw [morseNorm_sq_eq_negPart_add_posPart (Dt.chart q hq).hk]
        linarith [hy.2]
  have hnocommon := nocommon_of_agree Ft hf F' hp hq hpq' hχ hk hsmall hε hr' hr'ε
    hr'δ (by rw [hrm, hDtrmp2]; linarith) (by rw [hrm, hDtrmq2]; exact hrmq) hV (by linarith) hcq
    (fun y hy p' hp' => by rw [hDtsmall]; exact hlev y hy p' hp') htube
  refine ⟨D', F', htan', fun p' hp' => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r', hr', ?_, ?_, hr'ε,
    hnocommon, δ, hδ, hδε, hr'δ, ?_⟩
  · rw [hχ, hDtchart]
  · rw [hk, hDtchart]
  · rw [hR, hDtchart]
  · rw [hR', hDtchart]
  · intro p' hp'
    by_cases h1 : p' = p
    · subst h1; rw [hr₀p']; linarith
    · by_cases h2 : p' = q
      · subst h2; rw [hr₀q']; linarith
      · rw [hr₀' p' hp' h1 h2, hDtchart]
  · rw [hrm, hDtrmp2]
  · intro p' hp' h
    rw [hrm, hDtrmq p' hp' h]
  · intro x hxp hxq
    rw [hV_out x hxp hxq, hDtV_out x hxp]
  · intro x hx hxp hxq
    rw [hV_half x hxp hxq]
    rcases hx with hx | hx
    · exact hDtV_le x (by rw [hηdef]; linarith)
    · exact hDtV_ge x (by rw [hηdef]; exact hx)
  · rw [hleftD', hleft]
  · rw [hrightD', hleftD']; exact hsep
  · rw [hr₀p']; linarith
  · rw [hr₀q']; linarith
  · rw [htubeD', htubeD'L]; exact htube

end Poincare4D.NativeRelativeCriticalSwap.EqualIndex
