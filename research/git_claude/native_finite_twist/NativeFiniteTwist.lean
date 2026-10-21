import NativeEqualIndexEnds

/-!
# CL-NATIVE-FINITE-TWIST: one actual twist at `p` against EVERY index-one target in a finite set

Root dispatch `f9f3a63b1`. This is the native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Rearrangement/EqualIndexPosition.lean:473-551`
(`GradientLikeStrip.exists_twist_stage`). The reference module is NOT imported.

The setting is the actual one. `W = CappedCylinder (U : Set P)` has the two physical ends `range (bottom U)` and
`range (top U)`. The data are the original `g`, `a`, `b`, `crit`, the original `D : GradientLikeStrip fiveModel g a b
crit` and the actual `F : RelativeGradientFlow D`. No `Boundaryless` instance is used.

* **CP0, `exists_sard_z_finite_index_one`: the actual finite bad set.** Let `Q` be finite, with every `q ∈ Q` in
  `crit` and `k_q = 1`, and let `1 ≤ k_p`. Then every `ρ > 0` gives ONE `z` with `‖z‖ < ρ` outside every ORIGINAL
  image `F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp`, `q ∈ Q`.
  - The proof uses the two-value inclusion `EqualIndex.sardMap_image_subset_index_one` (my `b37b1d9cb`),
    `Set.finite_iUnion` and finite avoidance.
  - `Q = ∅` is allowed.
* **`disjoint_spheres_twisted_le`: the faithful weakened local statement.** Codex's frozen
  `disjoint_spheres_twisted` asks for the corridor `hlev` up to `g q - ε` and for the strict `c < g q - ε`, but its
  proof uses neither: it uses the corridor only through `c` (via `rightSphere_twisted_subset`) and only `c ≤ g q - ε`
  (via `leftSphere_twisted`). Here the SAME direct proof is stated with exactly those weaker inputs, plus `c ≤ b`.
  - It uses the old `F.landing` / `F.sardMap`.
  - The frozen signature is not changed.
* **CP1, `exists_native_twist_stage`.**
  - **Hypotheses.** The EXACT reference ones: `hp`, `k_p = 1`, finite `Q` with `hQ` and `hkQ`, `0 < ε`,
    `2ε ≤ R_q²` for all `q`, `4 r₀_p² < 32ε`, `65ε < rm_p²`, `g p + 32ε < c`, `c ≤ b`, `c ≤ g q - ε` on `Q`, and the
    corridor `hlev` ONLY on `[g p + 32ε, c]`. Added are the native smoothness `hg`, the physical-end tangency `htan`
    and the chart-ball interiority `hint`.
  - **Output.** ONE actual `E` and `FE : RelativeGradientFlow E` (ONE `z` for all `q ∈ Q`), with:
    - end tangency;
    - `E.chart = D.chart`;
    - `E.rm p hp ^ 2 = 32ε`, and every other `rm` unchanged;
    - `E.V = D.V` on `g ≥ g p + 32ε` and off the whole chart ball of `p`;
    - for every `q ∈ Q`, `FE.leftSphere q = F.leftSphere q`, and `FE.rightSphere p` is disjoint from
      `FE.leftSphere q` at the common level `c`.
* **CP2, `exists_native_twist_stage_ends`.** The CP1 output, plus `FE.flow t x = F.flow t x` for every real `t` and
  every point `x` of the two physical ends.
  - The proof applies `EqualIndex.flow_eq_on_ends_of_V_eq` to the proved support law at end points, via `hint`.
  - That is a pointwise equality, not tangency.

Not claimed: the finite stage induction, positive-time arm avoidance (DeepSeek DS173), all-pairs, cancellation, a
proper product, or Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.FiniteTwist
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

omit [T2Space P] in
/-- **CP0: the actual finite bad set** (native form of the `hFfin`/`hzF'` step of reference
`EqualIndexPosition.lean:509-516`). ONE small vector avoids the ORIGINAL actual `sardMap` image of EVERY index-one
target in the finite set `Q`. `Q = ∅` is allowed. -/
theorem exists_sard_z_finite_index_one {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (p : CappedCylinder (U:Set P)) (ε c η : ℝ) (hp : p ∈ crit) (Q : Finset (CappedCylinder (U:Set P)))
    (hQ : ∀ q ∈ Q, q ∈ crit) (hkQ : ∀ q (hq : q ∈ crit), q ∈ Q → (D.chart q hq).k = 1)
    (hkp : 1 ≤ (D.chart p hp).k) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z : EuclideanSpace ℝ (Fin (D.chart p hp).k), ‖z‖ < ρ ∧
      ∀ q (hq : q ∈ crit), q ∈ Q → z ∉ F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin (D.chart p hp).k)) := ⋃ q : {q // q ∈ Q},
    F.sardMap p (hQ q.1 q.2) ε c η hp '' F.sardDom p (hQ q.1 q.2) ε c η hp with hB
  have hBfin : B.Finite := Set.finite_iUnion fun q => (Set.toFinite _).subset
    (EqualIndex.sardMap_image_subset_index_one F p (hQ q.1 q.2) ε c η hp (hkQ q.1 (hQ q.1 q.2) q.2))
  obtain ⟨z, hzρ, hzB⟩ := EqualIndex.exists_avoid_finite hkp hBfin 0 hρ
  exact ⟨z, by simpa using hzρ, fun q hq hqQ h => hzB (mem_iUnion.2 ⟨⟨q, hqQ⟩, h⟩)⟩

section WeakCorridor

variable {D:GradientLikeStrip fiveModel g a b crit}
  (F:RelativeGradientFlow D) {p:CappedCylinder (U:Set P)} {hp:p∈crit} {η ρ:ℝ}
  {z:EuclideanSpace ℝ (Fin (D.chart p hp).k)}
  (hf:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hη:0<η) (hρ:0<ρ)
  (hsupp:2*η+18*ρ^2/η<(D.chart p hp).R^2) (hηrm:η≤D.rm p hp^2)
  (hr₀η:4*(D.chart p hp).r₀^2<η)
  (Ft:RelativeGradientFlow (twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
    hf hη hρ hsupp hηrm hr₀η))

/-- **The faithful weakened local sphere disjointness.** This is the direct proof of Codex's frozen
`NativeTwistedSphereDisjoint.disjoint_spheres_twisted`, stated with the inputs it actually uses: the corridor
`hlev` ONLY through `c`, the NON-strict `c ≤ g q - ε`, and `c ≤ b`. It has no corridor up to `g q - ε` and no
assumption about intermediate critical levels. -/
theorem disjoint_spheres_twisted_le {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) {ε c : ℝ} (hε : 0 < ε)
    (hεη : ε ≤ η / 2) (hr₀ε : (D.chart p hp).r₀ ^ 2 ≤ 8 * ε) (hz : ‖z‖ ≤ ρ)
    (hB : 2 * η + ρ ^ 2 / ε < D.rm p hp ^ 2) (hεq : 2 * ε ≤ (D.chart q hq).R ^ 2)
    (hc : g p + η < c) (hcq : c ≤ g q - ε) (hcb : c ≤ b)
    (hlev : ∀ y, g y ∈ Icc (g p + η) c → ∀ p' hp', y ∉ D.smallBall p' hp')
    (hzF : z ∉ F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp) :
    Disjoint (Ft.rightSphere p hp ε c) (Ft.leftSphere q hq ε c) := by
  rw [leftSphere_twisted (F:=F) (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η hq hεq hc hcq]
  refine Set.disjoint_left.2 fun x hxR hxL => ?_
  have hxR' := rightSphere_twisted_subset (F:=F) (Ft:=Ft) hf hη hρ hsupp hηrm hr₀η hε hεη hr₀ε hz hB hc
    hcb hlev hxR
  obtain ⟨_, ⟨y₁, ⟨hy₁S, hy₁nf, hy₁J⟩, rfl⟩, rfl⟩ := hxR'
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hx⟩ := hxL
  obtain ⟨hw0, hsp⟩ := (D.chart q hq).sphereParam_of_mem hε hy₂
  have hy₁R : morseNorm 5 y₁ < (D.chart p hp).R := by
    have := lt_of_pow_lt_pow_left₀ 2 (D.rm_pos p hp).le
      (lt_of_le_of_lt (show morseNorm 5 y₁ ^ 2 ≤ _ from hy₁S) hB)
    exact this.trans_le (D.hrm p hp).2
  have hland : F.landing p hq ε c η ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ)
      (negPart (D.chart q hq).hk y₂)) = (D.chart p hp).χ y₁ := by
    unfold RelativeGradientFlow.landing
    rw [hsp, hx, F.add, show g p + η - c + (c - (g p + η)) = 0 by ring, F.flow_zero]
  apply hzF
  refine ⟨_, ⟨hw0, ?_⟩, ?_⟩
  · change F.landing p hq ε c η _ ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < (D.chart p hp).R}
    rw [hland]
    exact ⟨y₁, hy₁R, rfl⟩
  · unfold RelativeGradientFlow.sardMap
    rw [hland, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y₁ hy₁R.le)]
    exact hy₁J

end WeakCorridor

/-- **CP1: one actual twist at `p` against every index-one target in the finite set `Q`.** This is the native form
of reference `EqualIndexPosition.lean:473` (`exists_twist_stage`), with exactly its hypotheses (the corridor `hlev`
ONLY on `[g p + 32ε, c]`) plus the native `hg`, `htan` and `hint`. ONE twist vector `z` serves all `q ∈ Q`. -/
theorem exists_native_twist_stage (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      nativeModel.IsInteriorPoint x)
    {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hkp : (D.chart p hp).k = 1)
    (Q : Finset (CappedCylinder (U:Set P))) (hQ : ∀ q ∈ Q, q ∈ crit)
    (hkQ : ∀ q (hq : q ∈ crit), q ∈ Q → (D.chart q hq).k = 1) {ε c : ℝ} (hε : 0 < ε)
    (hεR : ∀ q hq, 2 * ε ≤ (D.chart q hq).R ^ 2) (hr₀p : 4 * (D.chart p hp).r₀ ^ 2 < 32 * ε)
    (hrmp : 65 * ε < D.rm p hp ^ 2) (hc : g p + 32 * ε < c) (hcb : c ≤ b)
    (hcQ : ∀ q ∈ Q, c ≤ g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + 32 * ε) c → ∀ p' hp', y ∉ D.smallBall p' hp') :
    ∃ (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E),
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      E.chart = D.chart ∧
      E.rm p hp ^ 2 = 32 * ε ∧ (∀ q hq, q ≠ p → E.rm q hq = D.rm q hq) ∧
      (∀ x, g p + 32 * ε ≤ g x → E.V x = D.V x) ∧
      (∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → E.V x = D.V x) ∧
      (∀ q hq, q ∈ Q → FE.leftSphere q hq ε c = F.leftSphere q hq ε c) ∧
      ∀ q hq, q ∈ Q → Disjoint (FE.rightSphere p hp ε c) (FE.leftSphere q hq ε c) := by
  classical
  have hrmp0 := D.rm_pos p hp
  have hrmpR : D.rm p hp ^ 2 ≤ (D.chart p hp).R ^ 2 := pow_le_pow_left₀ hrmp0.le (D.hrm p hp).2 2
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 32 * ε := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ε := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hρ : 0 < ρ := by rw [hρdef]; exact hε
  have hsupp : 2 * η + 18 * ρ ^ 2 / η < (D.chart p hp).R ^ 2 := by
    rw [hρdef, hηdef]
    have : 18 * ε ^ 2 / (32 * ε) = 9 * ε / 16 := by field_simp; ring
    rw [this]; linarith
  have hηrm : η ≤ D.rm p hp ^ 2 := by rw [hηdef]; linarith
  have hr₀η : 4 * (D.chart p hp).r₀ ^ 2 < η := by rw [hηdef]; exact hr₀p
  have hεη : ε ≤ η / 2 := by rw [hηdef]; linarith
  have hr₀ε : (D.chart p hp).r₀ ^ 2 ≤ 8 * ε := by linarith
  have hB : 2 * η + ρ ^ 2 / ε < D.rm p hp ^ 2 := by
    rw [hρdef, hηdef]
    have : ε ^ 2 / ε = ε := by field_simp
    rw [this]; linarith
  have hηc : g p + η < c := by rw [hηdef]; exact hc
  have hlevη : ∀ y, g y ∈ Icc (g p + η) c → ∀ p' hp', y ∉ D.smallBall p' hp' :=
    fun y hy => hlev y (by rw [hηdef] at hy; exact hy)
  -- CP0: ONE vector for the whole finite union
  obtain ⟨z, hzρ, hzF⟩ := exists_sard_z_finite_index_one F p ε c η hp Q hQ hkQ hkp.ge hρ
  have hz : ‖z‖ ≤ ρ := hzρ.le
  obtain ⟨E, hE⟩ : ∃ E : GradientLikeStrip fiveModel g a b crit,
    twisted (z := z) hg hη hρ hsupp hηrm hr₀η = E := ⟨_, rfl⟩
  have hEchart : E.chart = D.chart := by rw [← hE]; rfl
  have hErmp : E.rm p hp = Real.sqrt η := by rw [← hE]; exact twisted_rm_self _ _ _ _ _ _
  have hErmq : ∀ q hq, q ≠ p → E.rm q hq = D.rm q hq := fun q hq h => by
    rw [← hE]; exact twisted_rm_of_ne _ _ _ _ _ _ hq h
  have hEV_ge : ∀ x, g p + 32 * ε ≤ g x → E.V x = D.V x := fun x hx => by
    rw [← hE]; exact twistedV_eq_of_level_ge hη hρ hsupp (by rw [hηdef]; exact hx)
  have hEV_out : ∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → E.V x = D.V x :=
    fun x hx => by rw [← hE]; exact twistedV_of_notMem hx
  have htanE : NativeFlow.TangentToEnds U (toNativeField E.V) := by
    intro x hx
    have heq := congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x)
      (hEV_out x (EqualIndex.end_not_mem_chartBall hint hx p hp))
    rw [show toNativeField E.V x = toNativeField D.V x from heq]
    exact htan x hx
  obtain ⟨FE⟩ := exists_relative_gradient_flow E htanE
  refine ⟨E, FE, htanE, hEchart, ?_, hErmq, hEV_ge, hEV_out, ?_, ?_⟩
  · rw [hErmp, Real.sq_sqrt hη.le, hηdef]
  · intro q hq hqQ
    subst E
    exact leftSphere_twisted (F:=F) (Ft:=FE) hg hη hρ hsupp hηrm hr₀η hq (hεR q hq) hηc (hcQ q hqQ)
  · intro q hq hqQ
    subst E
    exact disjoint_spheres_twisted_le (F:=F) (Ft:=FE) hg hη hρ hsupp hηrm hr₀η hq hε hεη hr₀ε hz hB
      (hεR q hq) hηc (hcQ q hqQ) hcb hlevη (hzF q hq hqQ)

/-- **CP2: the finite twist with real relative preservation on the two physical ends.** This is the complete CP1
output, plus `FE.flow t x = F.flow t x` for every real `t` and every point `x` of `range (bottom U) ∪ range (top U)`.
The proof is `EqualIndex.flow_eq_on_ends_of_V_eq`, applied to the proved support law `E.V = D.V` off the chart ball
of `p`, at end points via `hint`. -/
theorem exists_native_twist_stage_ends (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      nativeModel.IsInteriorPoint x)
    {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hkp : (D.chart p hp).k = 1)
    (Q : Finset (CappedCylinder (U:Set P))) (hQ : ∀ q ∈ Q, q ∈ crit)
    (hkQ : ∀ q (hq : q ∈ crit), q ∈ Q → (D.chart q hq).k = 1) {ε c : ℝ} (hε : 0 < ε)
    (hεR : ∀ q hq, 2 * ε ≤ (D.chart q hq).R ^ 2) (hr₀p : 4 * (D.chart p hp).r₀ ^ 2 < 32 * ε)
    (hrmp : 65 * ε < D.rm p hp ^ 2) (hc : g p + 32 * ε < c) (hcb : c ≤ b)
    (hcQ : ∀ q ∈ Q, c ≤ g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + 32 * ε) c → ∀ p' hp', y ∉ D.smallBall p' hp') :
    ∃ (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E),
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      E.chart = D.chart ∧
      E.rm p hp ^ 2 = 32 * ε ∧ (∀ q hq, q ≠ p → E.rm q hq = D.rm q hq) ∧
      (∀ x, g p + 32 * ε ≤ g x → E.V x = D.V x) ∧
      (∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → E.V x = D.V x) ∧
      (∀ q hq, q ∈ Q → FE.leftSphere q hq ε c = F.leftSphere q hq ε c) ∧
      (∀ q hq, q ∈ Q → Disjoint (FE.rightSphere p hp ε c) (FE.leftSphere q hq ε c)) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t, FE.flow t x = F.flow t x) := by
  obtain ⟨E, FE, htanE, hchart, hrmp', hrm', hVge, hVout, hleft, hsep⟩ :=
    exists_native_twist_stage hg F htan hint hp hkp Q hQ hkQ hε hεR hr₀p hrmp hc hcb hcQ hlev
  exact ⟨E, FE, htanE, hchart, hrmp', hrm', hVge, hVout, hleft, hsep, fun x hx t =>
    EqualIndex.flow_eq_on_ends_of_V_eq F FE
      (fun y hy => hVout y (EqualIndex.end_not_mem_chartBall hint hy p hp)) hx t⟩

end Poincare4D.NativeRelativeCriticalSwap.FiniteTwist
