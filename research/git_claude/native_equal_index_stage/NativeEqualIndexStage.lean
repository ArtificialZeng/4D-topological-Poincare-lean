import NativeFiniteTwist
import NativeArmAvoidsOfTube

/-!
# CL-NATIVE-EQUAL-INDEX-STAGE: the actual finite equal-index stage invariant and its descending induction

Root dispatch `d726c2c12`. This is the native counterpart of the reference stage machinery in
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Rearrangement/EqualIndexPosition.lean`:
`StageSetup`/`stageInv` (lines 610-671), `stageInv.step` (814-998) and `exists_stageInv_all` (1031-1075). It is a
faithful port, not a discovery. The reference module is NOT imported. The small generic helpers it needs are ported
below with provenance.

The setting is the actual one: `W = CappedCylinder (U : Set P)` with its two physical ends, and no `Boundaryless`.
Natively a strip has no built-in flow, so every state carries an explicit actual `F : RelativeGradientFlow D`.

* **CP0.**
  - `NativeStageSetup D₀ crit₁ ε` holds exactly the reference `StageSetup` fields: `hf`, `0 < ε`, `crit₁` = the
    index-one critical points, the `40ε` height gaps and end margins, injectivity, `hmid`, `2ε ≤ R²`, `r₀² < ε/2`
    and `65ε < rm²`. It also carries the ORIGINAL physical-end tangency `htan` and chart-ball interiority `hint` of
    `D₀`.
  - `NativeStageInv D₀ F₀ D F crit₁ S ε` holds the reference invariant for the actual `F`, plus the physical-end field
    equality `D.V = D₀.V` and the actual end-flow equality `F.flow = F₀.flow` on both ends. The invariant consists
    of:
    - chart, `k`, `R` and `R'` equal to those of `D₀`, and `r₀` not increased;
    - `rm² = 32ε` on `S`, and `rm` unchanged off `S`;
    - disjoint actual spheres at `g q + 33ε`;
    - REAL positive-time arm avoidance of the processed small balls.
  - `NativeStageInv.base` is the base case `S = ∅`, with `D = D₀` and `F = F₀`.
* **CP1, `NativeStageInv.step`.** A new `p`, lower than every processed point, is added to `S`.
  - ONE actual multi-target twist is used: `FiniteTwist.exists_native_twist_stage_ends`, my frozen `1b455aa16`.
  - The actual common tube width comes from `F.exists_tube_disjoint` and the finite-minimum helper
    `exists_uniform_tube_disjoint` (reference 587-611, ported here).
  - The `p` chart is shrunk by the original `shrinkAt`.
  - Old processed data are preserved by DeepSeek DS173's native flow comparisons
    (`ArmFlowComparison.flow_eq_of_agree_above*`, `5f40832d3`).
  - DS173's `arm_avoids_of_tube` is used, with its intermediate-critical hypothesis derived from the old invariant and
    `hmid`. No `harm` / `armsAgree` input exists.
  - The actual flow of every new strip comes from `exists_relative_gradient_flow`, using tangency inherited through
    the proved end-field equality.
* **CP2, `exists_nativeStageInv_all`.** The finite descending-critical-height induction produces an actual `D`, `F`
  with `NativeStageInv … crit₁ crit₁ ε`. It works for every finite index-one set, including the empty one.

The numerical setup (the common `ε` and the initial shrunk `D₀`) is an explicit INPUT here, as in the reference. Its
production is DeepSeek DS174's task.

Not claimed: the global pair-tube / open-thickening / `no_ball_of_tube_point` / all-pairs stages, the bridge,
cancellation, a proper product, or Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.EqualIndexStage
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

/-! ### Small generic ports (provenance: reference `EqualIndexPosition.lean`) -/

omit [T2Space P] in
/-- Port of reference `EqualIndexPosition.lean:363-396` (`f_mem_Icc_of_morseNorm_le`,
`f_mem_Icc_of_mem_smallBall`): the height on an actual small ball. -/
theorem smallBall_level {D : GradientLikeStrip fiveModel g a b crit} {p : CappedCylinder (U:Set P)}
    {hp : p ∈ crit} {x : CappedCylinder (U:Set P)} (hx : x ∈ D.smallBall p hp) :
    g x ∈ Icc (g p - (D.chart p hp).r₀ ^ 2 / 2) (g p + (D.chart p hp).r₀ ^ 2 / 2) := by
  have hx' : x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < (D.chart p hp).r₀} := hx
  obtain ⟨y, hy, rfl⟩ := hx'
  have hy' : morseNorm 5 y ≤ (D.chart p hp).r₀ := le_of_lt hy
  have hr : (D.chart p hp).r₀ ≤ (D.chart p hp).R := (D.r₀_lt_R p hp).le
  rw [(D.chart p hp).hnorm y (hy'.trans hr), morseNormalForm_split]
  have h1 := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk y
  have h2 := sq_nonneg ‖negPart (D.chart p hp).hk y‖
  have h3 := sq_nonneg ‖posPart (D.chart p hp).hk y‖
  have h4 : morseNorm 5 y ^ 2 ≤ (D.chart p hp).r₀ ^ 2 :=
    pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy' 2
  constructor <;> linarith

omit [T2Space P] in
/-- Port of reference `EqualIndexPosition.lean:572`. -/
theorem rightTube_mono' (D : GradientLikeStrip fiveModel g a b crit) (p : CappedCylinder (U:Set P))
    (hp : p ∈ crit) (ε : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') : D.rightTube p hp ε δ ⊆ D.rightTube p hp ε δ' :=
  fun _ hy => ⟨hy.1, hy.2.trans h⟩

omit [T2Space P] in
/-- Port of reference `EqualIndexPosition.lean:577`. -/
theorem leftTube_mono' (D : GradientLikeStrip fiveModel g a b crit) (q : CappedCylinder (U:Set P))
    (hq : q ∈ crit) (ε : ℝ) {δ δ' : ℝ} (h : δ ≤ δ') : D.leftTube q hq ε δ ⊆ D.leftTube q hq ε δ' :=
  fun _ hy => ⟨hy.1, hy.2.trans h⟩

omit [T2Space P] in
/-- Port of reference `EqualIndexPosition.lean:582`. -/
theorem leftModelSphere_subset_leftTube (D : GradientLikeStrip fiveModel g a b crit)
    (q : CappedCylinder (U:Set P)) (hq : q ∈ crit) {ε δ : ℝ} (hδ : 0 ≤ δ) :
    (D.chart q hq).leftModelSphere ε ⊆ D.leftTube q hq ε δ := fun y hy =>
  ⟨(D.chart q hq).nf_of_mem_leftModelSphere hy, by rw [hy.1, norm_zero]; simpa using hδ⟩

omit [T2Space P] in
/-- Native port of reference `EqualIndexPosition.lean:553` for two ACTUAL flows. -/
theorem leftSphere_eq_of_flow_eq {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂) {q : CappedCylinder (U:Set P)}
    {hq : q ∈ crit} (hχ : (D₂.chart q hq).χ = (D₁.chart q hq).χ) (hk : (D₂.chart q hq).k = (D₁.chart q hq).k)
    {ε c : ℝ} (hflow : ∀ x ∈ (D₁.chart q hq).χ '' (D₁.chart q hq).leftModelSphere ε,
      F₂.flow (g q - ε - c) x = F₁.flow (g q - ε - c) x) :
    F₂.leftSphere q hq ε c = F₁.leftSphere q hq ε c := by
  unfold RelativeGradientFlow.leftSphere
  rw [hχ, leftModelSphere_eq hk]
  exact image_congr hflow

omit [T2Space P] in
/-- Native port of reference `EqualIndexPosition.lean:562` for two ACTUAL flows. -/
theorem rightSphere_eq_of_flow_eq {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂) {p : CappedCylinder (U:Set P)}
    {hp : p ∈ crit} (hχ : (D₂.chart p hp).χ = (D₁.chart p hp).χ) (hk : (D₂.chart p hp).k = (D₁.chart p hp).k)
    {ε c : ℝ} (hflow : ∀ x ∈ (D₁.chart p hp).χ '' (D₁.chart p hp).rightModelSphere ε,
      F₂.flow (g p + ε - c) x = F₁.flow (g p + ε - c) x) :
    F₂.rightSphere p hp ε c = F₁.rightSphere p hp ε c := by
  unfold RelativeGradientFlow.rightSphere
  rw [hχ, rightModelSphere_eq hk]
  exact image_congr hflow

omit [T2Space P] in
/-- **The common tube width** (native port of reference `EqualIndexPosition.lean:587-611`, finite minima), for the
actual flow `F`. -/
theorem exists_uniform_tube_disjoint {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) (T : Finset (CappedCylinder (U:Set P)))
    (hT : ∀ q ∈ T, q ∈ crit) {ε c : ℝ}
    (h : ∀ q hq, q ∈ T → ∃ δ, 0 < δ ∧
      Disjoint (F.flow (g p + ε - c) '' ((D.chart p hp).χ '' D.rightTube p hp ε δ))
        (F.flow (g q - ε - c) '' ((D.chart q hq).χ '' D.leftTube q hq ε δ))) :
    ∃ δ, 0 < δ ∧ ∀ q hq, q ∈ T →
      Disjoint (F.flow (g p + ε - c) '' ((D.chart p hp).χ '' D.rightTube p hp ε δ))
        (F.flow (g q - ε - c) '' ((D.chart q hq).χ '' D.leftTube q hq ε δ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun q _ hqT => absurd hqT (Finset.notMem_empty q)⟩
  | insert q T _ ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih (fun q' hq' => hT q' (Finset.mem_insert_of_mem hq'))
      fun q' hq' hq'T => h q' hq' (Finset.mem_insert_of_mem hq'T)
    obtain ⟨δ₂, hδ₂, h₂⟩ := h q (hT q (Finset.mem_insert_self q T)) (Finset.mem_insert_self q T)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q' hq' hq'T => ?_⟩
    rcases Finset.mem_insert.1 hq'T with rfl | hq'T
    · exact h₂.mono (image_mono (image_mono (rightTube_mono' _ _ _ _ (min_le_right _ _))))
        (image_mono (image_mono (leftTube_mono' _ _ _ _ (min_le_right _ _))))
    · exact (h₁ q' hq' hq'T).mono
        (image_mono (image_mono (rightTube_mono' _ _ _ _ (min_le_left _ _))))
        (image_mono (image_mono (leftTube_mono' _ _ _ _ (min_le_left _ _))))

/-! ### CP0: the native stage setup and the native stage invariant -/

/-- **The native stage setup.** It holds exactly the fields of the reference `StageSetup`
(`EqualIndexPosition.lean:622`), plus the ORIGINAL physical-end tangency and chart-ball interiority of `D₀`. -/
structure NativeStageSetup (D₀ : GradientLikeStrip fiveModel g a b crit)
    (crit₁ : Finset (CappedCylinder (U:Set P))) (ε : ℝ) : Prop where
  hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g
  hε : 0 < ε
  hcrit₁ : ∀ q, q ∈ crit₁ ↔ q ∈ crit ∧ morseIndex fiveModel g q = 1
  hgap : ∀ p ∈ crit, ∀ q ∈ crit, g p < g q → g p + 40 * ε < g q
  hab : ∀ p ∈ crit, a + 40 * ε < g p ∧ g p + 40 * ε < b
  hinj : ∀ p ∈ crit, ∀ q ∈ crit, g p = g q → p = q
  hmid : ∀ m ∈ crit, ∀ q ∈ crit₁, ∀ q' ∈ crit₁, g q < g m → g m < g q' → m ∈ crit₁
  hR : ∀ q hq, 2 * ε ≤ (D₀.chart q hq).R ^ 2
  hr₀ : ∀ q hq, (D₀.chart q hq).r₀ ^ 2 < ε / 2
  hrm : ∀ q hq, 65 * ε < D₀.rm q hq ^ 2
  htan : NativeFlow.TangentToEnds U (toNativeField D₀.V)
  hint : ∀ p hp x, x ∈ (D₀.chart p hp).χ '' Metric.ball 0 (D₀.chart p hp).R' →
    nativeModel.IsInteriorPoint x

/-- **The native stage invariant.** This is the reference `stageInv` (`EqualIndexPosition.lean:610`) for the actual
flow `F` of `D`. It also contains the physical-end field equality with `D₀` and the actual end-flow equality with
`F₀`. -/
def NativeStageInv (D₀ : GradientLikeStrip fiveModel g a b crit) (F₀ : RelativeGradientFlow D₀)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (crit₁ S : Finset (CappedCylinder (U:Set P))) (ε : ℝ) : Prop :=
  (∀ q hq, (D.chart q hq).χ = (D₀.chart q hq).χ ∧ (D.chart q hq).k = (D₀.chart q hq).k ∧
    (D.chart q hq).R = (D₀.chart q hq).R ∧ (D.chart q hq).R' = (D₀.chart q hq).R') ∧
  (∀ q hq, (D.chart q hq).r₀ ≤ (D₀.chart q hq).r₀) ∧
  (∀ q hq, q ∈ S → D.rm q hq ^ 2 = 32 * ε) ∧
  (∀ q hq, q ∉ S → D.rm q hq = D₀.rm q hq) ∧
  (∀ q hq, q ∈ S → ∀ q' hq', q' ∈ crit₁ → g q < g q' →
    Disjoint (F.rightSphere q hq ε (g q + 33 * ε)) (F.leftSphere q' hq' ε (g q + 33 * ε))) ∧
  (∀ q hq, q ∈ S → ∀ q' hq', q' ∈ crit₁ → g q < g q' →
    ∀ x ∈ (D.chart q' hq').χ '' (D.chart q' hq').leftModelSphere ε, ∀ t, 0 ≤ t →
      F.flow t x ∉ D.smallBall q hq) ∧
  (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D.V x = D₀.V x) ∧
  (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t, F.flow t x = F₀.flow t x)

section Invariant

variable {D₀ : GradientLikeStrip fiveModel g a b crit} {F₀ : RelativeGradientFlow D₀}
  {crit₁ : Finset (CappedCylinder (U:Set P))} {ε : ℝ}
  {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
  {S : Finset (CappedCylinder (U:Set P))}

omit [T2Space P] in
theorem NativeStageInv.f_mem_of_mem_smallBall (hS : NativeStageSetup D₀ crit₁ ε)
    (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) {q : CappedCylinder (U:Set P)} {hq : q ∈ crit}
    {x : CappedCylinder (U:Set P)} (hx : x ∈ D.smallBall q hq) : g x ∈ Icc (g q - ε / 4) (g q + ε / 4) := by
  have h := smallBall_level hx
  have h1 := hD.2.1 q hq
  have h2 := hS.hr₀ q hq
  have h3 : (D.chart q hq).r₀ ^ 2 ≤ (D₀.chart q hq).r₀ ^ 2 :=
    pow_le_pow_left₀ (D.chart q hq).hr₀.le h1 2
  constructor <;> linarith [h.1, h.2]

omit [T2Space P] in
theorem NativeStageInv.k_eq_one (hS : NativeStageSetup D₀ crit₁ ε)
    (_hD : NativeStageInv D₀ F₀ D F crit₁ S ε) {q : CappedCylinder (U:Set P)} (hq₁ : q ∈ crit₁)
    (hq : q ∈ crit) : (D.chart q hq).k = 1 := by
  rw [← (D.chart q hq).hkidx]; exact ((hS.hcrit₁ q).1 hq₁).2

omit [T2Space P] in
theorem NativeStageInv.r₀_sq_lt (hS : NativeStageSetup D₀ crit₁ ε)
    (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) (q : CappedCylinder (U:Set P)) (hq : q ∈ crit) :
    (D.chart q hq).r₀ ^ 2 < ε / 2 :=
  lt_of_le_of_lt (pow_le_pow_left₀ (D.chart q hq).hr₀.le (hD.2.1 q hq) 2) (hS.hr₀ q hq)

omit [T2Space P] in
theorem NativeStageInv.R_sq (hS : NativeStageSetup D₀ crit₁ ε)
    (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) (q : CappedCylinder (U:Set P)) (hq : q ∈ crit) :
    2 * ε ≤ (D.chart q hq).R ^ 2 := by
  rw [(hD.1 q hq).2.2.1]; exact hS.hR q hq

omit [T2Space P] in
theorem NativeStageInv.f_arm (hS : NativeStageSetup D₀ crit₁ ε)
    (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) {q' : CappedCylinder (U:Set P)} {hq' : q' ∈ crit}
    {x : CappedCylinder (U:Set P)} (hx : x ∈ (D.chart q' hq').χ '' (D.chart q' hq').leftModelSphere ε) :
    g x = g q' - ε := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (D.chart q' hq').f_chart_of_mem_leftModelSphere (hD.R_sq hS q' hq') hy

omit [T2Space P] in
/-- The current strip keeps the ORIGINAL chart-ball interiority (its charts are those of `D₀`). -/
theorem NativeStageInv.hint (hS : NativeStageSetup D₀ crit₁ ε) (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) :
    ∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → nativeModel.IsInteriorPoint x := by
  intro p hp x hx
  rw [(hD.1 p hp).1, (hD.1 p hp).2.2.2] at hx
  exact hS.hint p hp x hx

omit [T2Space P] in
/-- The current field is tangent to the physical ends, because it EQUALS the original field there. -/
theorem NativeStageInv.htan (hS : NativeStageSetup D₀ crit₁ ε) (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) :
    NativeFlow.TangentToEnds U (toNativeField D.V) := by
  intro x hx
  have heq := congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hD.2.2.2.2.2.2.1 x hx)
  rw [show toNativeField D.V x = toNativeField D₀.V x from heq]
  exact hS.htan x hx

omit [T2Space P] in
/-- **The base of the induction**: the original actual `D₀` and `F₀`, with nothing processed. -/
theorem NativeStageInv.base (_hS : NativeStageSetup D₀ crit₁ ε) : NativeStageInv D₀ F₀ D₀ F₀ crit₁ ∅ ε :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => le_rfl,
    fun q _ h => absurd h (Finset.notMem_empty q), fun _ _ _ => rfl,
    fun q _ h => absurd h (Finset.notMem_empty q), fun q _ h => absurd h (Finset.notMem_empty q),
    fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [T2Space P] in
/-- Accessor: actual sphere disjointness for every processed `q` and every higher index-one `q'`. -/
theorem NativeStageInv.disjoint (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) {q : CappedCylinder (U:Set P)}
    (hq : q ∈ crit) (hqS : q ∈ S) {q' : CappedCylinder (U:Set P)} (hq' : q' ∈ crit) (hq'₁ : q' ∈ crit₁)
    (hlt : g q < g q') :
    Disjoint (F.rightSphere q hq ε (g q + 33 * ε)) (F.leftSphere q' hq' ε (g q + 33 * ε)) :=
  hD.2.2.2.2.1 q hq hqS q' hq' hq'₁ hlt

omit [T2Space P] in
/-- Accessor: REAL positive-time arm avoidance of every processed small ball. -/
theorem NativeStageInv.arm (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) {q : CappedCylinder (U:Set P)}
    (hq : q ∈ crit) (hqS : q ∈ S) {q' : CappedCylinder (U:Set P)} (hq' : q' ∈ crit) (hq'₁ : q' ∈ crit₁)
    (hlt : g q < g q') {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (D.chart q' hq').χ '' (D.chart q' hq').leftModelSphere ε) {t : ℝ} (ht : 0 ≤ t) :
    F.flow t x ∉ D.smallBall q hq :=
  hD.2.2.2.2.2.1 q hq hqS q' hq' hq'₁ hlt x hx t ht

omit [T2Space P] in
/-- Accessor: the field is unchanged on both physical ends. -/
theorem NativeStageInv.end_field (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P))) : D.V x = D₀.V x :=
  hD.2.2.2.2.2.2.1 x hx

omit [T2Space P] in
/-- Accessor: the ACTUAL flow is unchanged on both physical ends, for all real times. -/
theorem NativeStageInv.end_flow (hD : NativeStageInv D₀ F₀ D F crit₁ S ε) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P))) (t : ℝ) : F.flow t x = F₀.flow t x :=
  hD.2.2.2.2.2.2.2 x hx t

end Invariant

/-! ### CP1: one actual stage step (native port of reference `stageInv.step`, `EqualIndexPosition.lean:814-998`) -/

section Step

variable {D₀ : GradientLikeStrip fiveModel g a b crit} {F₀ : RelativeGradientFlow D₀}
  {crit₁ : Finset (CappedCylinder (U:Set P))} {ε : ℝ}

open Classical in
/-- **One actual stage step.** This adds a new index-one point `p`, lower than every processed point, to the
processed set.
- It uses ONE actual multi-target twist (`FiniteTwist.exists_native_twist_stage_ends`), a common tube width, and
  the original `shrinkAt` of the `p` chart.
- The old processed data are preserved by DS173's actual flow comparisons.
- The new arm avoidance comes from DS173's `arm_avoids_of_tube`, whose local `hmid` input is derived from the OLD
  invariant and the setup's `hmid`.
- The actual flow of the new strip is produced by `exists_relative_gradient_flow`. -/
theorem NativeStageInv.step (hS : NativeStageSetup D₀ crit₁ ε) {S' : Finset (CappedCylinder (U:Set P))}
    (hS' : S' ⊆ crit₁) {p : CappedCylinder (U:Set P)} (hp₁ : p ∈ crit₁) (hpS : p ∉ S')
    (hpmin : ∀ q ∈ S', g p < g q) (hup' : ∀ q' ∈ crit₁, g p < g q' → q' ∈ S')
    {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
    (hD : NativeStageInv D₀ F₀ D F crit₁ S' ε) :
    ∃ (D' : GradientLikeStrip fiveModel g a b crit) (F' : RelativeGradientFlow D'),
      NativeStageInv D₀ F₀ D' F' crit₁ (insert p S') ε := by
  classical
  have hf := hS.hf
  have hε := hS.hε
  obtain ⟨hD1, hD2, -, hD4, hD5, hD6, hD7, -⟩ := id hD
  have hp : p ∈ crit := ((hS.hcrit₁ p).1 hp₁).1
  have hkp : (D.chart p hp).k = 1 := hD.k_eq_one hS hp₁ hp
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = g p + 33 * ε := ⟨_, rfl⟩
  have hpab := hS.hab p hp
  have hpa : a < g p := by linarith [hpab.1]
  have hcb : c ≤ b := by linarith [hpab.2]
  have hcab : c ∈ Icc a b := ⟨by linarith, hcb⟩
  have hsb : ∀ q hq x, x ∈ D.smallBall q hq → g x ∈ Icc (g q - ε / 4) (g q + ε / 4) :=
    fun _ _ _ hx => hD.f_mem_of_mem_smallBall hS hx
  have hfar : ∀ q ∈ crit, q ≠ p → g q + 40 * ε < g p ∨ g p + 40 * ε < g q := by
    intro q hq hqp
    rcases lt_trichotomy (g q) (g p) with h | h | h
    · exact Or.inl (hS.hgap q hq p hp h)
    · exact absurd (hS.hinj q hq p hp h) hqp
    · exact Or.inr (hS.hgap p hp q hq h)
  have hQ : ∀ q ∈ S', q ∈ crit := fun q hq => ((hS.hcrit₁ q).1 (hS' hq)).1
  have hkQ : ∀ q (hq : q ∈ crit), q ∈ S' → (D.chart q hq).k = 1 :=
    fun q hq hqS => hD.k_eq_one hS (hS' hqS) hq
  have hεR : ∀ q hq, 2 * ε ≤ (D.chart q hq).R ^ 2 := hD.R_sq hS
  have hr₀p : 4 * (D.chart p hp).r₀ ^ 2 < 32 * ε := by linarith [hD.r₀_sq_lt hS p hp]
  have hrmp : 65 * ε < D.rm p hp ^ 2 := by rw [hD4 p hp hpS]; exact hS.hrm p hp
  have hc : g p + 32 * ε < c := by rw [hcdef]; linarith
  have hcQ : ∀ q ∈ S', c ≤ g q - ε := fun q hq => by
    have := hS.hgap p hp q (hQ q hq) (hpmin q hq); rw [hcdef]; linarith
  have hlev : ∀ y, g y ∈ Icc (g p + 32 * ε) c → ∀ p' hp', y ∉ D.smallBall p' hp' := by
    intro y hy p' hp' hmem
    have h := hsb p' hp' y hmem
    by_cases hpp : p' = p
    · subst hpp; linarith [hy.1, h.2]
    · rcases hfar p' hp' hpp with h' | h' <;> linarith [hy.1, hy.2, h.1, h.2]
  have hintD := hD.hint hS
  have htanD := hD.htan hS
  -- ONE actual multi-target twist (frozen `NativeFiniteTwist`, 1b455aa16)
  obtain ⟨Dt, Ft, -, hDt_chart, hDt_rmp, hDt_rm, hDt_Vge, hDt_Vout, -, hDt_disj, -⟩ :=
    FiniteTwist.exists_native_twist_stage_ends hf F htanD hintD hp hkp S' hQ hkQ hε hεR hr₀p hrmp hc hcb hcQ
      hlev
  -- the actual common tube width
  have htube : ∀ q hq, q ∈ S' → ∃ δ, 0 < δ ∧
      Disjoint (Ft.flow (g p + ε - c) '' ((Dt.chart p hp).χ '' Dt.rightTube p hp ε δ))
        (Ft.flow (g q - ε - c) '' ((Dt.chart q hq).χ '' Dt.leftTube q hq ε δ)) := by
    intro q hq hqS
    exact Ft.exists_tube_disjoint p hp q hq hε (by rw [hDt_chart]; exact hεR p hp)
      (by rw [hDt_chart]; exact hεR q hq) (hDt_disj q hq hqS)
  obtain ⟨δ, hδ, hδdisj⟩ := exists_uniform_tube_disjoint Ft hp S' hQ htube
  have hr₀0 := (Dt.chart p hp).hr₀
  obtain ⟨r', hr'0, hr'A, -, hr'ε, hr'δ⟩ :=
    exists_small_radius hr₀0 hr₀0 hε (show 0 < 2 * ε * δ by positivity)
  have hr₀'pos : 0 < r' / 2 := by positivity
  have hle : r' / 2 ≤ (Dt.chart p hp).r₀ := by linarith
  -- shrink the actual `p` chart
  obtain ⟨D', hD'def⟩ : ∃ D' : GradientLikeStrip fiveModel g a b crit,
    shrinkAt (D := Dt) hf hr₀'pos hle = D' := ⟨_, rfl⟩
  have hχt : ∀ q hq, (D'.chart q hq).χ = (Dt.chart q hq).χ := fun q hq => by
    rw [← hD'def]; rfl
  have hkt : ∀ q hq, (D'.chart q hq).k = (Dt.chart q hq).k := fun q hq => by
    rw [← hD'def]; rfl
  have hχ' : ∀ q hq, (D'.chart q hq).χ = (D.chart q hq).χ := fun q hq => by
    rw [hχt, hDt_chart]
  have hk' : ∀ q hq, (D'.chart q hq).k = (D.chart q hq).k := fun q hq => by
    rw [hkt, hDt_chart]
  have hR' : ∀ q hq, (D'.chart q hq).R = (D.chart q hq).R := fun q hq => by
    rw [← hD'def, shrinkAt_chart_R, hDt_chart]
  have hR'' : ∀ q hq, (D'.chart q hq).R' = (D.chart q hq).R' := fun q hq => by
    rw [← hD'def, shrinkAt_chart_R', hDt_chart]
  have hr₀'p : (D'.chart p hp).r₀ = r' / 2 := by
    rw [← hD'def]; exact shrinkAt_chart_r₀_self hf hr₀'pos hle
  have hr₀'ne : ∀ q hq, q ≠ p → (D'.chart q hq).r₀ = (D.chart q hq).r₀ := fun q hq h => by
    rw [← hD'def, shrinkAt_chart_r₀_of_ne hf hr₀'pos hle hq h, hDt_chart]
  have hrm' : ∀ q hq, D'.rm q hq = Dt.rm q hq := fun q hq => by rw [← hD'def]; rfl
  have hV't : ∀ x, g p + ε / 2 ≤ g x → D'.V x = Dt.V x := fun x hx => by
    rw [← hD'def, shrinkAt_V]
    exact shrunkV_eq_of_level hr₀'pos hle (ε₁ := ε / 2)
      (by rw [hDt_chart]; linarith [hD.r₀_sq_lt hS p hp]) (Or.inl hx)
  have hV' : ∀ x, g p + 32 * ε ≤ g x → D'.V x = D.V x := fun x hx => by
    rw [hV't x (by linarith), hDt_Vge x hx]
  have hle' : r' / 2 ≤ (D.chart p hp).r₀ := by rw [hDt_chart] at hle; exact hle
  have hsb' : ∀ q hq, D'.smallBall q hq ⊆ D.smallBall q hq := by
    intro q hq
    unfold GradientLikeStrip.smallBall
    rw [hχ' q hq]
    refine image_mono fun y (hy : morseNorm 5 y < _) => show morseNorm 5 y < _ from
      lt_of_lt_of_le hy ?_
    by_cases h : q = p
    · subst h; rw [hr₀'p]; exact hle'
    · rw [hr₀'ne q hq h]
  have hrm'p : D'.rm p hp ^ 2 = 32 * ε := by rw [hrm', hDt_rmp]
  have hrm'ne : ∀ q hq, q ≠ p → D'.rm q hq = D.rm q hq := fun q hq h => by
    rw [hrm', hDt_rm q hq h]
  have harm : ∀ q' hq', (D'.chart q' hq').χ '' (D'.chart q' hq').leftModelSphere ε =
      (D.chart q' hq').χ '' (D.chart q' hq').leftModelSphere ε := fun q' hq' => by
    rw [hχ' q' hq', leftModelSphere_eq (hk' q' hq')]
  have hsb'' : ∀ q hq x, x ∈ D'.smallBall q hq → g x ∈ Icc (g q - ε / 4) (g q + ε / 4) :=
    fun q hq x hx => hsb q hq x (hsb' q hq hx)
  -- native: the new field equals the original field on both physical ends, hence tangency and the actual flow
  have hend' : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D'.V x = D₀.V x := by
    intro x hx
    have hxD : x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      EqualIndex.end_not_mem_chartBall hintD hx p hp
    have hxt : x ∉ (Dt.chart p hp).χ '' Metric.ball 0 (Dt.chart p hp).R' := by
      rw [hDt_chart]; exact hxD
    rw [← hD'def, shrinkAt_V, shrunkV_of_notMem hxt, hDt_Vout x hxD, hD7 x hx]
  have htan' : NativeFlow.TangentToEnds U (toNativeField D'.V) := by
    intro x hx
    have heq := congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hend' x hx)
    rw [show toNativeField D'.V x = toNativeField D₀.V x from heq]
    exact hS.htan x hx
  obtain ⟨F'⟩ := exists_relative_gradient_flow D' htan'
  refine ⟨D', F', fun q hq => ⟨?_, ?_, ?_, ?_⟩, fun q hq => ?_, fun q hq hqS => ?_,
    fun q hq hqS => ?_, fun q hq hqS q' hq' hq'₁ hlt => ?_, fun q hq hqS q' hq' hq'₁ hlt => ?_,
    hend', fun x hx t => EqualIndex.flow_eq_on_ends_of_V_eq F₀ F' hend' hx t⟩
  · rw [hχ']; exact (hD1 q hq).1
  · rw [hk']; exact (hD1 q hq).2.1
  · rw [hR']; exact (hD1 q hq).2.2.1
  · rw [hR'']; exact (hD1 q hq).2.2.2
  · by_cases h : q = p
    · subst h; rw [hr₀'p]; exact hle'.trans (hD2 q hq)
    · rw [hr₀'ne q hq h]; exact hD2 q hq
  · rcases Finset.mem_insert.1 hqS with rfl | hqS
    · exact hrm'p
    · have h : q ≠ p := fun h => hpS (h ▸ hqS)
      rw [hrm'ne q hq h]; exact hD.2.2.1 q hq hqS
  · have h : q ≠ p := fun h => hqS (h ▸ Finset.mem_insert_self p S')
    rw [hrm'ne q hq h]; exact hD4 q hq fun h' => hqS (Finset.mem_insert_of_mem h')
  · rcases Finset.mem_insert.1 hqS with rfl | hqS
    · have hq'S : q' ∈ S' := hup' q' hq'₁ hlt
      have hcq' : c ≤ g q' - ε := hcQ q' hq'S
      have hVt : ∀ x, g q + ε / 2 < g x → Dt.V x = D'.V x := fun x hx => (hV't x hx.le).symm
      have hRq : F'.rightSphere q hq ε (g q + 33 * ε) = Ft.rightSphere q hq ε c := by
        rw [← hcdef]
        refine rightSphere_eq_of_flow_eq Ft F' (hχt q hq) (hkt q hq) fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := hx
        have hfx : g ((Dt.chart q hq).χ y) = g q + ε :=
          (Dt.chart q hq).f_chart_of_mem_rightModelSphere (by rw [hDt_chart]; exact hεR q hq) hy
        exact ArmFlowComparison.flow_eq_of_agree_above_neg Ft F' hf hVt (x := (Dt.chart q hq).χ y)
          (by linarith) (T := 32 * ε) (by positivity) (g q + ε - c) ⟨by rw [hcdef]; linarith, by linarith⟩
      have hLq : F'.leftSphere q' hq' ε (g q + 33 * ε) = Ft.leftSphere q' hq' ε c := by
        rw [← hcdef]
        refine leftSphere_eq_of_flow_eq Ft F' (hχt q' hq') (hkt q' hq') fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := hx
        have hfx : g ((Dt.chart q' hq').χ y) = g q' - ε :=
          (Dt.chart q' hq').f_chart_of_mem_leftModelSphere (by rw [hDt_chart]; exact hεR q' hq') hy
        exact ArmFlowComparison.flow_eq_of_agree_above_of_le Ft F' hf hVt (T := g q' - ε - c)
          (by linarith) _ (right_mem_Icc.2 (by linarith))
      rw [hRq, hLq]
      exact hDt_disj q' hq' hq'S
    · have hfq : g p + 40 * ε < g q := hS.hgap p hp q hq (hpmin q hqS)
      have hV : ∀ x, g p + 32 * ε < g x → D.V x = D'.V x := fun x hx => (hV' x hx.le).symm
      have hRq : F'.rightSphere q hq ε (g q + 33 * ε) = F.rightSphere q hq ε (g q + 33 * ε) := by
        refine rightSphere_eq_of_flow_eq F F' (hχ' q hq) (hk' q hq) fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := hx
        have hfx : g ((D.chart q hq).χ y) = g q + ε :=
          (D.chart q hq).f_chart_of_mem_rightModelSphere (hεR q hq) hy
        exact ArmFlowComparison.flow_eq_of_agree_above_neg F F' hf hV (x := (D.chart q hq).χ y)
          (by linarith) (T := 32 * ε) (by positivity) (g q + ε - (g q + 33 * ε)) ⟨by linarith, by linarith⟩
      have hLq : F'.leftSphere q' hq' ε (g q + 33 * ε) = F.leftSphere q' hq' ε (g q + 33 * ε) := by
        refine leftSphere_eq_of_flow_eq F F' (hχ' q' hq') (hk' q' hq') fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := hx
        have hfx : g ((D.chart q' hq').χ y) = g q' - ε :=
          (D.chart q' hq').f_chart_of_mem_leftModelSphere (hεR q' hq') hy
        have hgap' := hS.hgap q hq q' hq' hlt
        exact ArmFlowComparison.flow_eq_of_agree_above_of_le F F' hf hV (T := g q' - ε - (g q + 33 * ε))
          (by linarith) _ (right_mem_Icc.2 (by linarith))
      rw [hRq, hLq]
      exact hD5 q hq hqS q' hq' hq'₁ hlt
  · intro x hx t ht hmem
    have hxD : x ∈ (D.chart q' hq').χ '' (D.chart q' hq').leftModelSphere ε := by
      rw [← harm]; exact hx
    have hfx : g x = g q' - ε := hD.f_arm hS hxD
    rcases Finset.mem_insert.1 hqS with rfl | hqS
    · have hq'S : q' ∈ S' := hup' q' hq'₁ hlt
      have hV : ∀ x, g q + 32 * ε < g x → D'.V x = D.V x := fun x hx => hV' x hx.le
      have hflowD : ∀ s ∈ Icc 0 (g q' - ε - c), F.flow s x = F'.flow s x :=
        ArmFlowComparison.flow_eq_of_agree_above_of_le F' F hf hV (T := g q' - ε - c)
          (by rw [hfx]; linarith [hcQ q' hq'S])
      have hmem' : F'.flow t x ∈ (D'.chart q hq).χ '' {z | morseNorm 5 z < r' / 2} := by
        unfold GradientLikeStrip.smallBall at hmem; rw [hr₀'p] at hmem; exact hmem
      refine arm_avoids_of_tube F' Ft hf hε hq hq' hlt hcdef hcab hr'0 hr'ε hr'δ hrm'p hχt hkt
        hV't hsb'' hfar (hS.hab q' hq') (hS.hab q hq) (hδdisj q' hq' hq'S)
        (image_mono (leftModelSphere_subset_leftTube D' q' hq' hδ.le) hx) hfx ?_ ht hmem'
      intro p' hp' hfq hfq' s hs hmem''
      have hp'₁ : p' ∈ crit₁ := hS.hmid p' hp' q hp₁ q' hq'₁ hfq hfq'
      have hp'S : p' ∈ S' := hup' p' hp'₁ hfq
      have := hD6 p' hp' hp'S q' hq' hq'₁ hfq' x hxD s hs.1
      rw [hflowD s hs] at this
      exact this (hsb' p' hp' hmem'')
    · have hfq : g p + 40 * ε < g q := hS.hgap p hp q hq (hpmin q hqS)
      have hmemD : F'.flow t x ∈ D.smallBall q hq := hsb' q hq hmem
      have hlevm := hsb q hq _ hmemD
      have hV : ∀ x, g p + 32 * ε < g x → D'.V x = D.V x := fun x hx => hV' x hx.le
      have := ArmFlowComparison.flow_eq_of_agree_above F' F hf hV (x := x) (t := t)
        (by linarith [hlevm.1]) t (right_mem_Icc.2 ht)
      rw [← this] at hmemD
      exact hD6 q hq hqS q' hq' hq'₁ hlt x hxD t ht hmemD

end Step

/-! ### CP2: the finite descending-critical-height induction (reference `EqualIndexPosition.lean:1031-1075`) -/

section Induction

variable {D₀ : GradientLikeStrip fiveModel g a b crit}
  {crit₁ : Finset (CappedCylinder (U:Set P))} {ε : ℝ}

/-- **CP2: the actual finite equal-index stage.**
- **Input.** The explicit reference numerical setup `hS` for the original `D₀` and its actual flow `F₀`.
- **Output.** An actual `D` with an actual `F : RelativeGradientFlow D` satisfying the full invariant with EVERY
  index-one point processed.
- **Content.** All index-one lower right spheres are disjoint from the higher index-one left spheres, and the
  REAL positive-time arm avoidance holds. On both physical ends, the field and the actual flow are unchanged.
- **Scope.** It holds for every finite `crit₁`, including the empty one. -/
theorem exists_nativeStageInv_all (F₀ : RelativeGradientFlow D₀) (hS : NativeStageSetup D₀ crit₁ ε) :
    ∃ (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D),
      NativeStageInv D₀ F₀ D F crit₁ crit₁ ε := by
  classical
  have key : ∀ N : ℕ, ∀ S : Finset (CappedCylinder (U:Set P)), S ⊆ crit₁ →
      (∀ q ∈ S, ∀ q' ∈ crit₁, g q < g q' → q' ∈ S) → S.card = N →
      ∃ (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D),
        NativeStageInv D₀ F₀ D F crit₁ S ε := by
    intro N
    induction N with
    | zero =>
      intro S _ _ hcard
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      exact ⟨D₀, F₀, NativeStageInv.base hS⟩
    | succ N ih =>
      intro S hSsub hup hcard
      have hne : S.Nonempty := by rw [← Finset.card_pos, hcard]; exact Nat.succ_pos N
      obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image S g hne
      have hS'sub : S.erase p ⊆ crit₁ := (Finset.erase_subset p S).trans hSsub
      have hup' : ∀ q ∈ S.erase p, ∀ q' ∈ crit₁, g q < g q' → q' ∈ S.erase p := by
        intro q hq q' hq' hlt
        have hqS := (Finset.mem_erase.1 hq).2
        refine Finset.mem_erase.2 ⟨fun h => ?_, hup q hqS q' hq' hlt⟩
        subst h
        exact absurd (hpmin q hqS) (not_le.2 hlt)
      have hcard' : (S.erase p).card = N := by
        rw [Finset.card_erase_of_mem hpS, hcard]; rfl
      obtain ⟨D, F, hD⟩ := ih (S.erase p) hS'sub hup' hcard'
      have hp₁ : p ∈ crit₁ := hSsub hpS
      have hpS' : p ∉ S.erase p := fun h => (Finset.mem_erase.1 h).1 rfl
      have hpmin' : ∀ q ∈ S.erase p, g p < g q := by
        intro q hq
        obtain ⟨hqp, hqS⟩ := Finset.mem_erase.1 hq
        rcases (hpmin q hqS).lt_or_eq with h | h
        · exact h
        · exact absurd (hS.hinj p ((hS.hcrit₁ p).1 hp₁).1 q ((hS.hcrit₁ q).1 (hSsub hqS)).1 h)
            (Ne.symm hqp)
      have hup'' : ∀ q' ∈ crit₁, g p < g q' → q' ∈ S.erase p := by
        intro q' hq' hlt
        refine Finset.mem_erase.2 ⟨fun h => ?_, hup p hpS q' hq' hlt⟩
        subst h; exact lt_irrefl _ hlt
      obtain ⟨D', F', hD'⟩ := hD.step hS hS'sub hp₁ hpS' hpmin' hup''
      rw [Finset.insert_erase hpS] at hD'
      exact ⟨D', F', hD'⟩
  exact key crit₁.card crit₁ le_rfl (fun _ _ q' hq' _ => hq') rfl

end Induction

end Poincare4D.NativeRelativeCriticalSwap.EqualIndexStage
